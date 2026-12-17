import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Stability of mass redistribution

For a score on poses, clip its supremum to [0,1] and multiply by its clipped
one-unit window at a reference pose. Divide by the integral of the window.
The comparison below needs no control on the distance between maximisers.

An integral here is a monotone linear functional on a real vector space of
functions. The space only needs to include the two windows and the indicator
of a common localisation region. It need not contain the original scores.
-/

noncomputable section

namespace PolygonTransition

variable {P : Type*}

def clip (x : ℝ) : ℝ := min 1 (max 0 x)

lemma clip_nonneg (x : ℝ) : 0 ≤ clip x :=
  le_min zero_le_one (le_max_left _ _)

lemma clip_le_one (x : ℝ) : clip x ≤ 1 := min_le_left _ _

lemma clip_abs (x : ℝ) : |clip x| ≤ 1 := by
  rw [abs_of_nonneg (clip_nonneg x)]
  exact clip_le_one x

lemma clip_zero {x : ℝ} (hx : x ≤ 0) : clip x = 0 := by
  rw [clip, max_eq_left hx, min_eq_right zero_le_one]

lemma clip_mono : Monotone clip := by
  intro a b h
  exact min_le_min le_rfl (max_le_max le_rfl h)

lemma clip_lipschitz (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  apply (abs_min_sub_min_le_max (1 : ℝ) (max 0 x) 1 (max 0 y)).trans
  apply max_le (by simp)
  exact (abs_max_sub_max_le_max (0 : ℝ) x 0 y).trans
    (max_le (by simp) le_rfl)

def window (f : P → ℝ) (p : P) : ℝ := clip (1 + f p)

/-- Taking the supremum after clipping also works for unbounded scores. -/
def peak (f : P → ℝ) : ℝ := ⨆ p, clip (f p)

lemma clip_le_peak (f : P → ℝ) (p : P) : clip (f p) ≤ peak f := by
  apply le_ciSup (f := fun x => clip (f x)) _ p
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact clip_le_one _

lemma peak_eq_at_max {f : P → ℝ} {p : P} (hp : ∀ x, f x ≤ f p) :
    peak f = clip (f p) := by
  letI : Nonempty P := ⟨p⟩
  exact le_antisymm (ciSup_le (fun x => clip_mono (hp x))) (clip_le_peak _ _)

lemma peak_abs [Nonempty P] (f : P → ℝ) : |peak f| ≤ 1 := by
  obtain ⟨x⟩ := ‹Nonempty P›
  have h : 0 ≤ peak f := (clip_nonneg _).trans (clip_le_peak f x)
  rw [abs_of_nonneg h]
  exact ciSup_le (fun _ => clip_le_one _)

lemma peak_diff [Nonempty P] {f g : P → ℝ} {δ : ℝ}
    (h : ∀ p, |clip (f p) - clip (g p)| ≤ δ) : |peak f - peak g| ≤ δ := by
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    refine ciSup_le fun p => ?_
    have h₁ := (abs_sub_le_iff.mp (h p)).1
    have h₂ := clip_le_peak g p
    change clip (f p) ≤ δ + peak g
    linarith
  · apply sub_le_iff_le_add.mpr
    refine ciSup_le fun p => ?_
    have h₁ := (abs_sub_le_iff.mp (h p)).2
    have h₂ := clip_le_peak f p
    change clip (g p) ≤ δ + peak f
    linarith

def numerator (p : P) (f : P → ℝ) := peak f * window f p

lemma numerator_abs (p : P) (f : P → ℝ) : |numerator p f| ≤ 1 := by
  letI : Nonempty P := ⟨p⟩
  rw [numerator, abs_mul]
  exact (mul_le_mul (peak_abs f) (clip_abs _) (abs_nonneg _) zero_le_one).trans
    (by simp)

lemma numerator_diff (p : P) {f g : P → ℝ} {δ : ℝ}
    (hp : |peak f - peak g| ≤ δ) (hw : |window f p - window g p| ≤ δ) :
    |numerator p f - numerator p g| ≤ 2 * δ := by
  letI : Nonempty P := ⟨p⟩
  have hδ := (abs_nonneg _).trans hp
  calc
    _ = |(peak f - peak g) * window f p + peak g * (window f p - window g p)| := by
          unfold numerator
          congr 1
          ring
    _ ≤ |(peak f - peak g) * window f p| + |peak g * (window f p - window g p)| :=
          abs_add_le _ _
    _ ≤ δ * 1 + 1 * δ := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hp (clip_abs _) (abs_nonneg _) hδ)
            (mul_le_mul (peak_abs g) hw (abs_nonneg _) zero_le_one)
    _ = _ := by ring

variable {E : Submodule ℝ (P → ℝ)} (L : E →ₗ[ℝ] ℝ)

def mass (f : P → ℝ) (hf : window f ∈ E) : ℝ := L ⟨window f, hf⟩

def weight (p : P) (f : P → ℝ) (hf : window f ∈ E) : ℝ :=
  numerator p f / mass L f hf

def region (S : Set P) : P → ℝ := S.indicator (fun _ => (1 : ℝ))

def volume (S : Set P) (hS : region S ∈ E) : ℝ := L ⟨region S, hS⟩

lemma integral_diff (hL : Monotone L) (a b e : E)
    (h : ∀ p, |a.val p - b.val p| ≤ e.val p) : |L a - L b| ≤ L e := by
  rw [abs_sub_le_iff, ← map_sub, ← map_sub]
  exact ⟨hL (show a - b ≤ e from fun p => (abs_sub_le_iff.mp (h p)).1),
         hL (show b - a ≤ e from fun p => (abs_sub_le_iff.mp (h p)).2)⟩

/-- The contribution of a region on which the score is at least -1/2. -/
lemma mass_lower (hL : Monotone L) (f : P → ℝ) (hf : window f ∈ E)
    {B : Set P} (hB : region B ∈ E) (h : ∀ p ∈ B, -(1 / 2 : ℝ) ≤ f p) :
    (1 / 2 : ℝ) * volume L B hB ≤ mass L f hf := by
  have hdom : (1 / 2 : ℝ) • (⟨region B, hB⟩ : E) ≤ (⟨window f, hf⟩ : E) := by
    intro p
    change (1 / 2 : ℝ) * B.indicator (fun _ => (1 : ℝ)) p ≤ clip (1 + f p)
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp, mul_one]
      exact le_min (by norm_num) (le_max_of_le_right (by linarith [h p hp]))
    · rw [Set.indicator_of_notMem hp, mul_zero]
      exact clip_nonneg _
  have result := hL hdom
  rw [map_smul, smul_eq_mul] at result
  exact result


private lemma weight_eq_smul (f : P → ℝ) (hf : window f ∈ E) :
    (fun p => weight L p f hf) = (peak f / mass L f hf) • window f := by
  funext p
  change peak f * window f p / mass L f hf = (peak f / mass L f hf) * window f p
  ring

lemma weight_mem (f : P → ℝ) (hf : window f ∈ E) :
    (fun p => weight L p f hf) ∈ E := by
  rw [weight_eq_smul]
  exact E.smul_mem _ hf

/-- Redistribution preserves each sample's clipped peak mass. -/
theorem conservation [Nonempty P] (f : P → ℝ) (hf : window f ∈ E)
    (h : (∃ x, 0 < f x) → 0 < mass L f hf) :
    L ⟨_, weight_mem L f hf⟩ = peak f := by
  have heq : (⟨_, weight_mem L f hf⟩ : E) =
      (peak f / mass L f hf) • (⟨window f, hf⟩ : E) :=
    Subtype.ext (weight_eq_smul L f hf)
  rw [heq, map_smul, smul_eq_mul]
  change peak f / mass L f hf * mass L f hf = peak f
  by_cases hpos : ∃ x, 0 < f x
  · exact div_mul_cancel₀ _ (h hpos).ne'
  · have hc : ∀ x, clip (f x) = 0 :=
      fun x => clip_zero (le_of_not_gt (fun hx => hpos ⟨x, hx⟩))
    have hpeak : peak f = 0 := by simp [peak, hc]
    rw [hpeak, zero_div, zero_mul]

lemma weight_identity {d : ℝ} (hd : 0 < d) (p : P)
    (f : P → ℝ) (hf : window f ∈ E)
    (h : (∃ x, 0 < f x) → d ≤ mass L f hf) :
    max d (mass L f hf) * weight L p f hf = numerator p f := by
  by_cases hpos : ∃ x, 0 < f x
  · have h' := h hpos
    rw [max_eq_right h', weight, mul_div_cancel₀ _ (hd.trans_le h').ne']
  · letI : Nonempty P := ⟨p⟩
    have hc : ∀ x, clip (f x) = 0 :=
      fun x => clip_zero (le_of_not_gt (fun hx => hpos ⟨x, hx⟩))
    have hpeak : peak f = 0 := by simp [peak, hc]
    simp [weight, numerator, hpeak]

private lemma quotient_estimate {m n d u v a b X Y : ℝ}
    (hd : 0 < d) (hm : d ≤ m) (hn : d ≤ n)
    (hu : m * u = a) (hv : n * v = b) (hb : |b| ≤ 1)
    (hab : |a - b| ≤ X) (hmn : |m - n| ≤ Y) :
    d * |u - v| ≤ X + Y / d := by
  have hv' : |v| ≤ 1 / d := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    calc
      _ ≤ n * |v| := mul_le_mul_of_nonneg_right hn (abs_nonneg _)
      _ = |b| := by rw [← hv, abs_mul, abs_of_pos (hd.trans_le hn)]
      _ ≤ _ := hb
  calc
    _ ≤ m * |u - v| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ = |m * (u - v)| := by rw [abs_mul, abs_of_pos (hd.trans_le hm)]
    _ = |a - b + (n - m) * v| := by rw [← hu, ← hv]; congr 1; ring
    _ ≤ |a - b| + |(n - m) * v| := abs_add_le _ _
    _ ≤ X + Y / d := by
          apply add_le_add hab
          rw [abs_mul, abs_sub_comm n m, div_eq_mul_one_div Y d]
          exact mul_le_mul hmn hv' (abs_nonneg _) ((abs_nonneg _).trans hmn)

/-- A uniform score comparison is needed only on S. Outside it both windows vanish. -/
lemma local_bounds (f g : P → ℝ) (S : Set P) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x ∈ S, |f x - g x| ≤ δ)
    (hoff : ∀ x ∉ S, f x ≤ -1 ∧ g x ≤ -1) (x : P) :
    |clip (f x) - clip (g x)| ≤ δ ∧
    |window f x - window g x| ≤ δ * region S x := by
  by_cases hx : x ∈ S
  · rw [region, Set.indicator_of_mem hx, mul_one]
    exact ⟨(clip_lipschitz _ _).trans (hclose x hx),
      (clip_lipschitz _ _).trans (by rw [add_sub_add_left_eq_sub]; exact hclose x hx)⟩
  · obtain ⟨hf, hg⟩ := hoff x hx
    rw [region, Set.indicator_of_notMem hx, mul_zero]
    have hc : clip (f x) = 0 := clip_zero (by linarith)
    have hc' : clip (g x) = 0 := clip_zero (by linarith)
    have hw : window f x = 0 := clip_zero (by linarith)
    have hw' : window g x = 0 := clip_zero (by linarith)
    simpa [hc, hc', hw, hw'] using hδ

/-- Local stability. The two lower bounds on the masses are only needed if
the respective score is somewhere positive. No uniqueness assumption is made. -/
theorem perturbation (hL : Monotone L) (p : P)
    (f g : P → ℝ) (hf : window f ∈ E) (hg : window g ∈ E)
    (S : Set P) (hS : region S ∈ E) {δ d : ℝ} (hδ : 0 ≤ δ) (hd : 0 < d)
    (hclose : ∀ x ∈ S, |f x - g x| ≤ δ)
    (hoff : ∀ x ∉ S, f x ≤ -1 ∧ g x ≤ -1)
    (hdf : (∃ x, 0 < f x) → d ≤ mass L f hf)
    (hdg : (∃ x, 0 < g x) → d ≤ mass L g hg) :
    d * |weight L p f hf - weight L p g hg| ≤
        2 * δ + δ * volume L S hS / d := by
  letI : Nonempty P := ⟨p⟩
  have h := local_bounds f g S hδ hclose hoff
  have hpeak := peak_diff (f := f) (g := g) (fun x => (h x).1)
  have hp : |window f p - window g p| ≤ δ := by
    apply (h p).2.trans
    by_cases hmem : p ∈ S
    · rw [region, Set.indicator_of_mem hmem, mul_one]
    · rw [region, Set.indicator_of_notMem hmem, mul_zero]
      exact hδ
  have hm : |mass L f hf - mass L g hg| ≤ δ * volume L S hS := by
    have result := integral_diff L hL ⟨window f, hf⟩ ⟨window g, hg⟩
      (δ • (⟨region S, hS⟩ : E)) (fun x => (h x).2)
    rw [map_smul, smul_eq_mul] at result
    exact result
  refine quotient_estimate hd (le_max_left _ _) (le_max_left _ _)
    (weight_identity L hd p f hf hdf) (weight_identity L hd p g hg hdg)
    (numerator_abs p g) (numerator_diff p hpeak hp) ?_
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ hm)
  rw [sub_self, abs_zero]
  exact (abs_nonneg _).trans hm


/-- A uniform bound even if the two scores are unrelated. -/
lemma weight_range (p : P) (f : P → ℝ) (hf : window f ∈ E) {d : ℝ} (hd : 0 < d)
    (hdf : (∃ x, 0 < f x) → d ≤ mass L f hf) :
    0 ≤ d * weight L p f hf ∧ d * weight L p f hf ≤ 1 := by
  have hN : 0 ≤ numerator p f :=
    mul_nonneg ((clip_nonneg _).trans (clip_le_peak f p)) (clip_nonneg _)
  have h := weight_identity L hd p f hf hdf
  have hw : 0 ≤ weight L p f hf := by
    by_contra! hneg
    have hp : 0 < max d (mass L f hf) := hd.trans_le (le_max_left _ _)
    have hn := mul_neg_of_pos_of_neg hp hneg
    rw [h] at hn
    exact (not_lt_of_ge hN) hn
  refine ⟨mul_nonneg hd.le hw, ?_⟩
  calc
    _ ≤ max d (mass L f hf) * weight L p f hf :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hw
    _ = _ := h
    _ ≤ 1 := (le_abs_self _).trans (numerator_abs _ _)

/-- This version separates the perturbation scale ε from the two local
factors: a controls the score error, m bounds volume in units of d. -/
lemma scaled_perturbation (hL : Monotone L) (p : P)
    (f g : P → ℝ) (hf : window f ∈ E) (hg : window g ∈ E)
    (S : Set P) (hS : region S ∈ E) {ε d a m : ℝ} (hε : 0 ≤ ε) (hd : 0 < d)
    (ha : 0 ≤ a) (hvol : volume L S hS ≤ d * m)
    (hclose : ∀ x ∈ S, |f x - g x| ≤ ε * a)
    (hoff : ∀ x ∉ S, f x ≤ -1 ∧ g x ≤ -1)
    (hdf : (∃ x, 0 < f x) → d ≤ mass L f hf)
    (hdg : (∃ x, 0 < g x) → d ≤ mass L g hg) :
    d * |weight L p f hf - weight L p g hg| ≤ ε * (a * (2 + m)) := by
  have hεa := mul_nonneg hε ha
  refine (perturbation L hL p f g hf hg S hS hεa hd hclose hoff hdf hdg).trans ?_
  calc
    _ ≤ 2 * (ε * a) + ε * a * (d * m) / d :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvol hεa) hd.le)
    _ = ε * (a * (2 + m)) := by
      rw [show ε * a * (d * m) = ε * a * m * d by ring, mul_div_cancel_right₀ _ hd.ne']
      ring

variable {Ω : Type*} {H : Submodule ℝ (Ω → ℝ)}

/-- Averaged error for two coupled families of scores. The estimate on the
bad set is automatic. No independence of the random sets or factors enters. -/
theorem averaged_perturbation
    (hL : Monotone L) (M : H →ₗ[ℝ] ℝ) (hM : Monotone M) (p : P)
    (f g : Ω → P → ℝ) (hf : ∀ ω, window (f ω) ∈ E) (hg : ∀ ω, window (g ω) ∈ E)
    (hu : (fun ω => weight L p (f ω) (hf ω)) ∈ H)
    (hv : (fun ω => weight L p (g ω) (hg ω)) ∈ H)
    (bad : Set Ω) (hb : region bad ∈ H)
    (S : Ω → Set P) (hS : ∀ ω, region (S ω) ∈ E)
    {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 < d)
    (a m : Ω → ℝ) (ha : ∀ ω, 0 ≤ a ω) (hm : ∀ ω, 0 ≤ m ω)
    (hw : (fun ω => a ω * (2 + m ω)) ∈ H)
    (hvol : ∀ ω ∉ bad, volume L (S ω) (hS ω) ≤ d * m ω)
    (hclose : ∀ ω ∉ bad, ∀ x ∈ S ω, |f ω x - g ω x| ≤ ε * a ω)
    (hoff : ∀ ω ∉ bad, ∀ x ∉ S ω, f ω x ≤ -1 ∧ g ω x ≤ -1)
    (hdf : ∀ ω, (∃ x, 0 < f ω x) → d ≤ mass L (f ω) (hf ω))
    (hdg : ∀ ω, (∃ x, 0 < g ω x) → d ≤ mass L (g ω) (hg ω)) :
    d * |M ⟨_, hu⟩ - M ⟨_, hv⟩| ≤ ε * M ⟨_, hw⟩ + volume M bad hb := by
  let U : H := ⟨_, hu⟩
  let V : H := ⟨_, hv⟩
  let W : H := ⟨_, hw⟩
  let B : H := ⟨_, hb⟩
  have hbound : ∀ ω, |(d • U).val ω - (d • V).val ω| ≤ (ε • W + B).val ω := by
    intro ω
    change |d * weight L p (f ω) (hf ω) - d * weight L p (g ω) (hg ω)| ≤
      ε * (a ω * (2 + m ω)) + bad.indicator (fun _ => (1 : ℝ)) ω
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      have h1 := weight_range L p (f ω) (hf ω) hd (hdf ω)
      have h2 := weight_range L p (g ω) (hg ω) hd (hdg ω)
      have h3 : 0 ≤ ε * (a ω * (2 + m ω)) :=
        mul_nonneg hε (mul_nonneg (ha ω) (add_nonneg (by norm_num) (hm ω)))
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hω, add_zero, ← mul_sub, abs_mul, abs_of_pos hd]
      exact scaled_perturbation L hL p (f ω) (g ω) (hf ω) (hg ω) (S ω) (hS ω)
        hε hd (ha ω) (hvol ω hω) (hclose ω hω) (hoff ω hω) (hdf ω) (hdg ω)
  have result := integral_diff M hM (d • U) (d • V) (ε • W + B) hbound
  rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← mul_sub, abs_mul, abs_of_pos hd] at result
  exact result

#check peak_eq_at_max
#check mass_lower
#check conservation
#check perturbation
#check averaged_perturbation

#print axioms peak_eq_at_max
#print axioms mass_lower
#print axioms conservation
#print axioms perturbation
#print axioms averaged_perturbation

end PolygonTransition
