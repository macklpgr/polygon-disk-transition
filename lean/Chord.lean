import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Which rotation minimises support toward the cut?

We start at the support formulas in section 2 of the one-cut note.  The unit of
rotation is the angle h between consecutive regular normals.  The half-angle
of the cut is γ h / 2.  For a centred phase t, each representative has the
form j + t with j integral.  If |j + t| ≤ k an endpoint of the cut supports
the copy. Outside that range the full regular support is unchanged.

The proofs below check the optimisation over all integer branches, allowing
both signs of a half-turn of the phase. The derivation of the two support
formulas from the polygon and its probabilistic applications are separate.
-/

namespace Chord

open Real

theorem branch_bounds {t γ k : ℝ} (j : ℤ)
    (ht : |t| ≤ 1 / 2) (hg : 1 ≤ γ)
    (hk : k ≤ 1 ∨ k + 1/2 ≤ γ) (hjk : |(j : ℝ) + t| ≤ k) :
    |t| ≤ |(j : ℝ) + t| ∧ |(j : ℝ) + t| + |t| ≤ γ := by
  obtain ⟨htl, htr⟩ := abs_le.mp ht
  have small : k ≤ 1 → |(j : ℝ) + t| + |t| ≤ 1 := by
    intro hk'
    obtain ⟨hl, hr⟩ := abs_le.mp (hjk.trans hk')
    have hl' : (-2 : ℝ) < (j : ℝ) := by linarith
    have hr' : (j : ℝ) < 2 := by linarith
    have hl'' : -2 < j := by exact_mod_cast hl'
    have hr'' : j < 2 := by exact_mod_cast hr'
    have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl | rfl
    · norm_num at hl hr ⊢
      rw [abs_of_nonpos (by linarith : -1 + t ≤ 0), abs_of_nonneg (by linarith : 0 ≤ t)]
      linarith
    · norm_num
      linarith
    · norm_num at hl hr ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 + t), abs_of_nonpos (by linarith : t ≤ 0)]
      linarith
  constructor
  · rcases lt_trichotomy j 0 with hj | rfl | hj
    · have h : j ≤ -1 := by omega
      have h' : (j : ℝ) ≤ -1 := by exact_mod_cast h
      linarith [neg_le_abs ((j : ℝ) + t)]
    · simp
    · have h : 1 ≤ j := by omega
      have h' : 1 ≤ (j : ℝ) := by exact_mod_cast h
      linarith [le_abs_self ((j : ℝ) + t)]
  · rcases hk with hk | hk
    · exact (small hk).trans hg
    · linarith

noncomputable def endpoint (c γ h t : ℝ) : ℝ :=
  c * cos (γ * h / 2 - h * |t|) / cos (γ * h / 2)

theorem endpoint_min {t γ k h c : ℝ} (j : ℤ)
    (ht : |t| ≤ 1 / 2) (hg : 1 ≤ γ)
    (hk : k ≤ 1 ∨ k + 1/2 ≤ γ) (hjk : |(j : ℝ) + t| ≤ k)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hφ : γ * h / 2 < π / 2) :
    endpoint c γ h t ≤ endpoint c γ h (j + t) := by
  obtain ⟨hu, hv⟩ := branch_bounds j ht hg hk hjk
  have hφ' : 0 ≤ γ * h / 2 := by nlinarith
  have hcos : 0 < cos (γ * h / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  have hangle : abs (γ * h / 2 - h * |(j : ℝ) + t|) ≤ γ * h / 2 - h * |t| := by
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left hv hh]
    · linarith [mul_le_mul_of_nonneg_left hu hh]
  have hπ : γ * h / 2 - h * |t| ≤ π := by
    linarith [Real.pi_pos, mul_nonneg hh (abs_nonneg t)]
  have hcomp := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ hangle
  rw [Real.cos_abs] at hcomp
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp hc) hcos.le

/-- The full support H is constant over the integer branches of a single phase.
The condition hsub expresses inclusion of the cut polygon in its parent. -/
theorem aligned_min {t γ k h c H : ℝ}
    (ht : |t| ≤ 1 / 2) (hg : 1 ≤ γ) (hkl : 1 / 2 ≤ k)
    (hk : k ≤ 1 ∨ k + 1/2 ≤ γ) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hφ : γ * h / 2 < π / 2) (hsub : endpoint c γ h t ≤ H) :
    IsLeast (Set.range fun j : ℤ =>
      if |(j : ℝ) + t| ≤ k then endpoint c γ h (j + t) else H)
      (endpoint c γ h t) := by
  constructor
  · refine ⟨0, ?_⟩
    simp [ht.trans hkl]
  · rintro _ ⟨j, rfl⟩
    dsimp
    split
    · exact endpoint_min j ht hg hk (by assumption) hh hc hφ
    · exact hsub

#print axioms Chord.aligned_min
#check Chord.aligned_min

end Chord
