import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential margin for the polygon end of the transition

Here w is the absolute centred rotation coordinate, v is the translation
length and s is the lower of the two peak heights above a minimum. The
geometric input is the pair of upper bounds on s. The probabilistic inputs
are two scalar lower bounds for the residual void exponent Λ, obtained in
the written argument by Jensen's inequality and symmetry.

This file proves the margin and the real-power estimate after multiplying
by the void probability. It does not construct the Poisson process, derive
the input bounds from that process, or sum over the covering boxes.
-/

namespace PolygonTransition.Tail

open Real

variable {a w v s c Λ : ℝ}

/-- The half-period cap and the quadratic bound together separate the
smaller peak from the cost. -/
theorem cost_bounds
    (ha : 0 < a) (hw : 0 ≤ w) (hhalf : w ≤ a / 2)
    (hc : c = w - w ^ 2 / a)
    (hs : s ≤ min (w ^ 2 / a) (3 * a / 16)) :
    w / 2 ≤ c ∧ c ≤ w ∧ s ≤ 4 * c / 5 := by
  have hq : w ^ 2 / a ≤ w / 2 := by
    apply (div_le_iff₀ ha).mpr
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr hhalf)]
  have h0 : 0 ≤ w ^ 2 / a := div_nonneg (sq_nonneg w) ha.le
  refine ⟨by linarith only [hc, hq], by linarith only [hc, h0], ?_⟩
  obtain ⟨hsq, hcap⟩ := le_min_iff.mp hs
  by_cases hsmall : w ≤ 3 * a / 8
  · have h : w ^ 2 / a ≤ 3 * w / 8 := by
      apply (div_le_iff₀ ha).mpr
      nlinarith only [mul_nonneg hw (sub_nonneg.mpr hsmall)]
    linarith only [hsq, hc, h, hw]
  · have hleft : 0 ≤ w - 3 * a / 8 := sub_nonneg.mpr (le_of_not_ge hsmall)
    have hright : 0 ≤ 5 * a / 8 - w := by linarith only [hhalf, ha]
    have h : w ^ 2 / a ≤ w - 15 * a / 64 := by
      apply (div_le_iff₀ ha).mpr
      nlinarith only [mul_nonneg hleft hright]
    linarith only [hcap, hc, h]

/-- No division by a zero cost is needed in the Jensen hypothesis. -/
theorem void_margin
    (ha : 0 < a) (hw : 0 ≤ w) (hhalf : w ≤ a / 2)
    (hv : 0 ≤ v) (hc : c = w - w ^ 2 / a) (hs0 : 0 ≤ s)
    (hs : s ≤ min (w ^ 2 / a) (3 * a / 16))
    (hJ : 0 < c → 0 ≤ s → s ≤ c → 2 * s + (c - s) ^ 2 / (2 * c) ≤ Λ)
    (hV : s + 2 * v / π ≤ Λ) :
    2 * s + (w + v) / 200 ≤ Λ := by
  obtain ⟨hcost, _, hpeak⟩ := cost_bounds ha hw hhalf hc hs
  have htrans : s + v / 2 ≤ Λ := by
    refine le_trans (add_le_add le_rfl ?_) hV
    apply (le_div_iff₀ Real.pi_pos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left Real.pi_le_four hv]
  by_cases hpos : 0 < c
  · have hsq : c / 50 ≤ (c - s) ^ 2 / (2 * c) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * c)).mpr
      have hlow : 0 ≤ c - s - c / 5 := by linarith only [hpeak]
      have hhigh : 0 ≤ c - s + c / 5 := by linarith only [hpeak, hpos]
      nlinarith only [mul_nonneg hlow hhigh]
    have hj := hJ hpos hs0 (by linarith only [hpeak, hpos])
    have hmix := add_le_add (mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 99))
      htrans
    linarith only [hmix, hsq, hpeak, hcost, hw]
  · linarith only [htrans, hv, hpos, hcost, hw, hpeak]

/-- Raising the score factor to 1 + 1/1000 leaves positive exponential
decay whenever w + v is positive. -/
theorem moment_margin
    (ha : 0 < a) (hw : 0 ≤ w) (hhalf : w ≤ a / 2)
    (hv : 0 ≤ v) (hc : c = w - w ^ 2 / a) (hs0 : 0 ≤ s)
    (hs : s ≤ min (w ^ 2 / a) (3 * a / 16))
    (hJ : 0 < c → 0 ≤ s → s ≤ c → 2 * s + (c - s) ^ 2 / (2 * c) ≤ Λ)
    (hV : s + 2 * v / π ≤ Λ) :
    2 * s * (1 + 1 / 1000) + (w + v) / 250 ≤ Λ := by
  have hm := void_margin ha hw hhalf hv hc hs0 hs hJ hV
  have hs' : s ≤ w / 2 := by
    refine le_trans (le_min_iff.mp hs).1 ((div_le_iff₀ ha).mpr ?_)
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr hhalf)]
  linarith only [hm, hs', hv]

theorem strict_margin
    (ha : 0 < a) (hw : 0 ≤ w) (hhalf : w ≤ a / 2)
    (hv : 0 ≤ v) (hc : c = w - w ^ 2 / a) (hs0 : 0 ≤ s)
    (hs : s ≤ min (w ^ 2 / a) (3 * a / 16))
    (hJ : 0 < c → 0 ≤ s → s ≤ c → 2 * s + (c - s) ^ 2 / (2 * c) ≤ Λ)
    (hV : s + 2 * v / π ≤ Λ) (hpos : 0 < w + v) :
    2 * s * (1 + 1 / 1000) < Λ := by
  linarith only [moment_margin ha hw hhalf hv hc hs0 hs hJ hV, hpos]

private lemma exp_factor (ha : 0 < a) (hs : s ≤ w ^ 2 / a) :
    a * (exp (2 * s) - 1) ≤ (2 * w ^ 2) * exp (2 * s) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * s)))
    (exp_pos (2 * s)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hx : exp (2 * s) - 1 ≤ 2 * s * exp (2 * s) := by linarith only [h]
  calc
    _ ≤ a * (2 * s * exp (2 * s)) := mul_le_mul_of_nonneg_left hx ha.le
    _ = 2 * (s * a) * exp (2 * s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hs) (by norm_num)) (exp_pos _).le

private lemma moment_bound {t : ℝ} (ha : 0 < a) (hs0 : 0 ≤ s)
    (hs : s ≤ w ^ 2 / a) (hm : 2 * s * (1 + 1 / 1000) - Λ ≤ t) :
    (a * (exp (2 * s) - 1)) ^ (1 + 1 / 1000 : ℝ) * exp (-Λ) ≤
      (2 * w ^ 2) ^ (1 + 1 / 1000 : ℝ) * exp t := by
  have h0 : 0 ≤ exp (2 * s) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith only [hs0]))
  have hbase : 0 ≤ 2 * w ^ 2 := by positivity
  have hx := Real.rpow_le_rpow (mul_nonneg ha.le h0)
    (exp_factor ha hs) (by norm_num : (0 : ℝ) ≤ 1 + 1 / 1000)
  refine (mul_le_mul_of_nonneg_right hx (exp_pos (-Λ)).le).trans ?_
  rw [Real.mul_rpow hbase (exp_pos _).le, ← Real.exp_mul,
    mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hbase _)
  apply Real.exp_le_exp.mpr
  linarith only [hm]

/-- The pointwise factor in the moment estimate, including the void probability. -/
theorem integrand_bound
    (ha : 0 < a) (hw : 0 ≤ w) (hhalf : w ≤ a / 2)
    (hv : 0 ≤ v) (hc : c = w - w ^ 2 / a) (hs0 : 0 ≤ s)
    (hs : s ≤ min (w ^ 2 / a) (3 * a / 16))
    (hJ : 0 < c → 0 ≤ s → s ≤ c → 2 * s + (c - s) ^ 2 / (2 * c) ≤ Λ)
    (hV : s + 2 * v / π ≤ Λ) :
    (a * (exp (2 * s) - 1)) ^ (1 + 1 / 1000 : ℝ) * exp (-Λ) ≤
      (2 * w ^ 2) ^ (1 + 1 / 1000 : ℝ) * exp (-(w + v) / 250) := by
  have hm := moment_margin ha hw hhalf hv hc hs0 hs hJ hV
  apply moment_bound ha hs0 (le_min_iff.mp hs).1
  linarith only [hm]

/-- In a unit box, the actual peak r is at most s + 1 and its rotation
coordinate in absolute value is at most w + 1. Lowering the test height
by four can reduce the void exponent by at most eight. -/
theorem box_bound {r Λ' : ℝ}
    (ha : 0 < a) (hw : 0 ≤ w) (hhalf : w ≤ a / 2)
    (hv : 0 ≤ v) (hc : c = w - w ^ 2 / a) (hs0 : 0 ≤ s)
    (hs : s ≤ min (w ^ 2 / a) (3 * a / 16))
    (hJ : 0 < c → 0 ≤ s → s ≤ c → 2 * s + (c - s) ^ 2 / (2 * c) ≤ Λ)
    (hV : s + 2 * v / π ≤ Λ)
    (hr0 : 0 ≤ r) (hr : r ≤ s + 1) (hrq : r ≤ (w + 1) ^ 2 / a)
    (hloss : Λ - 8 ≤ Λ') :
    (a * (exp (2 * r) - 1)) ^ (1 + 1 / 1000 : ℝ) * exp (-Λ') ≤
      (2 * (w + 1) ^ 2) ^ (1 + 1 / 1000 : ℝ) * exp (11 - (w + v) / 250) := by
  have hm := moment_margin ha hw hhalf hv hc hs0 hs hJ hV
  apply moment_bound ha hr0 hrq
  linarith only [hm, hr, hloss]

#check cost_bounds
#check void_margin
#check moment_margin
#check strict_margin
#check integrand_bound
#check box_bound

#print axioms cost_bounds
#print axioms void_margin
#print axioms moment_margin
#print axioms strict_margin
#print axioms integrand_bound
#print axioms box_bound

end PolygonTransition.Tail
