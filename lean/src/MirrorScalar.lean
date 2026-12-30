import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar estimates for the rational two-pass update. -/
noncomputable section
namespace H6.Mirror

def den (s : ℝ) := 1 - s / 2
def rate (s : ℝ) := 1 / den s ^ 2

variable {s t h : ℝ}

theorem den_pos (hs : s ≤ 1/16) : 0 < den s := by unfold den; linarith

theorem rate_pos (hs : s ≤ 1/16) : 0 < rate s := by
  have := den_pos hs
  unfold rate
  positivity

theorem rate_le (hs : s ≤ 1/16) : rate s ≤ 3/2 := by
  rw [rate,div_le_iff₀ (sq_pos_of_pos (den_pos hs))]
  have b : 31/32 ≤ den s := by unfold den; linarith
  nlinarith

theorem rate_ge (lo : -(1/16) ≤ h) (hi : h ≤ 1/16) : 3/4 ≤ rate h := by
  rw [rate,le_div_iff₀ (sq_pos_of_pos (den_pos hi))]
  have b : den h ≤ 33/32 := by unfold den; linarith
  nlinarith [den_pos hi]

theorem change (hi : h ≤ 1/16) :
    rate h - 1 = (1-h/4)/den h^2 * h := by
  have nz := (den_pos hi).ne'
  rw [rate]
  field_simp
  unfold den
  ring

theorem rate_square (lo : -(1/16) ≤ h) (hi : h ≤ 1/16) :
    (rate h-1)^2 ≤ 2*h^2 := by
  have hp := den_pos hi
  have nn : 0 ≤ (1-h/4)/den h^2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  have up : (1-h/4)/den h^2 ≤ 4/3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    have b : 31/32 ≤ den h := by unfold den; linarith
    nlinarith
  rw [change hi,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem reserve (x : ℝ) (hi : h ≤ 1/16) :
    x * rate h - x = x * rate h * h - x * rate h * h^2 / 4 := by
  have nz := (den_pos hi).ne'
  unfold rate
  field_simp
  unfold den
  ring

theorem log_lower (hs : s ≤ 1/16) : s ≤ Real.log (rate s) := by
  rw [rate,one_div,Real.log_inv,Real.log_pow]
  have le := Real.log_le_sub_one_of_pos (den_pos hs)
  unfold den at le ⊢
  norm_num
  linarith

theorem log_upper (hs : s ≤ h) (hp : 0 < h) (hi : h ≤ 1/16) :
    Real.log (rate s) ≤ 2*h := by
  have dp := den_pos (hs.trans hi)
  have le := Real.log_le_sub_one_of_pos (inv_pos.mpr dp)
  have ub : (den s)⁻¹ ≤ h + 1 := by
    rw [inv_le_iff_one_le_mul₀ dp]
    unfold den
    nlinarith
  rw [rate,one_div,Real.log_inv,Real.log_pow]
  rw [Real.log_inv] at le
  norm_num
  linarith

theorem remainder {x p y : ℝ} (pos : 0 < y)
    (eq : y - x = y*t - y*t^2/4) :
    y - x - p*t ≤ (y-p)^2 / y := by
  rw [le_div_iff₀ pos]
  rw [eq]
  nlinarith [sq_nonneg (2*(y-p)-y*t)]

theorem diff_sq {x : ℝ} (px : 0 < x) (hs : s ≤ 1/16) (ht : t ≤ 1/16) :
    (x*rate t - x*rate s)^2 / (x*rate t) =
      x*rate s * (t-s)^2 / (4*den s^2) * ((den s + den t)/den t)^2 := by
  have ns := (den_pos hs).ne'
  have nt := (den_pos ht).ne'
  have nx := px.ne'
  unfold rate
  field_simp
  unfold den
  ring

theorem scalar_cost {x η S C : ℝ} (px : 0 < x)
    (hs : s ≤ 1/16) (ht : t ≤ 1/16)
    (ratio : 3/4 * den s ≤ den t) (ep : 0 < η) (cp : 0 ≤ C)
    (signal : η*S ≤ den s^2)
    (cauchy : (t-s)^2 ≤ η^2*S*C) :
    x * rate t - x ≤ (x * rate s) * t + 2*η*(x * rate s)*C := by
  have ps := rate_pos hs
  have dt := den_pos ht
  have ds := den_pos hs
  have b : (den s + den t)/den t ≤ 7/3 :=
    (div_le_iff₀ dt).mpr (by linarith)
  have low : 0 ≤ (den s + den t)/den t := by positivity
  have sq : ((den s + den t)/den t)^2 ≤ 8 := by nlinarith
  have cost := remainder (p := x*rate s) (mul_pos px (rate_pos ht)) (reserve x ht)
  rw [diff_sq px hs ht] at cost
  apply sub_le_iff_le_add'.mp
  apply cost.trans
  apply le_trans (mul_le_mul_of_nonneg_left sq (by positivity))
  have z : (t-s)^2 ≤ η * C * den s^2 := by
    calc
      _ ≤ η^2*S*C := cauchy
      _ = η*C*(η*S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left signal (by positivity)
  calc
    _ ≤ x*rate s*(η*C*den s^2)/(4*den s^2)*8 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left z (by positivity)) (by positivity)) (by norm_num)
    _ = _ := by field_simp; ring

#print axioms den_pos
#print axioms rate_pos
#print axioms rate_le
#print axioms rate_ge
#print axioms change
#print axioms rate_square
#print axioms reserve
#print axioms log_lower
#print axioms log_upper
#print axioms remainder
#print axioms diff_sq
#print axioms scalar_cost
end H6.Mirror
