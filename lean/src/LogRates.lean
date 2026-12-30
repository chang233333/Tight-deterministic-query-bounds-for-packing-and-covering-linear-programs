import LogSeparation

noncomputable section
namespace H6.Bounds
open Pulse Mirror

def rate (ε : ℝ) : ℝ := (1 / ε) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))^2

variable {K b : ℕ} {ε : ℝ}

theorem inv_band (h : Accuracy K ε) :
    36 * ((K:ℝ)+1) ≤ 1/ε ∧ 1/ε ≤ 144 * ((K:ℝ)+1) := by
  have e := (eps_bounds h).1
  rw [le_div_iff₀ e, div_le_iff₀ e]
  have lo := (lt_div_iff₀ (by positivity : (0:ℝ) < 36*((K:ℝ)+1))).mp h.2
  have hi := (div_le_iff₀ (by positivity : (0:ℝ) < 144*((K:ℝ)+1))).mp h.1
  constructor <;> linarith

theorem log_room (h : Accuracy K ε) : 2 ≤ Real.log (1/ε) := by
  have a : (2:ℝ)^4 ≤ 1/ε := by
    linarith [(inv_band h).1,Nat.cast_nonneg (α:=ℝ) K]
  have t := Real.log_le_log (by norm_num : (0:ℝ) < 2^4) a
  rw [Real.log_pow] at t
  push_cast at t
  linarith [log_base.1]

theorem log_band {a d : ℕ} (hb : 4 ≤ b) (h : Accuracy K ε)
    (lo : 2^width b ≤ (K+1)^a) (hi : K+1 ≤ 2^(d*width b)) :
    (width b:ℝ) ≤ 2*(a:ℝ)*Real.log (1/ε) ∧
    Real.log (1/ε) ≤ (d+8:ℝ)*width b := by
  have e := (eps_bounds h).1
  have wp : (1:ℝ) ≤ width b := by
    exact_mod_cast width_pos (b:=b) (by omega)
  have low : (2:ℝ)^width b ≤ (1/ε)^a := by
    apply le_trans (b:=((K:ℝ)+1)^a) (by exact_mod_cast lo)
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [(inv_band h).1,Nat.cast_nonneg (α:=ℝ) K]) _
  have up : (1:ℝ)/ε ≤ 2^(8+d*width b) := by
    rw [pow_add]
    have kn : (K:ℝ)+1 ≤ 2^(d*width b) := by exact_mod_cast hi
    linarith [(inv_band h).2,Nat.cast_nonneg (α:=ℝ) K]
  have left := Real.log_le_log (by positivity : (0:ℝ) < 2^width b) low
  rw [Real.log_pow,Real.log_pow] at left
  have right := log_cap (by positivity : (0:ℝ) < 1/ε) up
  push_cast at right
  constructor
  · linarith [mul_le_mul_of_nonneg_left log_base.1 (Nat.cast_nonneg (α:=ℝ) (width b))]
  · linarith

theorem second_log {a d : ℝ} (hb : 4 ≤ b) (ha : 1 ≤ a) (hd : 1 ≤ d)
    {x : ℝ} (hx : 2 ≤ x) (low : (width b:ℝ) ≤ a*x) (up : x ≤ d*width b) :
    (b:ℝ) ≤ (4*a+2)*Real.log x ∧ Real.log x ≤ (d+3)*(b:ℝ) := by
  have bp : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have xp : 0 < x := by linarith
  have ap : 0 < a := by linarith
  have dp : 0 < d := by linarith
  have bpos : 0 < (b:ℝ) := by linarith
  have b2 : (2:ℝ)^b ≤ width b := by
    unfold width delay
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ bp)
  have h := Real.log_le_log (by positivity : (0:ℝ) < 2^b) (b2.trans low)
  rw [Real.log_pow, Real.log_mul ap.ne' xp.ne'] at h
  have h2 := Real.log_le_log xp up
  unfold width delay at h2
  push_cast at h2
  rw [Real.log_mul dp.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow] at h2
  push_cast at h2
  have xlog := log_base.1.trans (Real.log_le_log (by norm_num) hx)
  constructor
  · linarith only [h,Real.log_le_sub_one_of_pos ap,
      mul_le_mul_of_nonneg_left log_base.1 bpos.le,
      mul_le_mul_of_nonneg_left xlog ap.le]
  · linarith only [h2,Real.log_le_sub_one_of_pos dp, Real.log_le_sub_one_of_pos bpos,
      mul_le_mul_of_nonneg_left log_base.2 bpos.le, mul_le_mul_of_nonneg_left bp dp.le]

def factor (b : ℕ) : ℝ := (delay b:ℝ) * b
theorem factor_width (b : ℕ) : factor b * b = (width b:ℝ) := by
  unfold factor width
  push_cast
  ring

theorem cost_factor (K b : ℕ) : (cost K b:ℝ) = ((K:ℝ)+1)*(factor b)^2 := by
  rw [cost,width_expr]
  unfold width factor
  push_cast
  ring

theorem ratio_band {a d : ℕ} (ha : 1 ≤ a) (hb : 4 ≤ b) (h : Accuracy K ε)
    (lo : 2^width b ≤ (K+1)^a) (hi : K+1 ≤ 2^(d*width b)) :
    let R := Real.log (1/ε) / Real.log (Real.log (1/ε))
    factor b ≤ 2*(a:ℝ)*(d+11:ℝ)*R ∧ R ≤ (d+8:ℝ)*(8*a+2:ℝ)*factor b := by
  have u := log_band hb h lo hi
  have ap : (1:ℝ) ≤ a := by exact_mod_cast ha
  have dp := Nat.cast_nonneg (α:=ℝ) d
  have t := second_log hb (by linarith : (1:ℝ) ≤ 2*a)
    (by linarith : (1:ℝ) ≤ d+8) (log_room h) u.1 u.2
  have fp : 0 ≤ factor b := by unfold factor; positivity
  have lp := Real.log_pos (show 1 < Real.log (1/ε) by linarith [log_room h])
  dsimp only
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ lp]
    calc
      _ ≤ factor b * (((d:ℝ)+8+3)*b) := mul_le_mul_of_nonneg_left t.2 fp
      _ = ((d:ℝ)+11)*(width b:ℝ) := by rw [← factor_width]; ring
      _ ≤ ((d:ℝ)+11)*(2*(a:ℝ)*Real.log (1/ε)) := by gcongr; exact u.1
      _ = _ := by ring
  · rw [div_le_iff₀ lp]
    calc
      _ ≤ ((d:ℝ)+8)*width b := u.2
      _ = (((d:ℝ)+8)*factor b)*b := by rw [← factor_width]; ring
      _ ≤ (((d:ℝ)+8)*factor b)*((4*(2*(a:ℝ))+2)*Real.log (Real.log (1/ε))) :=
        mul_le_mul_of_nonneg_left t.1 (by positivity)
      _ = _ := by ring

theorem rate_band {a d : ℕ} (ha : 1 ≤ a) (hb : 4 ≤ b) (h : Accuracy K ε)
    (lo : 2^width b ≤ (K+1)^a) (hi : K+1 ≤ 2^(d*width b)) :
    (cost K b:ℝ) ≤ (2*(a:ℝ)*(d+11:ℝ))^2 * rate ε ∧
    rate ε ≤ 144*((d+8:ℝ)*(8*a+2:ℝ))^2 * cost K b := by
  obtain ⟨m,n⟩ := ratio_band ha hb h lo hi
  have fp : 0 ≤ factor b := by unfold factor; positivity
  have xp : 0 < Real.log (1/ε) := by linarith [log_room h]
  have lp := Real.log_pos (show 1 < Real.log (1/ε) by linarith [log_room h])
  have ep := (eps_bounds h).1
  have inv : (K:ℝ)+1 ≤ 1/ε := by linarith [(inv_band h).1,Nat.cast_nonneg (α:=ℝ) K]
  rw [cost_factor,rate]
  constructor
  · apply le_trans (mul_le_mul inv (pow_le_pow_left₀ fp m 2) (sq_nonneg _) (by positivity))
    exact le_of_eq (by ring)
  · have nn := div_nonneg xp.le lp.le
    apply le_trans (mul_le_mul (inv_band h).2 (pow_le_pow_left₀ nn n 2)
      (sq_nonneg _) (by positivity))
    exact le_of_eq (by ring)

#print axioms factor_width
#print axioms rate_band
#print axioms inv_band
#print axioms log_room
#print axioms log_band
#print axioms second_log
#print axioms cost_factor
#print axioms ratio_band
end H6.Bounds
