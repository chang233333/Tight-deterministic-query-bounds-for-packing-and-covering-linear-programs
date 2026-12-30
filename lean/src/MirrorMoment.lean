import MirrorEnergy

/-! Power-sum contraction and regular-step growth. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Game I J} {c : Config}

def powers (c : Config) (g : J → ℝ) (j : J) := g j ^ degree c
def mom (c : Config) (g : J → ℝ) := mass (powers c g)
def pot (c : Config) (g : J → ℝ) := max 1 (mom c g)
def mix (c : Config) (g : J → ℝ) (j : J) := powers c g j / mom c g
variable {g b : J → ℝ} {x y : I → ℝ}

theorem pot_pos (c : Config) (g : J → ℝ) : 0 < pot c g :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem normal {x : I → ℝ} (p : NN x) (h : 0 < mass x) :
    Pr (fun i => x i / mass x) := by
  refine ⟨fun i => div_nonneg (p i) h.le,?_⟩
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self h.ne'

theorem above (c : Config) (ng : NN g) (over : ¬ Regular c g) :
    c.r ≤ mom c g ∧ (c.r^2)^degree c ≤ mom c g := by
  unfold Regular at over
  push_neg at over
  obtain ⟨j,hj⟩ := over
  have h : (c.r^2)^degree c ≤ mom c g := by
    have hn : NN (powers c g) := fun i => pow_nonneg (ng i) _
    exact (pow_le_pow_left₀ (sq_nonneg _) hj.le _).trans (single hn j)
  refine ⟨le_trans ?_ h,h⟩
  have hq := one_le_pow₀ (n:=c.q) c.one
  rw [degree,pow_succ]
  nlinarith [c.large,mul_le_mul_of_nonneg_right hq (sq_nonneg c.r)]

theorem mix_simplex (c : Config) (ng : NN g) (over : ¬ Regular c g) :
    Pr (mix c g) := normal (x:=powers c g) (fun i => pow_nonneg (ng i) _)
      (c.rpos.trans_le (above c ng over).1)

theorem small_tail (ng : NN g) (fit : Fits c J) (over : ¬ Regular c g) :
    size J * (c.r*c.r^degree c) ≤ mom c g := by
  have hr := c.rpos
  calc
    _ ≤ c.r^c.q * (c.r*c.r^degree c) := mul_le_mul_of_nonneg_right fit (by positivity)
    _ = (c.r^2)^degree c := by
      rw [← mul_assoc,← pow_succ, ← show degree c = c.q+1 from rfl,← mul_pow,← sq]
    _ ≤ _ := (above c ng over).2

theorem one_power (c : Config) {a b : ℝ} (pos : 0 ≤ b) (le : b ≤ a) :
    c.r * b^degree c ≤ c.r*c.r^degree c + a^degree c*b := by
  have hr := c.rpos
  have ha := pos.trans le
  by_cases h : a ≤ c.r
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos (le.trans h) _) hr.le)
      (mul_nonneg (pow_nonneg ha _) pos)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [degree,pow_succ b,pow_succ a,← mul_assoc,mul_comm (a^c.q)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_of_not_ge h)
    (pow_le_pow_left₀ pos le _) (pow_nonneg pos _) ha) pos

theorem estimate (ng : NN g) (fit : Fits c J) (over : ¬ Regular c g)
    (nb : NN b) (le : ∀ j, b j ≤ g j) :
    c.r * mom c b ≤ mom c g + mom c g * dot (mix c g) b := by
  have pm := c.rpos.trans_le (above c ng over).1
  have eq : mom c g * dot (mix c g) b = dot (powers c g) b := by
    unfold dot
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold mix
    rw [← mul_assoc,mul_div_cancel₀ _ pm.ne']
  rw [eq]
  apply le_trans _ (add_le_add_right (small_tail ng fit over) _)
  rw [← mass_const]
  unfold mom mass dot
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => one_power c (nb j) (le j)

theorem overload (ng : NN g) (fit : Fits c J) (over : ¬ Regular c g) :
    2 < dot (mix c g) g := by
  have pm := c.rpos.trans_le (above c ng over).1
  have le := estimate ng fit over ng (fun _ => le_rfl)
  apply lt_of_mul_lt_mul_left _ pm.le
  linarith only [le,pm,mul_le_mul_of_nonneg_right c.large pm.le]

theorem contraction (ng : NN g) (fit : Fits c J) (over : ¬ Regular c g)
    (nb : NN b) (le : ∀ j, b j ≤ g j) (paid : dot (mix c g) b ≤ 2) :
    Real.log (pot c b) + Real.log (c.r/3) ≤ Real.log (pot c g) := by
  have pm := (above c ng over).1
  have h := estimate ng fit over nb le
  have pay := mul_le_mul_of_nonneg_left paid (c.rpos.trans_le pm).le
  have m := le_max_right (1:ℝ) (mom c g)
  have h' : pot c b * (c.r/3) ≤ pot c g := by
    unfold pot
    rcases le_total 1 (mom c b) with hx|hx
    · rw [max_eq_right hx]
      linarith
    rw [max_eq_left hx]
    linarith [c.rpos]
  have pp := pot_pos c b
  have rp : 0 < c.r/3 := by linarith [c.rpos]
  rw [← Real.log_mul pp.ne' rp.ne']
  exact Real.log_le_log (mul_pos pp rp) h'

theorem movement (data : Data A) (c : Config) (px : Pos x)
    (nn : NN y) :
    Real.log (pot c (left A (predict c x y))) ≤
      Real.log (pot c (left A x)) + 2 * degree c * c.η := by
  let e := Real.exp (2*c.η)
  have boost : 1 ≤ e := Real.one_le_exp_iff.mpr (by linarith [c.pos])
  have pe : 0 < e := Real.exp_pos _
  have stretch (i : I) : predict c x y i ≤ e * x i := by
    have b := signal_bound c nn i
    have h : rate (signal c y i) ≤ e :=
      (Real.log_le_iff_le_exp (rate_pos (b.trans c.small))).mp (log_upper b c.pos c.small)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h (px i).le
  have ng := load_nn data (predict_pos c px nn).nn
  have b := load_scl data e stretch
  have inc : mom c (left A (predict c x y)) ≤ e^(degree c) * mom c (left A x) := by
    unfold mom mass
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have t := pow_le_pow_left₀ (ng j) (b j) (degree c)
    rwa [mul_pow] at t
  have dp := pot_pos c (left A (predict c x y))
  have hp := pot_pos c (left A x)
  have bound : pot c (left A (predict c x y)) ≤ e^degree c * pot c (left A x) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ boost) (le_max_left _ _)
    · exact inc.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg pe.le _))
  have h := Real.log_le_log dp bound
  rw [Real.log_mul (pow_pos pe _).ne' hp.ne',Real.log_pow,
      show Real.log e = 2*c.η by exact Real.log_exp _] at h
  linarith

#print axioms pot_pos
#print axioms normal
#print axioms above
#print axioms mix_simplex
#print axioms small_tail
#print axioms one_power
#print axioms estimate
#print axioms overload
#print axioms contraction
#print axioms movement
end H6.Mirror
