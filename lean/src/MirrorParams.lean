import MirrorProtocol

/-! Dyadic parameters. Choosing the budgets needs no evaluation of real logarithms. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Game I J} {c : Config}

variable [Nonempty I] [Nonempty J] [DecidableEq I]

def dyadic (k q : ℕ) (large : 2 ≤ k) : Config where
  r := (2:ℝ)^k
  η := 1 / (32*((2:ℝ)^k)^2)
  q := q
  large := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) large
    norm_num at this
    exact this
  pos := by positivity
  cap := by
    have hp : (0:ℝ) < 2^k := by positivity
    apply le_of_eq
    field_simp
    ring

theorem log_base : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem budget_unit {k q : ℕ} (large : 2 ≤ k) :
    (k:ℝ)/10 ≤ charge (dyadic k q large) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 3^5)
    (by norm_num : (3:ℝ)^5 ≤ 2^8)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  change (k:ℝ)/10 ≤ Real.log ((2:ℝ)^k/3)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow]
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast large
  have a := mul_le_mul_of_nonneg_right k2 (show 0 ≤ Real.log 2 by linarith [log_base.1])
  have b := mul_le_mul_of_nonneg_left log_base.1 (Nat.cast_nonneg (α:=ℝ) k)
  linarith

theorem log_cap {x : ℝ} (pos : 0 < x) {n : ℕ} (bound : x ≤ 2^n) :
    Real.log x ≤ n := by
  have b := Real.log_le_log pos bound
  rw [Real.log_pow] at b
  linarith [mul_le_mul_of_nonneg_left log_base.2 (Nat.cast_nonneg (α:=ℝ) n)]

theorem integer_upper {k q B a T U : ℕ} (large : 2 ≤ k)
    (width : size J ≤ (2:ℝ)^B) (degree_budget : B ≤ k*q)
    (height : size I * size J * ((2:ℝ)^k)^2 ≤ 2^a)
    {ε : ℝ} (ep : 0 < ε) (em : ε ≤ 1)
    (rounds : 2 * ((a:ℝ) + (2*B+4)) ≤ ε * (T * (1 / (32*((2:ℝ)^k)^2))))
    (fixes : 10*((B:ℝ) + 2*((q:ℝ)+1)*(T * (1 / (32*((2:ℝ)^k)^2)))) ≤ (U:ℝ)*k)
    (A : Game I J) (data : Data A) :
    let run := play A (solve (dyadic k q large) T U)
    Solves A ε run.1 ∧ run.2 ≤ 1+3*T+2*U := by
  let c := dyadic k q large
  have fit : Fits c J := by
    change size J ≤ ((2:ℝ)^k)^q
    rw [← pow_mul]
    exact width.trans (pow_le_pow_right₀ (by norm_num) degree_budget)
  have mi := size_pos I
  have nj := size_pos J
  have n := log_cap nj width
  have cap : loss c I J ≤ a := log_cap (mul_pos (mul_pos mi nj) (sq_pos_of_pos c.rpos)) height
  have h : Horizon c I J ε T := by
    refine ⟨ep,em,?_⟩
    change 2 * (loss c I J + (2*Real.log (size J)+4)) ≤ ε * (T * (1 / (32*((2:ℝ)^k)^2)))
    linarith only [cap,n,rounds]
  have allow : Allows c J T U := by
    have b : (U:ℝ)*((k:ℝ)/10) ≤ (U:ℝ)*charge c :=
      mul_le_mul_of_nonneg_left (budget_unit large) (Nat.cast_nonneg _)
    have eq : growth c T =
        2*((q:ℝ)+1)*(T * (1 / (32*((2:ℝ)^k)^2))) := by
      simp [growth,degree,time,c,dyadic]
    unfold Allows
    rw [eq]
    linarith only [n,b,fixes]
  exact finite_upper fit h allow A data

#print axioms log_base
#print axioms budget_unit
#print axioms log_cap
#print axioms integer_upper
end H6.Mirror
