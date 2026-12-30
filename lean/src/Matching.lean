import PulseRange

/-! Finite matching query bounds throughout a polynomial dimension regime. -/
noncomputable section
namespace H6.Bounds
open Pulse Mirror

variable {b k K : ℕ}


def regBudget (K b : ℕ) := 33554432 * cost K b
def repBudget (K b : ℕ) := 68719476736 * cost K b
def qval (b : ℕ) := 1000 * delay b * b

theorem eps_bounds {ε : ℝ} (hp : Accuracy K ε) : 0 < ε ∧ ε ≤ 1 := by
  refine ⟨lt_of_lt_of_le (by positivity) hp.1, hp.2.le.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) K]

theorem power_width {n : ℕ} (range : Range b K) (le : n ≤ (K+1)^50) :
    (n:ℝ) ≤ 2^(500*width b) := by
  have up := le.trans (Nat.pow_le_pow_left range.2 50)
  rw [← pow_mul,show 10*width b*50 = 500*width b by omega] at up
  exact_mod_cast up

theorem dyad_eq (k : ℕ) : ((2:ℝ)^k)^2 = delay (2*k) := by
  unfold delay
  rw [← pow_mul, mul_comm k 2]
  push_cast
  rfl

set_option maxHeartbeats 650000 in
theorem heights {m n : ℕ} (large : 2 ≤ k) (range : Range (2*k) K)
    (hm : m ≤ (K+1)^50) (hn : n ≤ (K+1)^50) :
    (m:ℝ)*n*((2:ℝ)^k)^2 ≤ 2^(1001*width (2*k)) := by
  have l := width_lo (b:=2*k) (by omega)
  have dp : (delay (2*k):ℝ) ≤ 2^width (2*k) := by
    unfold delay
    push_cast
    exact pow_le_pow_right₀ (by norm_num) l
  rw [dyad_eq,show 1001*width (2*k) =
      (500*width (2*k) + 500*width (2*k)) + width (2*k) by omega,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul (power_width range hm) (power_width range hn)
    (Nat.cast_nonneg _) (by positivity)) dp (Nat.cast_nonneg _) (by positivity)

theorem htime (K k : ℕ) :
    (regBudget K (2*k):ℝ) * (1 / (32*((2:ℝ)^k)^2)) =
      1048576*((K:ℝ)+1)*width (2*k) := by
  rw [dyad_eq,regBudget,cost,width_expr]
  have hp := delay_pos (2*k)
  push_cast
  field_simp
  ring

theorem lowerT (large : 2 ≤ k) {ε : ℝ} (hp : Accuracy K ε) :
    2 * ((↑(1001 * width (2*k)):ℝ) + (2*↑(500*width (2*k))+4)) ≤
      ε * ((regBudget K (2*k):ℝ) * (1 / (32*((2:ℝ)^k)^2))) := by
  have h := (div_le_iff₀ (by positivity : 0 < 144*((K:ℝ)+1))).mp hp.1
  have hw : (1:ℝ) ≤ width (2*k) := by exact_mod_cast width_pos (b:=2*k) (by omega)
  rw [htime]
  push_cast
  linarith only [hw,mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ width (2*k) by positivity)]

theorem higherU (K : ℕ) (large : 2 ≤ k) :
    10*((↑(500*width (2*k)):ℝ) + 2*((qval (2*k):ℝ)+1)*
      ((regBudget K (2*k):ℝ) * (1 / (32*((2:ℝ)^k)^2)))) ≤ (repBudget K (2*k):ℝ)*k := by
  have a := delay_pos (2*k)
  have ad : (1:ℝ) ≤ delay (2*k) := by linarith [delay_ge (b:=2*k) (by omega)]
  have h : (1:ℝ) ≤ ((K:ℝ)+1)*(delay (2*k):ℝ)*k :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) K]) ad)
      (by exact_mod_cast (show 1 ≤ k by omega))
  have b : (1:ℝ) ≤ (delay (2*k):ℝ)*k :=
    one_le_mul_of_one_le_of_one_le ad (by exact_mod_cast (show 1 ≤ k by omega))
  rw [htime,repBudget,cost,width_expr,qval]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ width (2*k) by positivity)
  have h2 := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ ((K:ℝ)+1)*width (2*k) by positivity)
  linarith only [h1,h2,show (0:ℝ) ≤ width (2*k) by positivity]

/-- The upper tree is fixed independently of the matrix and accuracy
within the stated interval. -/
theorem polynomial_upper {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq I]
    (large : 2 ≤ k) (range : Range (2*k) K)
    {ε : ℝ} (hp : Accuracy K ε)
    (m : Fintype.card I ≤ (K+1)^50) (n : Fintype.card J ≤ (K+1)^50) :
    ∃ tree : Plan I J, ∀ A : Game I J, Data A →
      Solves A ε (play A tree).1 ∧ (play A tree).2 ≤ 4294967296*64*cost K (2*k) := by
  have qb : 500*width (2*k) ≤ k * qval (2*k) := by
    unfold width qval
    exact le_of_eq (by ring)
  have cp : 1 ≤ cost K (2*k) := by
    rw [cost,width_expr]
    have := width_pos (b:=2*k) (by omega)
    have := delay_two (b:=2*k) (by omega)
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  refine ⟨solve (dyadic k (qval (2*k)) large) (regBudget K (2*k)) (repBudget K (2*k)),?_⟩
  intro A data
  obtain ⟨ep,em⟩ := eps_bounds hp
  have res := integer_upper large (power_width range n) qb (heights large range m n)
    ep em (lowerT large hp) (higherU K large) A data
  refine ⟨res.1,res.2.trans ?_⟩
  unfold regBudget repBudget
  omega

/-- Matching finite bounds, with the same K and epsilon on both sides.
The lower bound even allows two simultaneous vector products per slot. -/
theorem matching (large : 2 ≤ k) (range : Range (2*k) K)
    {ε : ℝ} (hp : Accuracy K ε) :
    let b := 2*k
    Fintype.card (Site K b) ≤ (K+1)^50 ∧
    cost K b ≤ finalSlot K (Pulse.length b) + 1 ∧
    (∀ alg : Protocol (Site K b) (Site K b) (finalSlot K (Pulse.length b)),
      ∃ A, Positive A ∧ ∃ i j,
        (1+ε)*right A (alg.ask A (finalSlot K (Pulse.length b))).2 i <
          left A (alg.ask A (finalSlot K (Pulse.length b))).1 j) ∧
    (∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [DecidableEq I],
      Fintype.card I ≤ (K+1)^50 → Fintype.card J ≤ (K+1)^50 →
      ∃ tree : Plan I J, ∀ A : Game I J, Data A →
        Solves A ε (play A tree).1 ∧ (play A tree).2 ≤ 4294967296*64*cost K b) := by
  have hb : 1 ≤ 2*k := by omega
  refine ⟨polynomial_size hb range,?_,fun alg => finite_lower K _ hb alg hp.2,?_⟩
  · rw [count_slots]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · intro I J _ _ _ _ _ m n
    exact polynomial_upper large range hp m n

#print axioms eps_bounds
#print axioms power_width
#print axioms dyad_eq
#print axioms heights
#print axioms htime
#print axioms lowerT
#print axioms higherU
#print axioms polynomial_upper
#print axioms matching
end H6.Bounds
