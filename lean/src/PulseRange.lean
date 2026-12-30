import PulseLower
import MirrorParams

/-! Polynomial dimensions and the accuracy range on one dyadic scale.
K+1 denotes the number of blocks, and the peak spacing is d = 2^b. -/
noncomputable section
namespace H6.Bounds
open Pulse Mirror

variable {b k K : ℕ}


def width (b : ℕ) := delay b * b^2
def cost (K b : ℕ) := (K+1) * Pulse.length b
def Range (b K : ℕ) := 2^width b ≤ K+1 ∧ K+1 ≤ 2^(10*width b)
def Accuracy (K : ℕ) (ε : ℝ) :=
  1/(144*((K:ℝ)+1)) ≤ ε ∧ ε < 1/(36*((K:ℝ)+1))

theorem width_pos (hb : 1 ≤ b) : 1 ≤ width b :=
  Nat.mul_pos (by have := delay_two hb; omega) (by positivity)

theorem width_expr (b : ℕ) : Pulse.length b = delay b * width b := by
  unfold Pulse.length width
  ring

theorem width_square (b : ℕ) : width b ^ 2 = Pulse.length b * b^2 := by
  unfold Pulse.length width
  ring

theorem width_step (hb : 4 ≤ b) : width (b+2) ≤ 10*width b := by
  have eq : width (b+2) = delay b * (4*(b+2)^2) := by
    unfold width delay
    rw [pow_add]
    ring
  rw [eq,width,mul_left_comm 10]
  apply Nat.mul_le_mul_left
  nlinarith

theorem width_lo (hb : 1 ≤ b) : b ≤ width b := by
  have h : 1 ≤ delay b := by have := delay_two hb; omega
  unfold width
  exact (show b ≤ b^2 by nlinarith).trans (Nat.le_mul_of_pos_left _ h)

theorem every_scale (K : ℕ) (big : 2^width 4 ≤ K+1) :
    ∃ k, 2 ≤ k ∧ Range (2*k) K := by
  let S := (Finset.range (K+3)).filter (fun z => 2^width (2*z) ≤ K+1)
  have any : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),big⟩
  let k := S.max' ⟨_,any⟩
  have max2 : 2 ≤ k := Finset.le_max' _ _ any
  have left := (Finset.mem_filter.mp (show k ∈ S from S.max'_mem _)).2
  have right : K+1 < 2^width (2*(k+1)) := by
    by_contra h
    have lo := width_lo (b:=2*(k+1)) (by omega)
    have lb := Nat.lt_two_pow_self (n:=width (2*(k+1)))
    have member : k+1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_of_not_gt h⟩
    have contradict : k+1 ≤ k := Finset.le_max' _ _ member
    omega
  rw [show 2*(k+1) = 2*k+2 by omega] at right
  exact ⟨k,max2,left,right.le.trans (Nat.pow_le_pow_right (by decide) (width_step (by omega)))⟩

theorem scale_accuracy (K : ℕ) (ε : ℝ) (hpos : 0 < ε)
    (lo : 72 * ((K:ℝ)+1) * ε ≤ 1) (hi : 1 < 72 * ((K:ℝ)+2) * ε) :
    Accuracy K ε := by
  have pk : 0 < (K:ℝ)+1 := by positivity
  rw [Accuracy,div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem easy_size (hb : 1 ≤ b) :
    Pulse.length b + 2 ≤ 2^(6*width b) := by
  have D := Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) (width_lo hb)
  have W : width b ≤ 2^width b := (Nat.lt_two_pow_self).le
  have up : Pulse.length b ≤ 2^(2*width b) := by
    rw [width_expr,two_mul,pow_add]
    exact Nat.mul_le_mul D W
  have lo : 2 ≤ 2^(4*width b) :=
    Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) (show 1 ≤ 4*width b by have := width_pos hb; omega)
  have lo' : 2 ≤ 2^(2*width b) :=
    Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) (show 1 ≤ 2*width b by have := width_pos hb; omega)
  rw [show 6*width b = 2*width b + 4*width b by omega,pow_add]
  nlinarith

theorem site_size (K : ℕ) (hb : 1 ≤ b) :
    Fintype.card (Site K b) ≤ (K+1)^2 * 2^(48*width b) := by
  let h := 2^(6*width b)
  let w := 2^(10*width b)
  have e : Pulse.length b + 2 ≤ h := easy_size hb
  have a : nodes K b ≤ (K+1)*h := Nat.mul_le_mul_left _ (by omega)
  have n : nodes K b + 2 ≤ (K+1)*(2*h) := by
    have hp : 2 ≤ (K+1)*h := by nlinarith
    nlinarith
  have m : 2 ≤ w := Nat.pow_le_pow_right (by decide : (2:ℕ) > 0)
    (show 1 ≤ 10*width b by have := width_pos hb; omega)
  have ce : cap b = 2^(20*width b) := by unfold cap width; rw [mul_assoc]
  rw [site_card,perGroup,ce]
  calc
    _ ≤ ((K+1)*h)*(((K+1)*(2*h))*h*2^(20*width b)) :=
      Nat.mul_le_mul a (Nat.mul_le_mul_right _ (Nat.mul_le_mul n e))
    _ ≤ ((K+1)*h)*(((K+1)*(w*h))*h*2^(20*width b)) := by gcongr
    _ = (K+1)^2*2^(48*width b) := by
      have eq : 48*width b = 6*width b + (10*width b + 6*width b) +
          6*width b + 20*width b := by omega
      rw [eq,pow_add,pow_add,pow_add,pow_add (2:ℕ) (10*width b)]
      unfold w h
      ring

theorem polynomial_size (hb : 1 ≤ b) (range : Range b K) :
    Fintype.card (Site K b) ≤ (K+1)^50 := by
  refine (site_size K hb).trans ?_
  rw [mul_comm 48,pow_mul,show (K+1)^50 = (K+1)^2 * (K+1)^48 by rw [← pow_add]]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left range.1 _)

#print axioms width_pos
#print axioms width_expr
#print axioms width_square
#print axioms width_step
#print axioms width_lo
#print axioms every_scale
#print axioms scale_accuracy
#print axioms easy_size
#print axioms site_size
#print axioms polynomial_size
end H6.Bounds
