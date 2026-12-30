import PulseGame
import Mathlib.Algebra.Group.Fin.Basic

/-! A chain of cyclically coupled blocks. The last block is not joined
back to the first by a signal edge. Its baseline is still cyclic. -/
noncomputable section
namespace H6.Pulse
open Finset

abbrev Block (K : ℕ) := Fin (K+1)
def share (K : ℕ) : ℝ := 1 / ((K:ℝ)+1)
theorem share_pos (K : ℕ) : 0 < share K := by unfold share; positivity

variable {K : ℕ} {I J : Type}

def rot (K : ℕ) : Block K ≃ Block K := Equiv.addRight 1

theorem rot_last (K : ℕ) : rot K (Fin.last K) = 0 := by
  change Fin.last K + 1 = 0
  simp

theorem rot_step {a : Block K} (h : a ≠ Fin.last K) : (rot K a).val = a.val+1 := by
  have hn : a.val < K := by
    have he : a.val ≠ K := fun he => h (Fin.ext he)
    omega
  change (a+1).val = _
  rw [Fin.val_add]
  change (a.val + 1 % (K+1)) % (K+1) = _
  rw [Nat.mod_eq_of_lt (by omega : 1 < K+1), Nat.mod_eq_of_lt (by omega)]

def flag (a : Block K) (x : Block K × I) : ℝ := if x.1=a then 1 else 0

theorem flags (x : Block K × I) : ∑ a, flag a x = 1 := by simp [flag]

def out (a : Block K) : ℝ := if a = Fin.last K then 0 else 1

abbrev Dir (K : ℕ) (I : Type) := Block K → ℕ → (Block K × I) → ℝ

def pay (l : ℕ) (V : Dir K I) (H : Dir K J)
    (a : Block K) (x : Block K × I) (y : Block K × J) :=
  flag a x * (4*(flag a y + flag (rot K a) y)) +
    (∑ t ∈ range l, V a t x * (H a (t+1) y - H a t y)) +
    V a l x * (out a * (H (rot K a) 0 y - H a l y))

def chain (l : ℕ) (V : Dir K I) (H : Dir K J) : Game (Block K × I) (Block K × J) :=
  fun x y => share K * (1 + H 0 0 y) + ∑ a, pay l V H a x y

theorem chain_pos {l : ℕ} {V : Dir K I} {H : Dir K J}
    (hs : ∀ y, -1 < H 0 0 y) (hp : ∀ a x y, 0 ≤ pay l V H a x y) :
    Positive (chain l V H) := by
  intro x y
  unfold chain
  exact add_pos_of_pos_of_nonneg (mul_pos (share_pos _) (by linarith [hs y]))
    (sum_nonneg (fun a _ => hp a x y))

theorem pay_left [Fintype I] (l : ℕ) (V : Dir K I) (H : Dir K J)
    (x : Block K × I → ℝ) (a : Block K) (y : Block K × J) :
    dot x (fun i => pay l V H a i y) =
    dot x (flag a) * (4*(flag a y + flag (rot K a) y)) +
    (∑ t ∈ range l, dot x (V a t) * (H a (t+1) y - H a t y)) +
    dot x (V a l) * (out a * (H (rot K a) 0 y - H a l y)) := by
  simp only [pay, dot_add, dot_mul, dot_sum]

theorem pay_right [Fintype J] (l : ℕ) (V : Dir K I) (H : Dir K J)
    (y : Block K × J → ℝ) (a : Block K) (x : Block K × I) :
    dot y (pay l V H a x) =
    flag a x * (4*(dot y (flag a) + dot y (flag (rot K a)))) +
    (∑ t ∈ range l, V a t x * (dot y (H a (t+1)) - dot y (H a t))) +
    V a l x * (out a * (dot y (H (rot K a) 0) - dot y (H a l))) := by
  unfold pay
  simp only [dot_add, dot_scale, dot_sub, dot_sum]

theorem chain_left [Fintype I] (l : ℕ) (V : Dir K I) (H : Dir K J) (x : Block K × I → ℝ)
    (hx : Pr x) (hf : ∀ a, dot x (flag a) = share K)
    (hv : ∀ a t, t ≤ l → dot x (V a t) = share K) (y : Block K × J) :
    left (chain l V H) x y = 9 * share K + share K * H (Fin.last K) l y := by
  have hp : ∀ a, dot x (fun i => pay l V H a i y) =
      share K * (4*(flag a y + flag (rot K a) y) +
        (H (rot K a) 0 y - H a 0 y) +
        if a = Fin.last K then H (Fin.last K) l y - H 0 0 y else 0) := by
    intro a
    rw [pay_left, hf, hv a l le_rfl]
    have hh : (∑ t ∈ range l, dot x (V a t) * (H a (t+1) y - H a t y)) =
        share K * (H a l y - H a 0 y) := by
      rw [← sum_range_sub (fun t => H a t y) l, mul_sum]
      exact sum_congr rfl fun t ht => by rw [hv a t (mem_range.mp ht).le]
    rw [hh]
    by_cases h : a = Fin.last K
    · subst a; rw [if_pos rfl,rot_last, out, if_pos rfl]; ring
    · rw [if_neg h, out, if_neg h]; ring
  have h1 : ∑ a, flag (rot K a) y = 1 :=
    ((rot K).sum_comp (fun u => flag u y)).trans (flags y)
  have h2 : ∑ a, H (rot K a) 0 y = ∑ a, H a 0 y :=
    (rot K).sum_comp (fun u => H u 0 y)
  unfold left chain
  rw [dot_add, dot_const _ hx, dot_sum]
  simp_rw [hp]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, h1,
      flags, sum_sub_distrib,h2, sum_ite_eq', if_pos (mem_univ _)]
  ring

theorem chain_right [Fintype J] (l : ℕ) (V : Dir K I) (H : Dir K J) (y : Block K × J → ℝ)
    {s : ℝ} (hy : Pr y) (hf : ∀ a, dot y (flag a) = share K)
    (hh : ∀ a t, t ≤ l → dot y (H a t) = share K * s) (x : Block K × I) :
    right (chain l V H) y x = share K * (9 + share K * s) := by
  have hp : ∀ a, dot y (pay l V H a x) = flag a x * (8*share K) := by
    intro a
    rw [pay_right,hf,hf,hh a l le_rfl,hh _ 0 (Nat.zero_le _),sub_self]
    have hz : (∑ t ∈ range l, V a t x * (dot y (H a (t+1)) - dot y (H a t))) = 0 := by
      apply sum_eq_zero
      intro t ht
      rw [hh a (t+1) (mem_range.mp ht),hh a t (mem_range.mp ht).le,sub_self,mul_zero]
    rw [hz]
    ring
  unfold right chain
  rw [dot_add,dot_scale,dot_add,dot_const _ hy,hh _ 0 (Nat.zero_le l),dot_sum]
  simp_rw [hp]
  rw [← sum_mul, flags]
  ring

#print axioms share_pos
#print axioms rot_last
#print axioms rot_step
#print axioms flags
#print axioms chain_pos
#print axioms pay_left
#print axioms pay_right
#print axioms chain_left
#print axioms chain_right
end H6.Pulse
