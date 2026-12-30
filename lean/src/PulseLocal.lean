import PulseChain

/-! Both queried products depend only on directions revealed so far. -/
noncomputable section
namespace H6.Pulse
open Finset

variable {K : ℕ} {I J : Type}
def slot (l : ℕ) (a : Block K) (t : ℕ) := a.val*(l+1)+t
def finalSlot (K l : ℕ) := K*(l+1)+l
theorem nextSlot {l : ℕ} {a : Block K} (ha : a ≠ Fin.last K) :
    slot l (rot K a) 0 = slot l a l + 1 := by
  rw [slot,rot_step ha,slot]
  ring
theorem lastSlot (K l : ℕ) : slot l (Fin.last K) l = finalSlot K l := rfl

variable [Fintype I] [Fintype J]

structure Revealed (l q : ℕ) (x : Block K × I → ℝ) (V W : Dir K I) : Prop where
  known : ∀ a t, t ≤ l → slot l a t ≤ q → V a t = W a t
  hidden : ∀ a t, t ≤ l → q ≤ slot l a t → dot x (V a t) = 0 ∧ dot x (W a t) = 0

variable {l q : ℕ} {x : Block K × I → ℝ} {y : Block K × J → ℝ}
    {V W : Dir K I} {H G : Dir K J}

theorem sameLeft (r : Revealed l q x V W) (c : Revealed l q y H G) (a : Block K)
    (j : Block K × J) :
    dot x (fun i => pay l V H a i j) = dot x (fun i => pay l W G a i j) := by
  rw [pay_left,pay_left]
  refine congrArg₂ (· + ·) (congrArg (_ + ·) (sum_congr rfl ?_)) ?_
  · intro t ht
    have ht' : t+1 ≤ l := mem_range.mp ht
    rcases lt_or_ge (slot l a t) q with h|h
    · have hs : slot l a (t+1) ≤ q := by unfold slot at *; omega
      rw [r.known a t (by omega) h.le, c.known a t (by omega) h.le, c.known a (t+1) ht' hs]
    · obtain ⟨hv,hw⟩ := r.hidden a t (by omega) h
      rw [hv,hw,zero_mul,zero_mul]
  · by_cases ha : a = Fin.last K
    · simp [out,ha]
    rcases lt_or_ge (slot l a l) q with h|h
    · have hs : slot l (rot K a) 0 ≤ q := by rw [nextSlot ha]; omega
      rw [r.known a l le_rfl h.le, c.known a l le_rfl h.le, c.known _ 0 (Nat.zero_le _) hs]
    · obtain ⟨hv,hw⟩ := r.hidden a l le_rfl h
      rw [hv,hw,zero_mul,zero_mul]

theorem sameRight (r : Revealed l q x V W) (c : Revealed l q y H G) (a : Block K)
    (i : Block K × I) :
    dot y (pay l V H a i) = dot y (pay l W G a i) := by
  rw [pay_right,pay_right]
  refine congrArg₂ (· + ·) (congrArg (_ + ·) (sum_congr rfl ?_)) ?_
  · intro t ht
    have ht' : t+1 ≤ l := mem_range.mp ht
    rcases lt_or_ge (slot l a t) q with h|h
    · have hs : slot l a (t+1) ≤ q := by unfold slot at *; omega
      rw [r.known a t (by omega) h.le,c.known a t (by omega) h.le,c.known a (t+1) ht' hs]
    · have hs : q ≤ slot l a (t+1) := by unfold slot at *; omega
      obtain ⟨hv,hw⟩ := c.hidden a t (by omega) h
      obtain ⟨hv',hw'⟩ := c.hidden a (t+1) ht' hs
      rw [hv,hw,hv',hw',sub_self,mul_zero,mul_zero]
  · by_cases ha : a = Fin.last K
    · simp [out,ha]
    rcases lt_or_ge (slot l a l) q with h|h
    · have hs : slot l (rot K a) 0 ≤ q := by rw [nextSlot ha]; omega
      rw [r.known a l le_rfl h.le,c.known a l le_rfl h.le,c.known _ 0 (Nat.zero_le _) hs]
    · have hs : q ≤ slot l (rot K a) 0 := by rw [nextSlot ha]; omega
      obtain ⟨hv,hw⟩ := c.hidden a l le_rfl h
      obtain ⟨hv',hw'⟩ := c.hidden _ 0 (Nat.zero_le _) hs
      rw [hv,hw,hv',hw',sub_self,mul_zero,mul_zero,mul_zero]

theorem sameResponse (r : Revealed l q x V W) (c : Revealed l q y H G) :
    response (chain l V H) (x,y) = response (chain l W G) (x,y) := by
  have hz : H 0 0 = G 0 0 := c.known 0 0 (Nat.zero_le _) (by simp [slot])
  apply Prod.ext
  · change left (chain l V H) x = left (chain l W G) x
    funext j
    unfold left chain
    rw [dot_add, dot_add, dot_sum, dot_sum, hz]
    exact congrArg (_ + ·) (sum_congr rfl fun a _ => sameLeft r c a j)
  · change right (chain l V H) y = right (chain l W G) y
    funext i
    unfold right chain
    rw [dot_add, dot_add, dot_sum, dot_sum, hz]
    exact congrArg (_ + ·) (sum_congr rfl fun a _ => sameRight r c a i)

#print axioms nextSlot
#print axioms lastSlot
#print axioms sameLeft
#print axioms sameRight
#print axioms sameResponse
end H6.Pulse
