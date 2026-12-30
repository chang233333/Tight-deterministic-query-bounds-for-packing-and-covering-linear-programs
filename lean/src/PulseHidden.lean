import PulseLocal
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace H6.Pulse
open Finset
variable {K : ℕ} {I J L : Type}

def cell (a : Block K) (u : I → ℝ) (i : Block K × I) : ℝ :=
  if i.1=a then u i.2 else 0

theorem dot_cell [Fintype I] (x : Block K × I → ℝ) (a : Block K) (u : I → ℝ) :
    dot x (cell a u) = ∑ i, u i * x (a,i) := by
  rw [dot, Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · simp [cell,mul_comm]
  · intro c _ hc; simp [cell,hc]
  · simp


def past {Z : Type} (l : ℕ) (X : ℕ → Z) (a : Block K) (f : Z → I → ℝ)
    (t : ℕ) (r : Fin (finalSlot K l + 1)) : I → ℝ :=
  if r.val ≤ slot l a t then f (X r.val) else 0

theorem past_eq {Z : Type} {X Y : ℕ → Z} {l t q : ℕ} (a : Block K)
    (f : Z → I → ℝ) (he : ∀ r ≤ q, X r = Y r)
    (ht : slot l a t ≤ q) : ∀ u ≤ t, past l X a f u = past l Y a f u := by
  intro u hu
  funext r
  unfold past
  by_cases hr : r.val ≤ slot l a u
  · rw [he _ (by unfold slot at *; omega)]
  · rw [if_neg hr,if_neg hr]

namespace Params
variable (P : Params)

abbrev Play (K : ℕ) (I J : Type) :=
  Script (Block K × I) (Block K × (Fin (P.l+1) × J))

def rowHistory (X : P.Play K I J) (a : Block K) :=
  past P.l X a (fun z i => z.1 (a,i))

def colHistory (X : P.Play K I J) (a : Block K) (k : Fin (P.l+1)) :=
  past P.l X a (fun z j => z.2 (a,k,j))

variable [Fintype I] [Fintype J]

def V (X : P.Play K I J) : Dir K I :=
  fun a t => cell a (move P.rows (P.rowHistory X a) t)

def H (X : P.Play K I J) : Dir K (Fin (P.l+1) × J) :=
  fun a t => cell a (fun j => P.signal j.1.val (P.colHistory X a j.1) t j.2)

def make (X : P.Play K I J) := chain P.l (P.V X) (P.H X)

omit [Fintype J] in
theorem V_orth (X : P.Play K I J) (a : Block K) (t q : ℕ)
    (hq : q ≤ finalSlot K P.l) (ht : q ≤ slot P.l a t) :
    dot (X q).1 (P.V X a t) = 0 := by
  rw [V,dot_cell]
  let r : Fin (finalSlot K P.l+1) := ⟨q,by omega⟩
  have he : P.rowHistory X a t r = fun i => (X q).1 (a,i) := by
    unfold rowHistory past
    exact if_pos ht
  have ho := move_orth P.rows (P.rowHistory X a) t r
  rw [he] at ho
  exact ho

omit [Fintype I] in
theorem H_orth (X : P.Play K I J) (a : Block K) (t q : ℕ)
    (hq : q ≤ finalSlot K P.l) (ht : q ≤ slot P.l a t) :
    dot (X q).2 (P.H X a t) = 0 := by
  rw [H,dot_cell,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro k _
  let r : Fin (finalSlot K P.l+1) := ⟨q,by omega⟩
  have he : P.colHistory X a k t r = fun j => (X q).2 (a,k,j) := by
    unfold colHistory past
    exact if_pos ht
  have ho := P.signal_orth k.val (P.colHistory X a k) t r
  rw [he] at ho
  exact ho

theorem actual_answers :
    LocalAnswers (P.make (K := K) (I := I) (J := J)) (finalSlot K P.l) := by
  intro X Y q hq he
  apply sameResponse (q := q)
  · constructor
    · intro a t _ ht
      exact congrArg (cell a) (move_past P.rows (P.rowHistory X a) (P.rowHistory Y a)
        (past_eq (X := X) (Y := Y) (I := I) a (fun z i => z.1 (a,i)) he ht))
    · intro a t _ ht
      exact ⟨P.V_orth X a t q hq.le ht,by rw [he q le_rfl]; exact P.V_orth Y a t q hq.le ht⟩
  · constructor
    · intro a t _ ht
      unfold H
      apply congrArg (cell a)
      funext j
      unfold signal
      rw [move_past (P.cols j.1.val) (P.colHistory X a j.1) (P.colHistory Y a j.1)
        (past_eq (X := X) (Y := Y) (I := J) a (fun z i => z.2 (a,j.1,i)) he ht)]
    · intro a t _ ht
      exact ⟨P.H_orth X a t q hq.le ht,by rw [he q le_rfl]; exact P.H_orth Y a t q hq.le ht⟩

theorem actual_pay (X : P.Play K I J) (a : Block K)
    (x : Block K × I) (y : Block K × Fin (P.l+1) × J) :
    0 ≤ pay P.l (P.V X) (P.H X) a x y := by
  obtain ⟨b,i⟩ := x
  obtain ⟨c,k,j⟩ := y
  by_cases hb : b=a
  · subst b
    let h := fun t => P.signal k.val (P.colHistory X c k) t j
    let v := fun t => move P.rows (P.rowHistory X a) t i
    let z := P.linkVal (P.rowHistory X a) i (a ≠ Fin.last K)
    have hz : v P.l * out a = z := by
      by_cases ha : a = Fin.last K <;> simp [z,v,linkVal,out,ha]
    have hmain : -3 ≤ rowVal v h P.l - z * h P.l :=
      P.self_pay k.val (by omega) (P.rowHistory X a) (P.colHistory X c k) i j _
    have hcross : -1 ≤ z * h 0 :=
      P.bridge_pay k.val (by omega) (P.rowHistory X a) (P.colHistory X c k) i j _
    have hs : (∑ t ∈ range P.l, P.V X a t (a,i) * (P.H X a (t+1) (c,k,j) -
        P.H X a t (c,k,j))) = if c=a then rowVal v h P.l else 0 := by
      by_cases he : c=a
      · subst c; simp [V,H,cell,rowVal,v,h]
      · simp [V,H,cell,he]
    rw [pay,hs,← mul_assoc (P.V X a P.l (a,i))]
    have hv : P.V X a P.l (a,i) = v P.l := by simp [V,cell,v]
    rw [hv,hz]
    have he (b : Block K) (t : ℕ) :
        P.H X b t (c,k,j) = if c=b then h t else 0 := by
      by_cases hcb : c=b
      · subst b; simp [H,h,cell]
      · simp [H,cell,hcb]
    rw [he,he]
    simp only [flag, if_true]
    split_ifs <;> linarith
  · simp [pay,flag,V,cell,hb]

theorem actual_pos (X : P.Play K I J) : Positive (P.make X) := by
  apply chain_pos _ (P.actual_pay X)
  rintro ⟨a,k,j⟩
  by_cases h : a=0
  · subst a
    have hh := (P.signal_bounds k.val (P.colHistory X 0 k) 0 j).1
    have hs : 1/P.d < 1 := by rw [div_lt_iff₀ P.dpos]; linarith [P.hd]
    simp only [H,cell,if_true]
    linarith
  · simp [H,cell,h]

#print axioms V_orth
#print axioms H_orth
#print axioms actual_answers
#print axioms actual_pay
#print axioms actual_pos
end Params
end H6.Pulse
