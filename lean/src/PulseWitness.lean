import PulseHidden
import Mathlib.Algebra.BigOperators.Fin

/-! Counterstrategies supported on the actual surviving coordinates. -/
noncomputable section
namespace H6.Pulse
open Finset

variable {K : ℕ} {I J : Type} [Fintype I] [Fintype J]

def pool (f : Block K → I → ℝ) (i : Block K × I) := share K * f i.1 i.2

omit [Fintype J] in
theorem pool_pr (f : Block K → I → ℝ) (hf : ∀ a, Pr (f a)) :
    Pr (pool f) := by
  refine ⟨fun i => mul_nonneg (share_pos K).le ((hf i.1).1 i.2),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [pool,← mul_sum,(fun a => (hf a).2),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold share
  field_simp

theorem pool_cell (f : Block K → I → ℝ) (a : Block K) (u : I → ℝ) :
    dot (pool f) (cell a u) = share K * dot (f a) u := by
  rw [dot_cell,dot,mul_sum]
  exact sum_congr rfl fun i _ => by unfold pool; ring

theorem pool_flag (f : Block K → I → ℝ) (hf : ∀ a, Pr (f a)) (a : Block K) :
    dot (pool f) (flag a) = share K := by
  change dot (pool f) (cell a (fun _ => 1)) = _
  rw [pool_cell,dot_const _ (hf a),mul_one]

def point [DecidableEq I] (i : I) (j : I) : ℝ := if i=j then 1 else 0
theorem point_pr [DecidableEq I] (i : I) : Pr (point i) := by
  constructor
  · intro j; unfold point; split <;> norm_num
  · simp [point]

theorem point_dot [DecidableEq I] (i : I) (v : I → ℝ) : dot (point i) v = v i := by
  simp [dot,point]

namespace Params
variable (P : Params)

def weight (k : Fin (P.l+1)) : ℝ := wt P.p P.σ P.l k.val / mass P.p P.σ P.l

theorem weight_pr : Pr P.weight := by
  have hm : 1 ≤ mass P.p P.σ P.l := (mass_between P.hp P.hp' P.hs P.budget).1
  have hw : 0 < mass P.p P.σ P.l := lt_of_lt_of_le one_pos hm
  constructor
  · exact fun i => (div_pos (wt_pos P.hp P.hp' _ _ _) hw).le
  · unfold weight
    rw [Fin.sum_univ_eq_sum_range (fun k => wt P.p P.σ P.l k / mass P.p P.σ P.l)]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hw.ne'

def scale := 1 / mass P.p P.σ P.l

theorem scale_lb : 1/4 ≤ P.scale := by
  have hm := mass_between P.hp P.hp' P.hs P.budget
  exact one_div_le_one_div_of_le (by linarith : 0 < mass P.p P.σ P.l) hm.2

def rowRoom (K : ℕ) (I : Type) [Fintype I] :=
    ((P.l+1 : ℕ) * (Fintype.card (Fin (finalSlot K P.l+1)) + 1 : ℝ)) *
       cost P.rows (P.l+1) < (Fintype.card I : ℝ)

def colRoom (K : ℕ) (J : Type) [Fintype J] :=
    ∀ k : Fin (P.l+1), ((k.val+1 : ℕ) * (Fintype.card (Fin (finalSlot K P.l+1)) + 1 : ℝ)) *
       cost (P.cols k.val) (k.val+1) < (Fintype.card J : ℝ)

theorem row_witness (X : P.Play K I J) (hi : P.rowRoom K I) :
    ∃ x, Pr x ∧ ∀ j, left (P.make X) x j =
      9 * share K + share K * P.H X (Fin.last K) P.l j := by
  classical
  choose m hm using fun a => P.row_survivor (P.rowHistory X a) hi
  let f := fun a => point (m a)
  have hf : ∀ a, Pr (f a) := fun a => point_pr (m a)
  refine ⟨pool f,pool_pr f hf,chain_left _ _ _ _ (pool_pr f hf) (pool_flag f hf) ?_⟩
  intro a t ht
  unfold V
  rw [pool_cell]
  unfold f
  rw [point_dot,hm a t ht,mul_one]

theorem col_witness (X : P.Play K I J) (hj : P.colRoom K J) :
    ∃ y, Pr y ∧ ∀ i, right (P.make X) y i = share K * (9 + share K * P.scale) := by
  classical
  choose m hm using fun a k => P.signal_survivor k.val (P.colHistory X a k) (hj k)
  let f : Block K → (Fin (P.l+1) × J) → ℝ :=
    fun a j => P.weight j.1 * point (m a j.1) j.2
  have hf : ∀ a, Pr (f a) := by
    intro a
    constructor
    · exact fun j => mul_nonneg (P.weight_pr.1 j.1) ((point_pr _).1 _)
    · rw [Fintype.sum_prod_type]
      simp only [f, ← mul_sum, fun i => (point_pr i).2, mul_one]
      exact P.weight_pr.2
  refine ⟨pool f,pool_pr f hf,chain_right _ _ _ _ (pool_pr f hf) (pool_flag f hf) ?_⟩
  intro a t ht
  unfold H
  rw [pool_cell]
  congr 1
  rw [dot,Fintype.sum_prod_type]
  calc
    _ = ∑ k : Fin (P.l+1), P.weight k * amp P.p P.σ P.l t k := by
      refine sum_congr rfl fun k _ => ?_
      simp only [f, mul_assoc, ← mul_sum]
      rw [← hm a k t]
      congr 1
      exact point_dot (m a k) (P.signal k.val (P.colHistory X a k) t)
    _ = _ := by
      unfold weight scale
      rw [Fin.sum_univ_eq_sum_range (fun k => wt P.p P.σ P.l k /
               mass P.p P.σ P.l * amp P.p P.σ P.l t k)]
      exact mixture P.hp P.σ ht

theorem strict_gap {ε : ℝ} (hε : ε < share K / 36) :
    (1+ε) * (9*share K) < share K * (9 + share K * P.scale) := by
  have h : 9 * ε < share K * P.scale := by
    linarith [mul_le_mul_of_nonneg_left P.scale_lb (share_pos K).le]
  nlinarith [mul_lt_mul_of_pos_left h (share_pos K)]

/-- The worst-case lower bound for every deterministic two-sided protocol.
There are finalSlot K l pairs of oracle products before the output. -/
theorem lower (hi : P.rowRoom K I) (hj : P.colRoom K J)
    (alg : Protocol (Block K × I) (Block K × (Fin (P.l+1) × J)) (finalSlot K P.l))
    {ε : ℝ} (hε : ε < share K / 36) :
    ∃ A, Positive A ∧ ∃ i j, (1+ε)*right A (alg.ask A (finalSlot K P.l)).2 i <
                                 left A (alg.ask A (finalSlot K P.l)).1 j := by
  obtain ⟨X,hX⟩ := fixedRun alg P.make P.actual_pos P.actual_answers
  have hA := P.actual_pos X
  obtain ⟨x,hx,hl⟩ := P.row_witness X hi
  obtain ⟨y,hy,hr⟩ := P.col_witness X hj
  obtain ⟨hu,hv⟩ := alg.valid _ hA
  have hh := P.H_orth X (Fin.last K) P.l (finalSlot K P.l) le_rfl le_rfl
  rw [hX _ le_rfl] at hh
  exact ⟨P.make X,hA,gap _ hx hu hy hv hl hr hh (P.strict_gap hε)⟩

#print axioms pool_pr
#print axioms pool_cell
#print axioms pool_flag
#print axioms point_pr
#print axioms point_dot
#print axioms weight_pr
#print axioms scale_lb
#print axioms row_witness
#print axioms col_witness
#print axioms strict_gap
#print axioms lower
end Params
end H6.Pulse
