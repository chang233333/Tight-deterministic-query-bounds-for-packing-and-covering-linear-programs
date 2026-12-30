import PulseWitness
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Concrete parameters, including the small growth over long stretches
before a peak. No real logarithm is needed in the finite lower bound. -/
noncomputable section
namespace H6.Pulse
open Finset

theorem sq_two (b : ℕ) : b^2 ≤ 2*2^b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    by_cases h : 3 ≤ b
    · rw [pow_succ (2:ℕ)]
      nlinarith [Nat.mul_le_mul_right (b-1) h, show 0 ≤ (b-1)^2 by omega,
        Nat.mul_le_mul_left b h]
    · have he : b=0 ∨ b=1 ∨ b=2 := by omega
      rcases he with h|h|h <;> subst b <;> norm_num

def delay (b : ℕ) := 2^b
def length (b : ℕ) := delay b ^ 2 * b^2
def cap (b : ℕ) := 2 ^ (20 * delay b * b^2)

theorem delay_two {b : ℕ} (hb : 1 ≤ b) : 2 ≤ delay b := by
  calc
    _ = 2^(1:ℕ) := by rfl
    _ ≤ delay b := Nat.pow_le_pow_right (by decide) hb

theorem delay_ge {b : ℕ} (hb : 1 ≤ b) : (2:ℝ) ≤ delay b := by
  exact_mod_cast delay_two hb

theorem delay_pos (b : ℕ) : (0:ℝ) < delay b := by unfold delay; positivity

theorem two_to_four {D : ℕ} (he : ∃ r, D = r*2) (hd : (0:ℝ) < D) :
    (2:ℝ) ≤ (1+1/(D:ℝ))^D ∧ (1+1/(D:ℝ))^D ≤ 4 := by
  constructor
  · have hh := one_add_mul_le_pow (by have := one_div_pos.mpr hd; linarith :
        (-2:ℝ) ≤ 1/(D:ℝ)) D
    rw [mul_one_div, div_self hd.ne'] at hh
    linarith
  · obtain ⟨r,hr⟩ := he
    have hd' : 0 < (D:ℝ)+1 := by linarith
    have hr' : (D:ℝ) = (r:ℝ)*2 := by exact_mod_cast hr
    have hq : 1/((D:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ hd']; linarith
    have hl := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/((D:ℝ)+1)) by linarith) r
    have hh : (r:ℝ) * (1/((D:ℝ)+1)) ≤ 1/2 := by
      rw [mul_one_div, div_le_iff₀ hd']
      linarith
    have hhalf : 1/2 ≤ (1+ -(1/((D:ℝ)+1)))^r := by linarith
    have hmul : (1+1/(D:ℝ))*(1+ -(1/((D:ℝ)+1))) = 1 := by field_simp
    have hp : (1+1/(D:ℝ))^r ≤ 2 := by
      have ha := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ (1+1/(D:ℝ))^r)
      rw [← mul_pow,hmul,one_pow] at ha
      linarith
    calc
      _ = ((1+1/(D:ℝ))^r)^2 := by rw [← pow_mul,← hr]
      _ ≤ 2^2 := by gcongr
      _ = (4:ℝ) := by norm_num

theorem delay_bound {b : ℕ} (hb : 1 ≤ b) :
    (2:ℝ) ≤ (1+1/(delay b:ℝ))^(delay b) ∧
    (1+1/(delay b:ℝ))^(delay b) ≤ 4 := by
  apply two_to_four _ (delay_pos b)
  exact ⟨2^(b-1),by unfold delay; rw [← pow_succ, Nat.sub_add_cancel hb]⟩

def family (b : ℕ) (hb : 1 ≤ b) : Params where
  l := length b
  d := delay b
  p := (delay b : ℝ) / ((delay b : ℝ)+1)
  σ := 1 / (delay b : ℝ)^2
  hd := delay_ge hb
  hp := by have := delay_pos b; positivity
  hp' := by
    have := delay_pos b
    rw [div_lt_iff₀ (by positivity)]
    linarith
  link := by have := delay_pos b; field_simp
  hs := by positivity
  budget := by
    have := delay_pos b
    have h : (b:ℝ)^2 ≤ 2*(delay b:ℝ) := by exact_mod_cast sq_two b
    unfold length
    push_cast
    change (1 - ↑(delay b) / (↑(delay b) + 1)) * (↑(delay b)^2 * (b:ℝ)^2) *
      (1 / ↑(delay b)^2) ≤ 2
    field_simp
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (delay b:ℝ))]

theorem small_product {b : ℕ} (hb : 1 ≤ b) :
    (1+1/(delay b:ℝ))^(2*length b) ≤ 2^(4*delay b*b^2) := by
  have h : 2 * length b = delay b * (2*delay b*b^2) := by unfold length; ring
  rw [h,pow_mul]
  calc
    _ ≤ (4:ℝ)^(2*delay b*b^2) := by gcongr; exact (delay_bound hb).2
    _ = _ := by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]; congr 1; ring

theorem decay {b u : ℕ} (hb : 1 ≤ b) (hu : 4*delay b*b ≤ u) :
    (delay b:ℝ)^4 * ((family b hb).p)^u ≤ 1 := by
  have hp : (1+1/(delay b:ℝ))*(family b hb).p = 1 := by
    have := delay_pos b
    unfold family
    dsimp
    field_simp
  have h1 : (delay b:ℝ)^4 ≤ (1+1/(delay b:ℝ))^u := by
    have h : 1 ≤ 1 + 1/(delay b : ℝ) := by have := delay_pos b; linarith [one_div_pos.mpr this]
    calc
      _ = (2:ℝ)^(4*b) := by unfold delay; push_cast; rw [← pow_mul,mul_comm b]
      _ ≤ ((1+1/(delay b:ℝ))^(delay b))^(4*b) := by gcongr; exact (delay_bound hb).1
      _ = (1+1/(delay b:ℝ))^(4*delay b*b) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ h hu
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (family b hb).hp.le u)
  rw [← mul_pow,hp,one_pow] at h2
  exact h2

theorem profile_bound {b : ℕ} (hb : 1 ≤ b) (k t : ℕ) (ht : t ≤ k) :
    ((family b hb).cols k t).factor ≤ 1+(delay b:ℝ)^3*(family b hb).p^(k-t) := by
  let P := family b hb
  have hd := delay_pos b
  have hinv : (1:ℝ)/(delay b:ℝ)^2 ≤ invH P.p P.σ P.l k := by
    unfold invH
    split
    · exact le_max_right _ _
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [delay_ge hb]
  have ha : amp P.p P.σ P.l t k ≤ (delay b:ℝ)^2*P.p^(k-t) := by
    rw [amp,if_pos ht]
    calc
      _ ≤ P.p^(k-t)/(1/(delay b:ℝ)^2) :=
        div_le_div_of_nonneg_left (pow_nonneg P.hp.le _) (by positivity) hinv
      _ = _ := by field_simp; ring
  change 1+ (if t ≤ k then amp P.p P.σ P.l t k else 1)/(1/(delay b:ℝ)) ≤ _
  rw [if_pos ht,div_div_eq_mul_div,div_one]
  change 1 + _ ≤ 1 + _*P.p^(k-t)
  nlinarith [mul_le_mul_of_nonneg_right ha hd.le]

theorem large_factor {b : ℕ} (hb : 1 ≤ b) (k t : ℕ) (ht : t ≤ k) :
    ((family b hb).cols k t).factor ≤ (2:ℝ)^(4*b) := by
  have hd := delay_ge hb
  have hh : (2:ℝ)^(4*b) = (delay b:ℝ)^4 := by unfold delay; push_cast; rw [mul_comm,pow_mul]
  rw [hh]
  have h1 := mul_le_mul_of_nonneg_left
     (pow_le_one₀ (family b hb).hp.le (family b hb).hp'.le (n := k-t))
     (by positivity : 0 ≤ (delay b:ℝ)^3)
  have h2 := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (delay b:ℝ)^3)
  have h3 : (1:ℝ) ≤ (delay b:ℝ)^3 := one_le_pow₀ (by linarith)
  nlinarith [profile_bound hb k t ht]

theorem small_factor {b : ℕ} (hb : 1 ≤ b) (k t : ℕ) (ht : t ≤ k)
    (he : 4*delay b*b ≤ k-t) :
    ((family b hb).cols k t).factor ≤ 1+1/(delay b:ℝ) := by
  refine (profile_bound hb k t ht).trans (add_le_add le_rfl ?_)
  rw [le_div_iff₀ (delay_pos b)]
  nlinarith [decay hb he]

theorem capped {a : ℕ → ℝ} (n m : ℕ) {u : ℝ} (hn : n ≤ m) (hu : 1 ≤ u)
    (ha : ∀ i < n, 0 ≤ a i ∧ a i ≤ u) : ∏ i ∈ range n, a i ≤ u^m := by
  have hb := prod_le_prod (s := range n) (f := a) (g := fun _ => u)
    (fun i hi => (ha i (mem_range.mp hi)).1) (fun i hi => (ha i (mem_range.mp hi)).2)
  rw [prod_const,card_range] at hb
  exact hb.trans (pow_le_pow_right₀ hu hn)

theorem col_cost {b k : ℕ} (hb : 1 ≤ b) (hk : k ≤ length b) :
    cost ((family b hb).cols k) (k+1) ≤ (cap b : ℝ) := by
  let F := fun t => ((family b hb).cols k t).factor
  let R := 4*delay b*b
  let m := k+1-R
  have hd := delay_two hb
  have hl : 0 < length b := by unfold length; have : 0 < b := hb; positivity
  have h1 : (∏ t ∈ range m, F t) ≤ 2^(4*delay b*b^2) := by
    refine le_trans ?_ (small_product hb)
    refine capped m (2*length b) (by unfold m; omega)
      (le_add_of_nonneg_right (one_div_pos.mpr (delay_pos b)).le) ?_
    intro t ht
    exact ⟨zero_le_one.trans (Band.factor_ge _), small_factor hb k t (by unfold m at ht; omega)
      (by unfold m R at ht; omega)⟩
  have h2 : (∏ t ∈ range (k+1-m), F (m+t)) ≤ ((2:ℝ)^(4*b))^R := by
    refine capped (k+1-m) R (by unfold m; omega) (one_le_pow₀ (by norm_num)) ?_
    intro t ht
    exact ⟨zero_le_one.trans (Band.factor_ge _), large_factor hb k (m+t) (by omega)⟩
  have hh := mul_le_mul h1 h2 (prod_nonneg fun i _ => zero_le_one.trans (Band.factor_ge _))
      (by positivity)
  change ∏ t ∈ range (k+1), F t ≤ (cap b:ℝ)
  have he : m+(k+1-m)=k+1 := by unfold m; omega
  rw [← prod_range_add, he, ← pow_mul, ← pow_add] at hh
  unfold cap
  push_cast
  rw [show 20*delay b*b^2 = 4*delay b*b^2 + 4*b*R by unfold R; ring]
  exact hh

theorem row_cost {b : ℕ} (hb : 1 ≤ b) :
    cost (family b hb).rows (length b+1) ≤ (cap b:ℝ) := by
  have hf : ∀ t ∈ range (length b), ((family b hb).rows t).factor = 1+1/(delay b:ℝ) := by
    intro t ht
    change 1+1/(if t < length b then (delay b:ℝ) else 1) = _
    rw [if_pos (mem_range.mp ht)]
  have he : ((family b hb).rows (length b)).factor = 2 := by
    change 1+1/(if length b < length b then (delay b:ℝ) else 1) = (2:ℝ)
    norm_num
  rw [cost,prod_range_succ,he,prod_congr rfl hf,prod_const,card_range]
  have h1 := pow_le_pow_right₀ (le_add_of_nonneg_right (one_div_pos.mpr (delay_pos b)).le :
      1 ≤ 1+1/(delay b:ℝ)) (by omega : length b ≤ 2*length b)
  have hh := mul_le_mul_of_nonneg_right (h1.trans (small_product hb)) (by norm_num : (0:ℝ) ≤ 2)
  rw [← pow_succ] at hh
  refine hh.trans ?_
  unfold cap
  push_cast
  apply pow_le_pow_right₀ (by norm_num)
  have h : 1 ≤ delay b * b^2 := Nat.one_le_iff_ne_zero.mpr (by
    have h' : 0 < b := hb
    unfold delay
    positivity)
  nlinarith

#print axioms sq_two
#print axioms delay_two
#print axioms two_to_four
#print axioms delay_bound
#print axioms family
#print axioms small_product
#print axioms decay
#print axioms profile_bound
#print axioms large_factor
#print axioms small_factor
#print axioms capped
#print axioms col_cost
#print axioms row_cost
end H6.Pulse
