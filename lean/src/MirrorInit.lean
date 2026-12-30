import MirrorStep

/-! Initial scaling and endpoint bounds from row sums alone. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Game I J} {c : Config}

variable [Nonempty I] [Nonempty J]

def base (d : I → ℝ) := 1 / ((univ.image d).min' (univ_nonempty.image _))
def initial (A : Game I J) := init (sumRow A) (base (sumRow A)) J

structure UnitScale (A : Game I J) (L : ℝ) : Prop where
  pos : 0 < L
  lower : ∀ i, 1 ≤ L * sumRow A i
  eq : ∃ i, L * sumRow A i = 1

omit [Nonempty J] in
theorem init_scale (data : Data A) : UnitScale A (base (sumRow A)) := by
  let d := sumRow A
  let E := univ.image d
  have he : E.Nonempty := univ_nonempty.image _
  let m := E.min' he
  obtain ⟨i,_,eq⟩ := mem_image.mp (E.min'_mem he)
  have pm : 0 < m := by rw [← show sumRow A i = m from eq]; exact data.row _
  have inv : 1/m * m = 1 := div_mul_cancel₀ _ pm.ne'
  have pos : 0 < 1/m := by positivity
  refine ⟨pos,?_,i,?_⟩
  · intro j
    have le : m ≤ sumRow A j := min'_le _ _ (mem_image_of_mem _ (mem_univ j))
    exact inv.ge.trans (mul_le_mul_of_nonneg_left le pos.le)
  · change 1/m * d i = 1
    rw [eq]
    exact inv

variable {L : ℝ} {x : I → ℝ} {y : J → ℝ}

omit [Fintype I] [Nonempty I] [Nonempty J] in
theorem cell_le (data : Data A) (i : I) (j : J) : A i j ≤ sumRow A i := by
  simpa [sumRow,right,dot,mass] using single (data.nn i) j

omit [Fintype I] [Nonempty I] [Nonempty J] in
theorem mass_lower (data : Data A) (u : UnitScale A L) (ny : NN y)
    {h : ℝ} (cov : ∀ i, h ≤ right A y i) : h*L ≤ mass y := by
  obtain ⟨i,eq⟩ := u.eq
  have b : h ≤ mass y * sumRow A i := by
    apply (cov i).trans
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cell_le data i j) (ny j)
  calc
    _ ≤ mass y * sumRow A i * L := mul_le_mul_of_nonneg_right b u.pos.le
    _ = mass y := by rw [mul_assoc,mul_comm (sumRow A i),eq,mul_one]

omit [Nonempty I] [Nonempty J] in
theorem mass_upper (u : UnitScale A L) (nx : NN x)
    {Q : ℝ} (bound : ∀ j, left A x j ≤ Q) :
    mass x ≤ size J * L * Q := by
  have b : mass x ≤ L * dot x (sumRow A) := by
    unfold dot
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (u.lower i) (nx i)]
  rw [← load_sum] at b
  have h := mass_le (y:=fun _ => Q) bound
  rw [mass_const] at h
  linarith only [b,mul_le_mul_of_nonneg_left h u.pos.le]

omit [Nonempty J] in
theorem init_x (data : Data A) (u : UnitScale A L) :
    Pos (init (sumRow A) L J).x ∧ mass (init (sumRow A) L J).x ≤ L ∧
    ∀ j, left A (init (sumRow A) L J).x j ≤ 1 := by
  let x := (init (sumRow A) L J).x
  have mp := size_pos I
  have px : Pos x := fun i => div_pos zero_lt_one (mul_pos mp (data.row i))
  have eq (i : I) : x i * sumRow A i = 1 / size I := by
    change 1/(size I * sumRow A i) * sumRow A i = _
    have p := data.row i
    field_simp
    ring
  have sum : dot x (sumRow A) = 1 := by
    unfold dot
    simp_rw [eq]
    rw [show (∑ _ : I, 1/size I) = _ from mass_const (I:=I) _]
    field_simp
  refine ⟨px,?_,?_⟩
  · change mass x ≤ L
    calc
      _ ≤ L * dot x (sumRow A) := by
        unfold dot
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (u.lower i) (px i).le]
      _ = L := by rw [sum,mul_one]
  · intro j
    apply le_trans _ sum.le
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cell_le data i j) (px i).le

theorem init_account (c : Config) (data : Data A) (u : UnitScale A L) :
    Account c A L (init (sumRow A) L J) 0 := by
  obtain ⟨px,b,load⟩ := init_x data u
  have np := size_pos J
  have py : Pos (init (sumRow A) L J).y := fun _ => div_pos u.pos np
  have tot : mass (init (sumRow A) L J).y = L := by
    change mass (fun _ : J => L / size J) = L
    rw [mass_const]
    field_simp
  refine ⟨px,py,fun _ => le_rfl,fun _ => le_rfl,?_,?_,?_,?_⟩
  · rw [tot]
    have z (K : Type) [Fintype K] : mass (fun _ : K => 0) = 0 := by simp [mass]
    change _ + mass (fun _ : J => 0) ≤ _ + mass (fun _ : I => 0)
    rw [z,z]
    linarith
  · intro i
    simp [init,time,right,dot]
  · intro j
    simp [init,time,left,dot]
  · let x := (init (sumRow A) L J).x
    have ng := load_nn data px.nn
    have h : mom c (left A x) ≤ size J := by
      have b1 : mass (powers c (left A x)) ≤ mass (fun _ : J => 1) := by
        apply mass_le
        intro j
        exact pow_le_one₀ (ng j) (load j)
      simpa [mom,mass_const] using b1
    have b2 := Real.log_le_log (pot_pos c (left A x)) (max_le (size_one J) h)
    simpa [init,growth,time,x] using b2

omit [Nonempty J] in
theorem initial_good (c : Config) (data : Data A) :
    Regular c (left A (initial A).x) := fun j =>
  ((init_x data (init_scale data)).2.2 j).trans c.one


#print axioms init_scale
#print axioms cell_le
#print axioms mass_lower
#print axioms mass_upper
#print axioms init_x
#print axioms init_account
#print axioms initial_good
end H6.Mirror
