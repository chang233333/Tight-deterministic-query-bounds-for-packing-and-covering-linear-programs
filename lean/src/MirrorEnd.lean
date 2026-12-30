import MirrorInit

/-! A posteriori scaling by the actual maximum load. No optimal packing or minimax oracle. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Game I J} {c : Config}

variable [Nonempty I] [Nonempty J] {s : State I J} {L : ℝ} {u : ℕ}

def loss (c : Config) (I J : Type) [Fintype I] [Fintype J] :=
  Real.log (size I * size J * c.r^2)
def pad (J : Type) [Fintype J] := 2 * Real.log (size J)
def Horizon (c : Config) (I J : Type) [Fintype I] [Fintype J] (ε : ℝ) (T : ℕ) :=
  0 < ε ∧ ε ≤ 1 ∧
  2 * (loss c I J + (pad J + 4)) ≤ ε * time c T

theorem loss_nn (c : Config) (I J : Type) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] :
    0 ≤ loss c I J :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (size_one I) (size_one J)) c.one)

theorem pad_nn (J : Type) [Fintype J] [Nonempty J] :
    0 ≤ pad J := mul_nonneg (by norm_num) (Real.log_nonneg (size_one J))

theorem row_bound (data : Data A) (acc : Account c A L s u)
    (safe : Regular c (left A s.x)) (i : I) :
    time c s.count - loss c I J ≤ right A s.C i := by
  let x0 := (init (sumRow A) L J).x i
  have mi := size_pos I
  have nx := size_pos J
  have hrow := data.row i
  have hx : 0 < x0 := div_pos zero_lt_one (mul_pos mi hrow)
  have le : s.x i * sumRow A i ≤ size J * c.r^2 := by
    have hn : NN (fun k => s.x k * sumRow A k) :=
      fun k => mul_nonneg (acc.px k).le (data.row k).le
    have b : s.x i * sumRow A i ≤ dot s.x (sumRow A) := single hn i
    rw [← load_sum] at b
    have h := mass_le (x:=left A s.x) (y:=fun _ => c.r^2) safe
    rw [mass_const] at h
    exact b.trans h
  have h : s.x i / x0 ≤ size I * size J * c.r^2 := by
    change s.x i / (1/(size I * sumRow A i)) ≤ _
    rw [one_div,div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left le mi.le]
  have log := Real.log_le_log (div_pos (acc.px i) hx) h
  rw [Real.log_div (acc.px i).ne' hx.ne'] at log
  change Real.log (s.x i) - Real.log ((init (sumRow A) L J).x i) ≤ loss c I J at log
  linarith only [acc.row i,log]

omit [Nonempty I] in
theorem col_bound (scale : UnitScale A L) (acc : Account c A L s u) (j : J) :
    left A s.P j ≤ time c s.count + pad J + mass s.y / (size J * L) := by
  have ps := size_pos J
  have pl := scale.pos
  have eq : Real.log (s.y j) - Real.log (L / size J) =
      pad J + Real.log (s.y j / (size J * L)) := by
    rw [Real.log_div pl.ne' ps.ne',Real.log_div (acc.py j).ne' (mul_pos ps pl).ne',
        Real.log_mul ps.ne' pl.ne',pad]
    ring
  have bound := (Real.log_le_self (div_nonneg (acc.py j).le (mul_pos ps pl).le)).trans
    (div_le_div_of_nonneg_right (single acc.py.nn j) (mul_pos ps pl).le)
  linarith only [eq,bound,acc.col j]


theorem final_mass {H a b L n C P Y Q : ℝ}
    (hl : 0 < L) (hn : 1 ≤ n) (ny : 0 ≤ Y) (nq : 0 ≤ Q)
    (long : 2*a+b+4 ≤ H) (gap : 2 < H-a)
    (balance : Y + C ≤ 2*L + P) (cover : (H-a)*L ≤ C)
    (pack : P ≤ n*L*Q) (price : Q ≤ H+b + Y/(n*L)) :
    0 < P ∧ 0 < C ∧ Q*C ≤ (H+b+4)*P := by
  have room := mul_lt_mul_of_pos_right gap hl
  have pp : 0 < P := by linarith
  have cp : 0 < C := by linarith
  have pL : 0 < n*L := mul_pos (by linarith) hl
  have scaled : Y/(n*L)*L ≤ Y := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pL]
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn hl.le) ny]
  have low : Q*L ≤ 2*P := by
    linarith only [mul_le_mul_of_nonneg_right price hl.le,scaled,
      mul_le_mul_of_nonneg_right long hl.le,balance,cover,ny]
  have high : Y/(n*L) * P ≤ Q*Y := by
    apply le_trans (mul_le_mul_of_nonneg_left pack (div_nonneg ny pL.le))
    rw [← mul_assoc,div_mul_cancel₀ _ pL.ne',mul_comm]
  refine ⟨pp,cp,?_⟩
  linarith only [mul_le_mul_of_nonneg_left balance nq,low,high,
    mul_le_mul_of_nonneg_right price pp.le]

def normalize (x : I → ℝ) := fun i => x i / mass x
def answer (s : State I J) := (normalize s.P, normalize s.C)
def Solves (A : Game I J) (ε : ℝ) (out : (I → ℝ) × (J → ℝ)) :=
  Pr out.1 ∧ Pr out.2 ∧ ∀ i j, left A out.1 j ≤ (1+ε) * right A out.2 i

omit [Nonempty I] in
theorem normalized {x y : I → ℝ} : dot (normalize x) y = dot x y / mass x := by
  simp only [dot,normalize,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem endpoint (data : Data A) (scale : UnitScale A L) (acc : Account c A L s u)
    {ε : ℝ} (endtime : Horizon c I J ε s.count)
    (safe : Regular c (left A s.x)) : Solves A ε (answer s) := by
  let H := time c s.count
  let a := loss c I J
  let b := pad J
  have h0 : 0 ≤ H := mul_nonneg (Nat.cast_nonneg _) c.pos.le
  have a0 : 0 ≤ a := loss_nn _ _ _
  have b0 : 0 ≤ b := pad_nn _
  have ep := endtime.1
  have e1 := endtime.2.1
  have cap : 2 * (a + (b + 4)) ≤ ε * H := endtime.2.2
  have dbl : 2 * (a + (b + 4)) ≤ H := cap.trans (by nlinarith)
  have gap : 2 < H-a := by linarith
  have long : 2*a+b+4 ≤ H := by linarith
  have finish : H+b+4 ≤ (1+ε)*(H-a) := by nlinarith
  obtain ⟨j0,_,maxj⟩ := univ.exists_max_image (left A s.P) univ_nonempty
  let Q := left A s.P j0
  have top (j : J) : left A s.P j ≤ Q := maxj j (mem_univ _)
  have bal : mass s.y + mass s.C ≤ 2*L + mass s.P := by
    linarith only [mass_nn acc.px.nn,acc.balance]
  have cov : (H-a)*L ≤ mass s.C := mass_lower data scale acc.nc (row_bound data acc safe)
  have hi : Q ≤ H + b + mass s.y / (size J * L) := col_bound scale acc j0
  obtain ⟨pp,cp,obj⟩ := final_mass scale.pos (size_one J) (mass_nn acc.py.nn)
    (load_nn data acc.np j0) long gap bal cov (mass_upper scale acc.np top) hi
  refine ⟨normal acc.np pp,normal acc.nc cp,?_⟩
  intro i j
  change dot (normalize s.P) _ ≤ (1+ε)*dot (normalize s.C) _
  rw [normalized,normalized,← mul_div_assoc,div_le_div_iff₀ pp cp]
  calc
    _ ≤ Q*mass s.C := mul_le_mul_of_nonneg_right (top j) cp.le
    _ ≤ (H+b+4)*mass s.P := obj
    _ ≤ (1+ε)*(H-a)*mass s.P := mul_le_mul_of_nonneg_right finish pp.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (row_bound data acc safe i) (by linarith)) pp.le

#print axioms loss_nn
#print axioms pad_nn
#print axioms row_bound
#print axioms col_bound
#print axioms final_mass
#print axioms normalized
#print axioms endpoint
end H6.Mirror
