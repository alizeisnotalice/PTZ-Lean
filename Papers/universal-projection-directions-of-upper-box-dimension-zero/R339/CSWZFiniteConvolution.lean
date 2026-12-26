import R339.CSWZFiniteEntropy
import R339.CSWZEnergyPopular
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

def finiteL2Square {I:Type*}(S:Finset I)(w:I→ℝ):ℝ:=∑x∈S,(w x)^2
def finiteL2 {I:Type*}(S:Finset I)(w:I→ℝ):ℝ:=Real.sqrt (finiteL2Square S w)

lemma finiteL2_nonneg {I:Type*}(S:Finset I)(w:I→ℝ):0≤finiteL2 S w:=Real.sqrt_nonneg _
lemma finiteL2_sq {I:Type*}(S:Finset I)(w:I→ℝ):(finiteL2 S w)^2=finiteL2Square S w:=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
lemma finiteL2_const_mul {I:Type*}(S:Finset I)(w:I→ℝ)(c:ℝ)(hc:0≤c):
    finiteL2 S (fun x=>c*w x)=c*finiteL2 S w:=by
  apply (sq_eq_sq₀ (finiteL2_nonneg _ _) (mul_nonneg hc (finiteL2_nonneg _ _))).mp
  rw [finiteL2_sq,mul_pow,finiteL2_sq]
  unfold finiteL2Square
  simp_rw [mul_pow,←Finset.mul_sum]
lemma finiteL2_triangle {I:Type*}(S:Finset I)(w v:I→ℝ):
    finiteL2 S (fun x=>w x+v x)≤finiteL2 S w+finiteL2 S v:=by
  apply (sq_le_sq₀ (finiteL2_nonneg _ _) (add_nonneg (finiteL2_nonneg _ _) (finiteL2_nonneg _ _))).mp
  rw [finiteL2_sq,add_sq,finiteL2_sq,finiteL2_sq]
  have H:∑x∈S,w x*v x≤finiteL2 S w*finiteL2 S v:=by
    have H':(∑x∈S,w x*v x)^2≤(finiteL2 S w*finiteL2 S v)^2:=by
      rw [mul_pow,finiteL2_sq,finiteL2_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq S w v
    exact (le_abs_self _).trans (by simpa [abs_of_nonneg (mul_nonneg (finiteL2_nonneg _ _) (finiteL2_nonneg _ _))] using sq_le_sq.mp H')
  have he:finiteL2Square S (fun x=>w x+v x)=finiteL2Square S w+finiteL2Square S v+2*(∑x∈S,w x*v x):=by
    unfold finiteL2Square
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _=>by ring
  rw [he]
  linarith
lemma finiteL2_sum {I J:Type*}(S:Finset I)(T:Finset J)(w:J→I→ℝ):
    finiteL2 S (fun x=>∑j∈T,w j x)≤∑j∈T,finiteL2 S (w j):=by
  induction T using Finset.induction_on with
  |empty=>simp [finiteL2,finiteL2Square]
  |insert a T ha ih=>
    simp_rw [Finset.sum_insert ha]
    exact (finiteL2_triangle S (w a) (fun x=>∑j∈T,w j x)).trans (add_le_add_left ih _)
lemma finiteL2_mono_weight {I:Type*}(S:Finset I)(w v:I→ℝ)(hw:∀i∈S,0≤w i)(h:∀i∈S,w i≤v i):
    finiteL2 S w≤finiteL2 S v:=by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i hi=>pow_le_pow_left₀ (hw i hi) (h i hi) 2

def finiteConv {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(z:G):ℝ:=
  ∑b∈B,if z-b∈A then u (z-b)*v b else 0

lemma finiteConv_nonneg {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)
    (hu:∀a∈A,0≤u a)(hv:∀b∈B,0≤v b)(z:G):0≤finiteConv A B u v z:=by
  unfold finiteConv
  apply Finset.sum_nonneg
  intro b hb
  split
  · exact mul_nonneg (hu _ (by assumption)) (hv b hb)
  · norm_num

lemma finiteConv_unsupported {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ){z:G}(hz:z∉A+B):
    finiteConv A B u v z=0:=by
  unfold finiteConv
  apply Finset.sum_eq_zero
  intro b hb
  have hn:z-b∉A:=fun ha=>hz (Finset.mem_add.mpr ⟨z-b,ha,b,hb,sub_add_cancel _ _⟩)
  simp [hn]

lemma finiteConv_shift_norm {G:Type*}[AddCommGroup G](A B:Finset G)(w:G→ℝ){b:G}(hb:b∈B):
    finiteL2 (A+B) (fun x=>if x-b∈A then w (x-b) else 0)=finiteL2 A w:=by
  unfold finiteL2 finiteL2Square
  congr 1
  let S:=A.image (fun a=>a+b)
  have hSA:S⊆A+B:=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩
  have hZero:∀x∈A+B,x∉S→(if x-b∈A then w (x-b) else 0)^2=0:=by
    intro x hx h
    have hn:x-b∉A:=fun H=>h (Finset.mem_image.mpr ⟨x-b,H,sub_add_cancel _ _⟩)
    simp [hn]
  rw [←Finset.sum_subset hSA hZero]
  unfold S
  rw [Finset.sum_image (fun x _ y _ h=>add_right_cancel h)]
  apply Finset.sum_congr rfl
  intro x hx
  simp [hx]

/-- Actual Young (2,1) inequality on finite-support convolutions.
All weights may be real; nonnegative second weights suffice. -/
theorem finite_young_21 {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(hv:∀b∈B,0≤v b):
    finiteL2 (A+B) (finiteConv A B u v)≤finiteL2 A u*(∑b∈B,v b):=by
  let W:=fun b z:G=>v b*(if z-b∈A then u (z-b) else 0)
  have he:finiteConv A B u v=(fun z=>∑b∈B,W b z):=by
    funext z
    unfold finiteConv W
    apply Finset.sum_congr rfl
    intro b hb
    split <;> simp_all [mul_comm]
  rw [he]
  refine (finiteL2_sum (A+B) B W).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  unfold W
  rw [finiteL2_const_mul _ _ _ (hv b hb),finiteConv_shift_norm A B u hb,mul_comm]

lemma finiteConv_card_bound {G:Type*}[AddCommGroup G](A B:Finset G)(z:G):
    finiteConv A B (fun _=>1) (fun _=>1) z=((B.filter fun b=>z-b∈A).card:ℝ):=by
  unfold finiteConv
  simp [Finset.sum_boole]
lemma finiteConv_sum_eq {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ):
    ∑z∈A+B,finiteConv A B u v z=(∑a∈A,u a)*(∑b∈B,v b):=by
  unfold finiteConv
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  let S:=A.image (fun a=>a+b)
  have hSA:S⊆A+B:=by intro z hz;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz;exact Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩
  have hZero:∀x∈A+B,x∉S→(if x-b∈A then u (x-b)*v b else 0)=0:=by
    intro x hx h
    have hn:x-b∉A:=fun H=>h (Finset.mem_image.mpr ⟨x-b,H,sub_add_cancel _ _⟩)
    simp [hn]
  rw [←Finset.sum_subset hSA hZero]
  unfold S
  rw [Finset.sum_image (fun x _ y _ h=>add_right_cancel h),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp [ha]

end
end R339.CSWZ
