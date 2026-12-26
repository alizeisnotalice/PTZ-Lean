import R339.CSWZFiniteConvolution
import R339.CSWZBSGAsymptotic
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def affineGridMap {d:ℕ}(a:ℝ)(t:Param d)(x:Param d):Param d:=a•x+t
def affineWeight {d:ℕ}(a:ℝ)(t:Param d)(u:Param d→ℝ)(x:Param d):ℝ:=u (a⁻¹•(x-t))
lemma affineGridMap_inj {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d):Function.Injective (affineGridMap a t):=by
  intro x y h
  funext i
  have H:=congrFun h i
  change a*x i+t i=a*y i+t i at H
  exact mul_left_cancel₀ ha.ne' (add_right_cancel H)

lemma affineWeight_map {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(u:Param d→ℝ)(x:Param d):
    affineWeight a t u (affineGridMap a t x)=u x:=by
  unfold affineWeight affineGridMap
  rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

lemma affineGridMap_add {d:ℕ}(a:ℝ)(t x y:Param d):
    affineGridMap a t x+affineGridMap a t y=affineGridMap a (t+t) (x+y):=by
  unfold affineGridMap
  simp [smul_add]
  abel

lemma affineGridMap_sub {d:ℕ}(a:ℝ)(t x y:Param d):
    affineGridMap a (t+t) x-affineGridMap a t y=affineGridMap a t (x-y):=by
  unfold affineGridMap
  simp [smul_sub]
  abel

lemma affine_sumset_eq {d:ℕ}(a:ℝ)(t:Param d)(A B:Finset (Param d)):
    A.image (affineGridMap a t)+B.image (affineGridMap a t)=(A+B).image (affineGridMap a (t+t)):=by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨p+q,Finset.mem_add.mpr ⟨p,hp,q,hq,rfl⟩,(affineGridMap_add a t p q).symm⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨p,hp,q,hq,rfl⟩:=Finset.mem_add.mp hy
    exact Finset.mem_add.mpr ⟨affineGridMap a t p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,affineGridMap a t q,Finset.mem_image.mpr ⟨q,hq,rfl⟩,affineGridMap_add a t p q⟩

lemma affine_mem_image_iff {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A:Finset (Param d))(x:Param d):
    affineGridMap a t x∈A.image (affineGridMap a t)↔x∈A:=by
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩:=Finset.mem_image.mp hx
    rw [←affineGridMap_inj ha t hxy]
    exact hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

lemma affine_weight_sum {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A:Finset (Param d))(u:Param d→ℝ):
    ∑x∈A.image (affineGridMap a t),affineWeight a t u x=∑x∈A,u x:=by
  rw [Finset.sum_image (fun x _ y _ h=>affineGridMap_inj ha t h)]
  apply Finset.sum_congr rfl
  intro x _
  exact affineWeight_map ha t u x

lemma affine_weight_nonneg {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A:Finset (Param d))(u:Param d→ℝ)
    (hu:∀x∈A,0≤u x):∀y∈A.image (affineGridMap a t),0≤affineWeight a t u y:=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  simpa [affineWeight_map ha t u x] using hu x hx

lemma affine_l2_invariant {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A:Finset (Param d))(u:Param d→ℝ):
    finiteL2 (A.image (affineGridMap a t)) (affineWeight a t u)=finiteL2 A u:=by
  unfold finiteL2 finiteL2Square
  congr 1
  rw [Finset.sum_image (fun x _ y _ h=>affineGridMap_inj ha t h)]
  apply Finset.sum_congr rfl
  intro x _
  rw [affineWeight_map ha]

/-- Exact affine covariance of the genuine convolution on
finite supports. In particular arbitrarily fine lattice
normalization does not rely on a coarsening inequality. -/
theorem affine_conv_value {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A B:Finset (Param d))(u v:Param d→ℝ)(z:Param d):
    finiteConv (A.image (affineGridMap a t)) (B.image (affineGridMap a t))
      (affineWeight a t u) (affineWeight a t v) (affineGridMap a (t+t) z)=finiteConv A B u v z:=by
  unfold finiteConv
  rw [Finset.sum_image (fun x _ y _ h=>affineGridMap_inj ha t h)]
  apply Finset.sum_congr rfl
  intro x _
  rw [affineGridMap_sub,affineWeight_map ha,affineWeight_map ha]
  by_cases h:z-x∈A
  · rw [if_pos h,if_pos]
    exact (affine_mem_image_iff ha t A (z-x)).mpr h
  · rw [if_neg h,if_neg]
    exact fun H=>h ((affine_mem_image_iff ha t A (z-x)).mp H)

theorem affine_conv_l2_invariant {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A B:Finset (Param d))(u v:Param d→ℝ):
    finiteL2 ((A.image (affineGridMap a t))+(B.image (affineGridMap a t)))
      (finiteConv (A.image (affineGridMap a t)) (B.image (affineGridMap a t))
        (affineWeight a t u) (affineWeight a t v))=
      finiteL2 (A+B) (finiteConv A B u v):=by
  rw [affine_sumset_eq]
  unfold finiteL2 finiteL2Square
  congr 1
  -- finiteConv uses generic classical decidability, whereas
  -- finite pointwise sums and image at Param d are native.
  rw [Finset.sum_image (fun x _ y _ h=>affineGridMap_inj ha _ h)]
  apply Finset.sum_congr rfl
  intro x _
  rw [affine_conv_value ha]

lemma affineGridMap_dist {d:ℕ}{a:ℝ}(ha:0<a)(t x y:Param d):
    dist (affineGridMap a t x) (affineGridMap a t y)=a*dist x y:=by
  unfold affineGridMap
  rw [dist_add_right,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg ha.le,←dist_eq_norm]

lemma dyScale_add_nat (i j:ℕ):dyScale (i+j)=dyScale i*dyScale j:=by
  unfold dyScale
  rw [pow_add]

lemma affine_dyadic_grid_centered {d j k:ℕ}(A:Finset (Param d))(hA:GridPoints (dyScale j) A)
    (hjk:0<j+k):
    GridPoints (dyScale (j+k)) (A.image (affineGridMap (dyScale k) (fun _=>(1:ℝ)/2))):=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨u,rfl⟩:=hA y hy
  refine ⟨fun i=>u i+(2:ℤ)^(j+k-1),?_⟩
  funext i
  change dyScale k*((u i:ℝ)*dyScale j)+1/2=((u i+(2:ℤ)^(j+k-1):ℤ):ℝ)*dyScale (j+k)
  rw [Int.cast_add,Int.cast_pow,Int.cast_ofNat,add_mul,dyScale_add_nat]
  have hPow:(2:ℝ)^(j+k-1)*(dyScale j*dyScale k)=1/2:=by
    rw [←dyScale_add_nat]
    unfold dyScale
    have he:j+k=(j+k-1)+1:=by omega
    have hh:((2:ℝ)⁻¹)^(j+k)=((2:ℝ)⁻¹)^(j+k-1)*((2:ℝ)⁻¹):=by
      conv_lhs=>rw [he,pow_succ]
    rw [hh,←mul_assoc,←mul_pow,mul_inv_cancel₀ (by norm_num: (2:ℝ)≠0),one_pow,one_mul]
    norm_num
  rw [hPow]
  ring
end
end R339.CSWZ
