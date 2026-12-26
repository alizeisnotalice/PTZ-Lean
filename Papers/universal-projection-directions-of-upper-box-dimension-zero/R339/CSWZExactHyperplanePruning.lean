import R339.CSWZProjectionBranchSum
import R339.CSWZUniformBranchPruning
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def planeHitChildren {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(h:ℝ)(P:Finset (Param d)):Prop:=
  ∃e:E,‖e‖=1∧∃t:ℝ,∀x∈P,∃y:Param d,
    (∀a:Fin d,x a≤y a∧y a<x a+h)∧inner ℝ e (framePoint b y)=t

lemma planeHitChildren_mono {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(h:ℝ){P Q:Finset (Param d)}
    (hPQ:P⊆Q)(H:planeHitChildren b h Q):planeHitChildren b h P:=by
  obtain ⟨e,he,t,H⟩:=H
  exact ⟨e,he,t,fun x hx=>H x (hPQ hx)⟩

lemma unit_normal_of_proper {d:ℕ}(hd:Module.finrank ℝ E=d)(W:Submodule ℝ E)(hW:Module.finrank ℝ W<d):
    ∃e:E,‖e‖=1∧e∈Wᗮ:=by
  have hDim:=W.finrank_add_finrank_orthogonal
  rw [hd] at hDim
  have hPos:0<Module.finrank ℝ Wᗮ:=by omega
  have hne:Wᗮ≠⊥:=fun H=>by rw [H,finrank_bot] at hPos;omega
  obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖v‖⁻¹•v,?_,Wᗮ.smul_mem _ hv⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

lemma framePoint_coord_inverse {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:E):
    framePoint b (fun i=>basisCoord b i x)=x:=by
  apply b.repr.injective
  funext i
  rw [←basisCoord_repr,framePoint_coord,basisCoord_repr]

lemma framePoint_center_norm {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E){h:ℝ}(hh:0<h)(x:Param d):
    ‖framePoint b (x+fun _=>h/2)-framePoint b x‖≤(d:ℝ)*h/2:=by
  rw [framePoint_add,add_sub_cancel_left]
  refine (basis_norm_le_sum b _).trans ?_
  simp only [framePoint_coord,abs_of_nonneg (show 0≤h/2 from by positivity),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

/-- For a corner x and a unit normal, every plane whose offset
differs from the center's offset by <= h/4 hits the actual
interior of the half-open h-child cube. -/
lemma plane_hits_child_of_offset {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E){h:ℝ}(hh:0<h)(x:Param d)
    (e:E)(he:‖e‖=1)(t:ℝ)
    (hNear:|t-inner ℝ e (framePoint b (x+fun _=>h/2))|≤h/4):
    ∃y:Param d,(∀a:Fin d,x a≤y a∧y a<x a+h)∧inner ℝ e (framePoint b y)=t:=by
  let z:=framePoint b (x+fun _=>h/2)
  let s:=t-inner ℝ e z
  let y:=fun i=>basisCoord b i (z+s•e)
  refine ⟨y,?_,?_⟩
  · intro a
    have hc:|basisCoord b a e|≤1:=by
      change |inner ℝ (b a) e|≤_
      simpa [b.orthonormal.1 a,he] using abs_real_inner_le_norm (b a) e
    have hD:|s*basisCoord b a e|≤h/4:=by
      rw [abs_mul]
      exact (mul_le_mul hNear hc (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    unfold y z
    rw [map_add,map_smul,smul_eq_mul,framePoint_coord,Pi.add_apply]
    rw [abs_le] at hD
    constructor <;> linarith
  · rw [framePoint_coord_inverse]
    have Hi:inner ℝ e e=1:=by rw [real_inner_self_eq_norm_sq,he,one_pow]
    rw [inner_add_right,real_inner_smul_right,Hi,mul_one]
    unfold s
    ring

def planeShiftConstant (d T:ℕ):ℕ:=2*(4*(T+d)+2)+1

/-- Every genuine finite set of child corners near a proper
affine plane has a large subset whose *actual half-open child
cubes* intersect one hyperplane. Explicit finite shift family,
not replacement by a thickened plane. -/
theorem tube_to_exact_plane {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)
    {h:ℝ}(hh:0<h)(P:Finset (Param d))(hP:P.Nonempty)(W:Submodule ℝ E)(hW:Module.finrank ℝ W<d)
    (c:E)(T:ℕ)(hTube:∀x∈P,∃z:W,‖framePoint b x-(c+(z:E))‖≤(T:ℝ)*h):
    ∃Q⊆P,Q.Nonempty∧P.card≤planeShiftConstant d T*Q.card∧planeHitChildren b h Q:=by
  obtain ⟨e,he,hE⟩:=unit_normal_of_proper hd W hW
  let center:=fun x:Param d=>framePoint b (x+fun _=>h/2)
  let q:=fun x:Param d=>4*(inner ℝ e (center x)-inner ℝ e c)/h
  let f:=fun x=>⌊q x⌋
  let J:ℕ:=4*(T+d)+2
  have hJ:∀x∈P,f x∈Finset.Icc (-(J:ℤ)) (J:ℤ):=by
    intro x hx
    obtain ⟨z,hz⟩:=hTube x hx
    have hOrth:inner ℝ e (z:E)=0:=by
      have H:inner ℝ (z:E) e=0:=(Submodule.mem_orthogonal W e).mp hE _ z.2
      simpa [real_inner_comm] using H
    have hDiff:|inner ℝ e (framePoint b x)-inner ℝ e c|≤(T:ℝ)*h:=by
      have H:=abs_real_inner_le_norm e (framePoint b x-(c+(z:E)))
      rw [inner_sub_right,inner_add_right,hOrth,add_zero,he,one_mul] at H
      exact H.trans hz
    have hNorm:=framePoint_center_norm b hh x
    have hCenter:|inner ℝ e (center x)-inner ℝ e (framePoint b x)|≤(d:ℝ)*h/2:=by
      rw [←inner_sub_right]
      have H:|inner ℝ e (center x-framePoint b x)|≤‖center x-framePoint b x‖:=by simpa [he] using abs_real_inner_le_norm e (center x-framePoint b x)
      exact H.trans hNorm
    have hQ:|q x|≤4*((T:ℝ)+d):=by
      unfold q
      rw [abs_div,abs_of_pos hh,abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ))]
      have hTri:|inner ℝ e (center x)-inner ℝ e c|≤
          |inner ℝ e (center x)-inner ℝ e (framePoint b x)|+|inner ℝ e (framePoint b x)-inner ℝ e c|:=by
        simpa [Real.dist_eq] using dist_triangle (inner ℝ e (center x)) (inner ℝ e (framePoint b x)) (inner ℝ e c)
      apply (div_le_iff₀ hh).mpr
      nlinarith
    have hf1:=Int.floor_le (q x)
    have hf2:=Int.lt_floor_add_one (q x)
    rw [abs_le] at hQ
    apply Finset.mem_Icc.mpr
    have H0:-(J:ℝ)≤(f x:ℝ)∧(f x:ℝ)≤J:=by unfold J f;push_cast;constructor <;> linarith
    exact ⟨by exact_mod_cast H0.1,by exact_mod_cast H0.2⟩
  let V:=Finset.Icc (-(J:ℤ)) (J:ℤ)
  have hV:V.Nonempty:=⟨0,Finset.mem_Icc.mpr (by constructor <;> omega)⟩
  obtain ⟨k,hk,hMax⟩:=Finset.exists_max_image V (fun k=>(P.filter fun x=>f x=k).card) hV
  let Q:=P.filter (fun x=>f x=k)
  have hC:P.card≤V.card*Q.card:=by
    rw [Finset.card_eq_sum_card_fiberwise hJ]
    calc
      _≤∑j∈V,Q.card:=Finset.sum_le_sum fun j hj=>hMax j hj
      _=_:=by simp
  have hVC:V.card=planeShiftConstant d T:=by
    unfold V J planeShiftConstant
    rw [Int.card_Icc]
    omega
  have hQ:Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra H
    have hZero:Q.card=0:=Nat.eq_zero_of_not_pos H
    rw [hZero,mul_zero] at hC
    exact hP.card_pos.not_le hC
  refine ⟨Q,Finset.filter_subset _ _,hQ,hVC ▸ hC,e,he,inner ℝ e c+(k:ℝ)*h/4,?_⟩
  intro x hx
  have hxF:f x=k:=(Finset.mem_filter.mp hx).2
  have hf1:=Int.floor_le (q x)
  have hf2:=Int.lt_floor_add_one (q x)
  change (f x:ℝ)≤q x at hf1
  change q x<(f x:ℝ)+1 at hf2
  rw [hxF] at hf1 hf2
  have H1 : ((k:ℝ)*h/4) ≤ inner ℝ e (center x)-inner ℝ e c:=by
    unfold q at hf1
    nlinarith [(le_div_iff₀ hh).mp hf1]
  have H2:inner ℝ e (center x)-inner ℝ e c≤((k:ℝ)+1)*h/4:=by
    unfold q at hf2
    nlinarith [(div_lt_iff₀ hh).mp hf2]
  apply plane_hits_child_of_offset b hh x e he
  change |inner ℝ e c+(k:ℝ)*h/4-inner ℝ e (center x)|≤h/4
  rw [abs_le]
  constructor <;> linarith

end
end R339.CSWZ
