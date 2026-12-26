import R339.CSWZStickyHalfScale
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def stickyGlobalCoeff (k m:ℕ):ℝ:=((2*m+7:ℕ):ℝ)^k
def stickyMicroCoeff (k m:ℕ):ℝ:=((4*m+11:ℕ):ℝ)^(k+m)*5^k*stickyLocalC m
def stickyRectCoeff (k m:ℕ)(t:ℝ):ℝ:=((2*m+5:ℕ):ℝ)^k*2^t
def stickyCoarseCoeff (m:ℕ)(t:ℝ):ℝ:=((m:ℝ)+2)^t*2^t
def stickySlabCoeff (k m:ℕ)(t:ℝ):ℝ:=stickyGlobalCoeff k m*stickyMicroCoeff k m*(stickyWindowK m)^t*2^t
def stickyYmaxCoeff (m:ℕ):ℝ:=7^m*stickyLocalC m
def stickyYnumCoeff (m:ℕ):ℝ:=verticalFrostConstant m*2^m
def stickyGeoK (k m:ℕ)(t:ℝ):ℝ:=
  1+stickyGlobalCoeff k m+stickyMicroCoeff k m+stickyRectCoeff k m t+stickyCoarseCoeff m t+
    stickySlabCoeff k m t+stickyYmaxCoeff m+stickyYnumCoeff m

lemma sticky_coeff_nonneg (k m:ℕ)(t:ℝ):
    0 ≤ stickyGlobalCoeff k m∧0 ≤ stickyMicroCoeff k m∧0 ≤ stickyRectCoeff k m t∧0 ≤ stickyCoarseCoeff m t∧
    0 ≤ stickySlabCoeff k m t∧0 ≤ stickyYmaxCoeff m∧0 ≤ stickyYnumCoeff m:=by
  unfold stickyGlobalCoeff stickyMicroCoeff stickyRectCoeff stickyCoarseCoeff stickySlabCoeff stickyYmaxCoeff stickyYnumCoeff verticalFrostConstant stickyLocalC stickyWindowK stickyWindowL
  exact ⟨by positivity,by positivity,by positivity,by positivity,by unfold stickyGlobalCoeff stickyMicroCoeff stickyLocalC stickyWindowK stickyWindowL;positivity,by positivity,by positivity⟩

lemma stickyGeoK_bounds (k m:ℕ)(t:ℝ):
    let K:=stickyGeoK k m t
    1 ≤ K∧stickyGlobalCoeff k m ≤ K∧stickyMicroCoeff k m ≤ K∧stickyRectCoeff k m t ≤ K∧stickyCoarseCoeff m t ≤ K∧
      stickySlabCoeff k m t ≤ K∧stickyYmaxCoeff m ≤ K∧stickyYnumCoeff m ≤ K:=by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=sticky_coeff_nonneg k m t
  dsimp [stickyGeoK]
  exact ⟨by linarith only [h1,h2,h3,h4,h5,h6,h7],by linarith only [h1,h2,h3,h4,h5,h6,h7],
    by linarith only [h1,h2,h3,h4,h5,h6,h7],by linarith only [h1,h2,h3,h4,h5,h6,h7],
    by linarith only [h1,h2,h3,h4,h5,h6,h7],by linarith only [h1,h2,h3,h4,h5,h6,h7],
    by linarith only [h1,h2,h3,h4,h5,h6,h7],by linarith only [h1,h2,h3,h4,h5,h6,h7]⟩

lemma stickyWindowK_width (m:ℕ):4*((m:ℝ)+1) ≤ stickyWindowK m:=by
  have H:(m+1:ℕ) ≤ 2^(m+1):=Nat.le_of_lt (Nat.lt_pow_self (by norm_num:1 < (2:ℕ)))
  have H':(m:ℝ)+1 ≤ (2:ℝ)^(m+1):=by exact_mod_cast H
  unfold stickyWindowK stickyWindowL
  rw [show m+3=(m+1)+2 by omega,pow_add]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) m]

def GoodStickyFamily {k m:ℕ}(P Q:Finset (Param (k+m)))(θ:Param (k*m))(j:ℕ)(σ η ζ:ℝ):Prop:=
  ∀p∈Q,p∈P∧(dyScale j)^(ζ-σ) ≤ (fiberCount P θ p (dyScale j) 1:ℝ)∧p∉stickyLocalBad P θ j σ η

/-- Actual geometric packing bounds for the sticky self-improvement.
These discharge every geometric scalar condition in
sticky_ABC_from_budgets with one fixed-dimensional K. -/
theorem actual_sticky_geometry_budgets {I:Type*}{k m:ℕ}(j:ℕ)
    (b t σ η ζ:ℝ)(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)(hη:0 ≤ η)
    (hn:m+4 ≤ j/2)(hSmall:dyScale (j/2-(m+4)) ≤ (dyScale j)^η)
    (P P0:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hBox:∀p∈P,p∈unitCube (k+m))(hReg:FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)))
    (θ0:Param (k*m))(hθ0:∀a,|θ0 a| ≤ 1)(hGood0:GoodStickyFamily P P0 θ0 j σ η ζ)
    (F:Finset I)(Q:I → Finset (Param (k+m)))(center:I → Param (k*m))
    (hθ:∀i∈F,∀a,|center i a| ≤ 1)(hRel:∀i∈F,∀a,|relativeDirection (dyScale (j/2)) θ0 (center i) a| ≤ 1)
    (hGood:∀i∈F,GoodStickyFamily P (Q i) (center i) j σ η ζ):
    let δ:=dyScale j
    let Δ:=dyScale (j/2)
    let s:=dyScale (j-j/2)
    let K:=stickyGeoK k m t
    ((P0.image (rectCode θ0 Δ s)).card:ℝ) ≤ K*δ^(-t/2-b)∧
    (projectionCoverCount δ (P0.image (coordinateProjection θ0)):ℝ) ≤ K*δ^(σ-ζ-t-b)∧
    (∀v,finiteMass (rectCell P0 θ0 δ s v) μ ≤ K*δ^(t-σ/2-2*b))∧
    (∀v,finiteMass (rectCell P0 θ0 Δ s v) μ ≤ K*δ^(t/2-b))∧
    (∀u,(projectionCoverCount δ ((referenceSlab P0 θ0 Δ u).image (coordinateProjection θ0)):ℝ) ≤ K*δ^((σ-t)/2-ζ-b))∧
    (∀i∈F,∀u,(projectionCoverCount δ ((referenceSlab (Q i) θ0 Δ u).image (coordinateProjection (center i))):ℝ) ≤ K*δ^((σ-t)/2-ζ-b))∧
    (∀u,∀H⊆P0.image (rectCode θ0 Δ s),((stickyYSet H s u).card:ℝ) ≤ K*δ^(-σ/2))∧
    (∀u,∀H⊆P0.image (rectCode θ0 Δ s),∀x r,s ≤ r → (((stickyYSet H s u).filter fun y=> y∈ball x r).card:ℝ) ≤ 
      K*δ^(-σ/2-η*(m:ℝ))*r^σ):=by
  let δ:=dyScale j
  let n:=j/2
  let l:=j-n
  let Δ:=dyScale n
  let s:=dyScale l
  let K:=stickyGeoK k m t
  let C:=δ^(-b)
  let M:=δ^(ζ-σ)
  let K0:=stickyWindowK m
  let r0:=dyScale (n-(m+4))
  have hδ:=dyScale_pos j
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos l
  have hC:=Real.rpow_nonneg hδ.le (-b)
  have hM:=Real.rpow_pos_of_pos hδ (ζ-σ)
  have hL:=sticky_windowL_bound m
  have hK0:1 ≤ K0:=by unfold K0 stickyWindowK;linarith [Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨hnl,hlj,hln,hδE,hDs,hSqrtS,hSqrtD,hD2,hS2⟩:=sticky_half_scale j
  have hδs:=dyScale_le _ _ hlj
  have hδΔ:=dyScale_le _ _ (hnl.trans hlj)
  have hsΔ:=dyScale_le _ _ hnl
  have hΔη:Δ ≤ δ^η:= (dyScale_le _ _ (Nat.sub_le n (m+4))).trans hSmall
  have hr0:r0=K0*Δ:=by
    unfold r0 K0
    rw [sticky_windowK_pow]
    have H:dyScale n=dyScale (m+4)*dyScale (n-(m+4)):=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
    unfold Δ
    rw [H,←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]
  have hr0pos:=dyScale_pos (n-(m+4))
  have hrW:4*((m:ℝ)+1)*Δ ≤ r0:=by rw [hr0];exact mul_le_mul_of_nonneg_right (stickyWindowK_width m) hΔ.le
  have hr2:2*δ ≤ r0:=by
    have H:2*δ ≤ 2*Δ:=mul_le_mul_of_nonneg_left hδΔ (by norm_num)
    exact H.trans (by rw [hr0];exact mul_le_mul_of_nonneg_right (by linarith [stickyWindowK_width m,Nat.cast_nonneg (α:=ℝ) m]) hΔ.le)
  obtain ⟨hK,hKG,hKM,hKN,hKB,hKA,hKY,hKYF⟩:=stickyGeoK_bounds k m t
  obtain ⟨hsT,hDT,hDmT⟩:=sticky_half_powers j ht
  obtain ⟨hsσ,hDσ,hDmσ⟩:=sticky_half_powers j hσ
  have hRatio:δ/s=Δ:=by change dyScale j/dyScale (j-j/2)=dyScale (j/2);rw [hδE,mul_div_cancel_right₀ _ hs.ne']
  have hInvRat:s/δ=Δ⁻¹:=by change dyScale (j-j/2)/dyScale j=(dyScale (j/2))⁻¹;rw [hδE];field_simp [hs.ne',hΔ.ne'] <;> ring
  have hP0:P0⊆P:=fun p hp=> (hGood0 p hp).1
  have hUnit0:∀p∈P0,p∈unitCube (k+m):=fun p hp=> hBox p (hP0 hp)
  have hCoverUnit:∀r:ℝ,δ ≤ r → r ≤ 1 → (projectionCoverCount r P:ℝ) ≤ C*(1/r)^t:=by
    intro r hr hr1
    have H:=hReg.2.2 0 r 1 hr hr1
    rwa [unit_closedPart_eq hBox] at H
  have hNcoarse:(projectionCoverCount s P0:ℝ) ≤ C*(1/s)^t:=
    (by exact_mod_cast coverCount_mono s hP0 : (projectionCoverCount s P0:ℝ) ≤ projectionCoverCount s P).trans (hCoverUnit s hδs (dyScale_le_one l))
  have h0:∀p∈P0,(fiberCount P θ0 p δ s:ℝ) ≤ stickyLocalC m*(s/δ)^σ:=by
    intro p hp
    exact low_local_of_good P θ0 p (hP0 hp) j j l η σ (hGood0 p hp).2.2 le_rfl hlj
      (by rw [hRatio];exact hΔη)
  have hSlab:∀Q':Finset (Param (k+m)),∀θ:Param (k*m),(∀a,|θ a| ≤ 1) → 
      (∀a,|relativeDirection Δ θ0 θ a| ≤ 1) → GoodStickyFamily P Q' θ j σ η ζ → 
      ∀u,(projectionCoverCount δ ((referenceSlab Q' θ0 Δ u).image (coordinateProjection θ)):ℝ) ≤ K*δ^((σ-t)/2-ζ-b):=by
    intro Q' θ hθ' hRel' hGood' u
    have hQ':Q'⊆P:=fun p hp=> (hGood' p hp).1
    have hLo:∀p∈Q',(fiberCount P θ p r0 1:ℝ) ≤ stickyLocalC m*(1/r0)^σ:=by
      intro p hp
      have H:=low_local_of_good P θ p (hQ' hp) j (n-(m+4)) 0 η σ (hGood' p hp).2.2 (by omega) (Nat.zero_le _)
        (by simpa [dyScale] using hSmall)
      simpa only [show dyScale 0=1 by norm_num [dyScale]] using H
    have H:=reference_slab_projection_budget P Q' μ θ0 θ hθ' hδ hΔ hr2 hrW hC (mul_nonneg (by unfold stickyLocalC stickyWindowK stickyWindowL;positivity) (Real.rpow_nonneg (one_div_nonneg.mpr hr0pos.le) _))
      hReg hBox hQ' (fun p hp=> (hGood' p hp).2.1) hLo hRel' u
    have hB:((1/r0)^σ)*(r0/δ)^t ≤ K0^t*2^t*δ^((t-σ)/2-t):=by
      have hRneg:r0^(-σ) ≤ Δ^(-σ):=Real.rpow_le_rpow_of_nonpos hΔ (by rw [hr0];simpa only [one_mul] using mul_le_mul_of_nonneg_right hK0 hΔ.le) (neg_nonpos.mpr hσ)
      have hRpow:r0^t=K0^t*Δ^t:=by rw [hr0,Real.mul_rpow (by linarith) hΔ.le]
      rw [one_div,Real.inv_rpow hr0pos.le,←Real.rpow_neg hr0pos.le,Real.div_rpow hr0pos.le hδ.le,hRpow]
      have H1:r0^(-σ)*Δ^t ≤ δ^(-σ/2)*(2^t*δ^(t/2)):=mul_le_mul (hRneg.trans hDmσ) hDT (Real.rpow_nonneg hΔ.le _) (Real.rpow_nonneg hδ.le _)
      calc
        _=K0^t*(r0^(-σ)*Δ^t)*(δ^t)⁻¹:=by ring
        _ ≤ K0^t*(δ^(-σ/2)*(2^t*δ^(t/2)))*(δ^t)⁻¹:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H1 (Real.rpow_nonneg (by linarith) _)) (inv_nonneg.mpr (Real.rpow_nonneg hδ.le _))
        _=_:=by rw [←Real.rpow_neg hδ.le,show K0^t*(δ^(-σ/2)*(2^t*δ^(t/2)))*δ^(-t)=K0^t*2^t*(δ^(-σ/2)*δ^(t/2)*δ^(-t)) by ring,←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;unfold δ;ring
    have H1:M*(projectionCoverCount δ ((referenceSlab Q' θ0 Δ u).image (coordinateProjection θ)):ℝ) ≤ stickySlabCoeff k m t*δ^((σ+t)/(-2)-b):=by
      refine H.trans ?_
      calc
        _=stickyGlobalCoeff k m*stickyMicroCoeff k m*C*((1/r0)^σ*(r0/δ)^t):=by unfold stickyGlobalCoeff stickyMicroCoeff;ring
        _ ≤ stickyGlobalCoeff k m*stickyMicroCoeff k m*C*(K0^t*2^t*δ^((t-σ)/2-t)):=mul_le_mul_of_nonneg_left hB (by unfold stickyGlobalCoeff stickyMicroCoeff stickyLocalC stickyWindowK stickyWindowL;positivity)
        _=_:=by
          unfold stickySlabCoeff C K0
          rw [show stickyGlobalCoeff k m*stickyMicroCoeff k m*δ^(-b)*(stickyWindowK m^t*2^t*δ^((t-σ)/2-t))=
            stickyGlobalCoeff k m*stickyMicroCoeff k m*stickyWindowK m^t*2^t*(δ^(-b)*δ^((t-σ)/2-t)) by ring]
          unfold δ
          rw [←Real.rpow_add hδ]
          congr 2 <;> ring
    apply (mul_le_mul_left hM).mp
    refine H1.trans ?_
    calc
      _ ≤ K*δ^((σ+t)/(-2)-b):=mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg hδ.le _)
      _=M*(K*δ^((σ-t)/2-ζ-b)):=by unfold M;rw [show δ^(ζ-σ)*(K*δ^((σ-t)/2-ζ-b))=K*(δ^(ζ-σ)*δ^((σ-t)/2-ζ-b)) by ring,←Real.rpow_add hδ];congr 2 <;> (try unfold δ) <;> ring
  refine ⟨?_,?_,?_,?_,?_,fun i hi=> hSlab (Q i) (center i) (hθ i hi) (hRel i hi) (hGood i hi),?_,?_⟩
  · have H:=rect_code_count P0 θ0 hθ0 hs hsΔ
    calc
      _ ≤ (projectionCoverCount s P0:ℝ)*((2*m+5:ℕ):ℝ)^k:=by exact_mod_cast H
      _ ≤ C*(1/s)^t*((2*m+5:ℕ):ℝ)^k:=mul_le_mul_of_nonneg_right hNcoarse (by positivity)
      _ ≤ C*((2:ℝ)^t*δ^(-t/2))*((2*m+5:ℕ):ℝ)^k:=by rw [one_div,Real.inv_rpow hs.le,←Real.rpow_neg hs.le];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsT hC) (by positivity)
      _=stickyRectCoeff k m t*δ^(-t/2-b):=by unfold stickyRectCoeff C;rw [show δ^(-b)*(2^t*δ^(-t/2))*((2*m+5:ℕ):ℝ)^k=(((2*m+5:ℕ):ℝ)^k*2^t)*(δ^(-b)*δ^(-t/2)) by ring,←Real.rpow_add hδ];congr 1;unfold δ;ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hδ.le _)
  · have H:=global_high_sparse_projection P P0 μ θ0 hθ0 hδ (dyScale_le_one j) hReg hBox (fun p hp=> (hGood0 p hp).2.1)
    apply (mul_le_mul_left hM).mp
    calc
      _ ≤ stickyGlobalCoeff k m*C*δ^(-t):=by rw [Real.rpow_neg hδ.le,←Real.inv_rpow hδ.le];exact H
      _ ≤ K*(δ^(-b)*δ^(-t)):=by unfold C;rw [mul_assoc];exact mul_le_mul_of_nonneg_right hKG (by positivity)
      _=M*(K*δ^(σ-ζ-t-b)):=by unfold M;rw [←Real.rpow_add hδ,show δ^(ζ-σ)*(K*δ^(σ-ζ-t-b))=K*(δ^(ζ-σ)*δ^(σ-ζ-t-b)) by ring,←Real.rpow_add hδ];congr 2 <;> (try unfold δ) <;> ring
  · intro v
    have H:=micro_cell_mass_bound P P0 μ θ0 hθ0 hδ hδs hC (mul_nonneg (by unfold stickyLocalC stickyWindowK stickyWindowL;positivity) (Real.rpow_nonneg (div_nonneg hs.le hδ.le) _)) hReg hP0 h0 v
    calc
      _ ≤ stickyMicroCoeff k m*(s/δ)^σ*C^2*δ^t:=by unfold stickyMicroCoeff;convert H using 1  <;>  ring
      _ ≤ stickyMicroCoeff k m*δ^(-σ/2)*C^2*δ^t:=by rw [hInvRat,Real.inv_rpow hΔ.le,←Real.rpow_neg hΔ.le];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDmσ (by unfold stickyMicroCoeff stickyLocalC stickyWindowK stickyWindowL;positivity)) (sq_nonneg _)) (Real.rpow_nonneg hδ.le _)
      _=stickyMicroCoeff k m*δ^(t-σ/2-2*b):=by unfold C;rw [←Real.rpow_mul_natCast hδ.le];push_cast;rw [show stickyMicroCoeff k m*δ^(-σ/2)*δ^(-b*2)*δ^t=stickyMicroCoeff k m*(δ^(-σ/2)*(δ^(-b*2)*δ^t)) by ring];unfold δ;rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 2 <;> ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg hδ.le _)
  · intro v
    have H:=rect_cell_mass_bound P P0 μ θ0 hθ0 hδ hδs hsΔ hC hReg hP0 v
    calc
      _ ≤ C*((m:ℝ)+2)^t*Δ^t:=by rw [Real.mul_rpow (by positivity) hΔ.le,←mul_assoc] at H;exact H
      _ ≤ C*((m:ℝ)+2)^t*(2^t*δ^(t/2)):=mul_le_mul_of_nonneg_left hDT (by positivity)
      _=stickyCoarseCoeff m t*δ^(t/2-b):=by unfold stickyCoarseCoeff C;rw [show δ^(-b)*((m:ℝ)+2)^t*(2^t*δ^(t/2))=(((m:ℝ)+2)^t*2^t)*(δ^(-b)*δ^(t/2)) by ring,←Real.rpow_add hδ];congr 1;unfold δ;ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hKB (Real.rpow_nonneg hδ.le _)
  · exact hSlab P0 θ0 hθ0 (fun a=> by unfold relativeDirection affineGridMap;simp [neg_smul]) hGood0
  · intro u H hH
    let Y:=stickyYSet H s u
    have hYg:=stickyY_grid H s u
    have hYw:=stickyY_witness P0 θ0 Δ s u H hH
    have hYbox:=stickyY_box P0 hUnit0 θ0 Δ s hs u H hH
    have H1:=vertical_codes_from_low P P0 θ0 hBox hP0 n l hnl hDs u Y hYg hYw Y (fun _ hx=> hx) 1 1 (stickyLocalC m*(1/Δ)^σ) (by norm_num)
      (mul_nonneg (by unfold stickyLocalC stickyWindowK stickyWindowL;positivity) (Real.rpow_nonneg (one_div_nonneg.mpr hΔ.le) _)) (Or.inl le_rfl)
      (fun y hy z hz=> by
        apply (dist_pi_le_iff (by norm_num:0 ≤ (2:ℝ)*1)).mpr
        intro a
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [(hYbox y hy a).1,(hYbox z hz a).2],by linarith [(hYbox y hy a).2,(hYbox z hz a).1]⟩)
      (fun p hp=> by
        have H:=low_local_of_good P θ0 p (hP0 hp) j n 0 η σ (hGood0 p hp).2.2 (hnl.trans hlj) (Nat.zero_le n)
          (by simpa only [show dyScale 0=1 by norm_num [dyScale],div_one] using hΔη)
        simpa only [show dyScale 0=1 by norm_num [dyScale]] using H)
    calc
      _ ≤ (7:ℝ)^m*(stickyLocalC m*(1/Δ)^σ):=H1
      _ ≤ stickyYmaxCoeff m*δ^(-σ/2):=by unfold stickyYmaxCoeff;rw [one_div,Real.inv_rpow hΔ.le,←Real.rpow_neg hΔ.le,←mul_assoc];exact mul_le_mul_of_nonneg_left hDmσ (by unfold stickyLocalC stickyWindowK stickyWindowL;positivity)
      _ ≤ _:=mul_le_mul_of_nonneg_right hKY (Real.rpow_nonneg hδ.le _)
  · intro u H hH x r hr
    let Y:=stickyYSet H s u
    have H1:=vertical_codes_frostman_numerator P P0 θ0 hBox hP0 j n l hnl hlj hDs η σ hη hσ hσm hΔη
      (fun p hp=> (hGood0 p hp).2.2) u Y (stickyY_grid H s u) (stickyY_witness P0 θ0 Δ s u H hH) x r hr
    have hP:(r/s)^σ ≤ r^σ*((2:ℝ)^m*δ^(-σ/2)):=by
      rw [Real.div_rpow (hs.trans_le hr).le hs.le,div_eq_mul_inv,←Real.rpow_neg hs.le]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hs.trans_le hr).le _)
      exact hsσ.trans (mul_le_mul_of_nonneg_right (by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hσm) (Real.rpow_nonneg hδ.le _))
    calc
      _ ≤ verticalFrostConstant m*(r/s)^σ*δ^(-η*(m:ℝ)):=H1
      _ ≤ verticalFrostConstant m*(r^σ*(2^m*δ^(-σ/2)))*δ^(-η*(m:ℝ)):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by unfold verticalFrostConstant stickyLocalC stickyWindowK stickyWindowL;positivity)) (Real.rpow_nonneg hδ.le _)
      _=stickyYnumCoeff m*δ^(-σ/2-η*(m:ℝ))*r^σ:=by unfold stickyYnumCoeff;rw [show verticalFrostConstant m*(r^σ*(2^m*δ^(-σ/2)))*δ^(-η*(m:ℝ))=(verticalFrostConstant m*2^m)*(δ^(-σ/2)*δ^(-η*(m:ℝ)))*r^σ by ring,←Real.rpow_add hδ];unfold δ;congr 2 <;> ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKYF (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (hs.trans_le hr).le _)

end
end R339.CSWZ
