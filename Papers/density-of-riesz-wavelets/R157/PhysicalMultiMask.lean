import R157.ActualChartIntegerAff
namespace R157
open Set Filter MeasureTheory Function Finset UnitAddTorus
open scoped ENNReal Topology BigOperators InnerProductSpace lp
noncomputable section
set_option maxHeartbeats 1400000
variable {d m:ℕ}

/-- Literal source reference assumption: a true tuple of actual affine
orthonormal generators. The supplied reference Hilbert basis contains
exactly their actual normalized spatial affine atoms. -/
structure ReferenceMultiwavelet (A:Aut (d+1))(m:ℕ) where
  psi:Fin m→FreqL2 (d+1)
  basis:HilbertBasis (MultiIndex (d+1) m) ℂ (FreqL2 (d+1))
  atom:∀v:MultiIndex (d+1) m,basis v=actualSpatialAffine A v.1.1 v.1.2 (psi v.2)

variable {A:Aut (d+1)}
def referenceChart (R:ReferenceMultiwavelet A m):
    FreqL2 (d+1)≃ₗᵢ[ℂ]VectorTorusChart (d+1) m:=
  R.basis.repr.trans (vectorTorusChartBasis (d+1) m).repr.symm
lemma referenceChart_atom (R:ReferenceMultiwavelet A m)(v:MultiIndex (d+1) m):
    referenceChart R (R.basis v)=channelAtom (d+1) m v:=by
  change (vectorTorusChartBasis (d+1) m).repr.symm (R.basis.repr (R.basis v))=_
  rw [R.basis.repr_self,(vectorTorusChartBasis (d+1) m).repr_symm_single]
  simp only [vectorTorusChartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
lemma referenceChart_repr (R:ReferenceMultiwavelet A m)(f:FreqL2 (d+1)):
    (vectorTorusChartBasis (d+1) m).repr (referenceChart R f)=R.basis.repr f:=by
  change (vectorTorusChartBasis (d+1) m).repr ((vectorTorusChartBasis (d+1) m).repr.symm (R.basis.repr f))=_
  rw [LinearIsometryEquiv.apply_symm_apply]

def PositiveDetail (R:ReferenceMultiwavelet A m)(f:FreqL2 (d+1)):Prop:=
  ∀v:MultiIndex (d+1) m,v.1.1<0→R.basis.repr f v=0
def FinitePositiveDetail (R:ReferenceMultiwavelet A m)(l:ℕ)(f:FreqL2 (d+1)):Prop:=
  ∀v:MultiIndex (d+1) m,¬(0≤v.1.1∧v.1.1≤(l:ℤ))→R.basis.repr f v=0
lemma finitePositiveDetail_positive (R:ReferenceMultiwavelet A m){l:ℕ}{f:FreqL2 (d+1)}
    (hf:FinitePositiveDetail R l f):PositiveDetail R f:=by
  intro v hv
  exact hf v (fun H=>not_le_of_gt hv H.1)

/-- The actual physical affine action and the chart affine action
are intertwined on all positive-detail data, by the full Hilbert-basis
expansion and the actual integer affine group law. -/
theorem actual_physical_affine_chart_positive (R:ReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)
    (i:ℤ)(k:ZVec (d+1))(f:FreqL2 (d+1))(hf:PositiveDetail R f):
    referenceChart R (actualSpatialAffine A i k f)=chartIntegerAff M i k (referenceChart R f):=by
  let C:FreqL2 (d+1)→L[ℂ]VectorTorusChart (d+1) m:=(referenceChart R).toLinearIsometry.toContinuousLinearMap
  let U:FreqL2 (d+1)→L[ℂ]VectorTorusChart (d+1) m:=C.comp (actualSpatialAffine A i k).toLinearIsometry.toContinuousLinearMap
  let V:FreqL2 (d+1)→L[ℂ]VectorTorusChart (d+1) m:=(chartIntegerAff M i k).comp C
  have hU:HasSum (fun v=>R.basis.repr f v•U (R.basis v)) (U f):=by
    simpa only [map_smul] using (R.basis.hasSum_repr f).mapL U
  have hV:HasSum (fun v=>R.basis.repr f v•V (R.basis v)) (V f):=by
    simpa only [map_smul] using (R.basis.hasSum_repr f).mapL V
  have hEq:∀v:MultiIndex (d+1) m,R.basis.repr f v•U (R.basis v)=R.basis.repr f v•V (R.basis v):=by
    intro v
    by_cases hv:v.1.1<0
    · rw [hf v hv,zero_smul,zero_smul]
    · rcases v with ⟨⟨j,n⟩,α⟩
      have hj:0≤j:=le_of_not_gt hv
      have hjN:(j.toNat:ℤ)=j:=Int.toNat_of_nonneg hj
      change R.basis.repr f ((j,n),α)•referenceChart R (actualSpatialAffine A i k (R.basis ((j,n),α)))=
        R.basis.repr f ((j,n),α)•chartIntegerAff M i k (referenceChart R (R.basis ((j,n),α)))
      congr 1
      rw [←hjN]
      have hAtom:actualSpatialAffine A i k (R.basis (((j.toNat:ℤ),n),α))=
          R.basis ((i+(j.toNat:ℤ),((integerFreq M)^[j.toNat]) k+n),α):=by
        rw [R.atom (((j.toNat:ℤ),n),α),R.atom ((i+(j.toNat:ℤ),((integerFreq M)^[j.toNat]) k+n),α)]
        exact integer_affine_composition A M hA i j.toNat k n (R.psi α)
      rw [hAtom,referenceChart_atom,referenceChart_atom,chartIntegerAff_atom]
  have H:U f=V f:=hU.unique (hV.congr_fun hEq)
  exact H

def physicalMaskGenerator (R:ReferenceMultiwavelet A m)(P:TorusMaskData (d+1) m)(β:Fin m):FreqL2 (d+1):=
  (referenceChart R).symm (maskGeneratorChart P β)

/-- Actual physical generator from a finite mask tuple stays within
the same finite positive detail levels. -/
theorem physicalMaskGenerator_finite (R:ReferenceMultiwavelet A m)(P:TorusMaskData (d+1) m)(β:Fin m):
    FinitePositiveDetail R P.l (physicalMaskGenerator R P β):=by
  intro v hv
  have hC:referenceChart R (physicalMaskGenerator R P β)=maskGeneratorChart P β:=
    (referenceChart R).apply_symm_apply _
  rw [←referenceChart_repr R,hC,HilbertBasis.repr_apply_apply]
  simp only [vectorTorusChartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  change inner ℂ (channelAtom (d+1) m v) (maskGeneratorChart P β)=0
  rw [MeasureTheory.L2.inner_def]
  have hAe:(fun z=>inner ℂ (channelAtom (d+1) m v z) (maskGeneratorChart P β z))=ᵐ[torusChartVolume (d+1)] 0:=by
    filter_upwards [channelAtom_ae (d+1) m v,maskGeneratorChart_ae P β] with z h1 h2
    rw [h1,h2,torusChartAtomFun]
    by_cases hz:z.1=v.1.1
    · have hOut:¬(0≤z.1∧z.1≤(P.l:ℤ)):=by rw [hz];exact hv
      rw [if_neg hOut,inner_zero_right]
      rfl
    · rw [if_neg hz,zero_smul,inner_zero_left]
      rfl
  rw [integral_congr_ae hAe]
  change ∫ z:TorusChart (d+1), (0:ℂ) ∂torusChartVolume (d+1)=0
  exact integral_zero _ _

lemma actual_integer_mask_physical_atom (R:ReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)
    (P:TorusMaskData (d+1) m)(hIter:∀j k u,mFourier k ((P.τ^[j]) u)=mFourier ((integerFreq M)^[j] k) u)
    (v:MultiIndex (d+1) m):
    (referenceChart R).symm (actualFullMaskOp P (channelAtom (d+1) m v))=
      actualSpatialAffine A v.1.1 v.1.2 (physicalMaskGenerator R P v.2):=by
  let W:VectorTorusChart (d+1) m:=actualFullMaskOp P (channelAtom (d+1) m v)
  change (referenceChart R).symm W=_
  apply (referenceChart R).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    actual_physical_affine_chart_positive R M hA _ _ _
      (finitePositiveDetail_positive R (physicalMaskGenerator_finite R P v.2))]
  rw [physicalMaskGenerator,LinearIsometryEquiv.apply_symm_apply]
  exact (chartIntegerAff_mask_generator M P hIter _ _ _).symm

/-- Actual physical multiwavelet tuple Riesz synthesis definition on
the entire affine index set and Hilbert coefficient space. -/
def ActualRieszMultiwavelet (A:Aut (d+1))(g:Fin m→FreqL2 (d+1)):Prop:=
  ∃U:ℓ²(MultiIndex (d+1) m,ℂ)≃L[ℂ]FreqL2 (d+1),
    ∀v:MultiIndex (d+1) m,U (lp.single 2 v 1)=actualSpatialAffine A v.1.1 v.1.2 (g v.2)

/-- True invertibility of the actual mask operator yields a genuine
physical Riesz affine tuple, not merely a fiber model. -/
theorem actual_physical_mask_riesz (R:ReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)
    (P:TorusMaskData (d+1) m)(hIter:∀j k u,mFourier k ((P.τ^[j]) u)=mFourier ((integerFreq M)^[j] k) u)
    (hUnit:IsUnit (actualFullMaskOp P)):
    ActualRieszMultiwavelet A (physicalMaskGenerator R P):=by
  let F:VectorTorusChart (d+1) m→L[ℂ]VectorTorusChart (d+1) m:=actualFullMaskOp P
  have hF:IsUnit F:=hUnit
  obtain ⟨G,hG⟩:=hF
  let J:VectorTorusChart (d+1) m→L[ℂ]VectorTorusChart (d+1) m:=↑G⁻¹
  have hLeft:∀x:VectorTorusChart (d+1) m,J (F x)=x:=by
    intro x
    change (↑G⁻¹:VectorTorusChart (d+1) m→L[ℂ]VectorTorusChart (d+1) m) (F x)=x
    rw [←hG,←ContinuousLinearMap.mul_apply,Units.inv_mul]
    rfl
  have hRight:∀x:VectorTorusChart (d+1) m,F (J x)=x:=by
    intro x
    change F ((↑G⁻¹:VectorTorusChart (d+1) m→L[ℂ]VectorTorusChart (d+1) m) x)=x
    rw [←hG,←ContinuousLinearMap.mul_apply,Units.mul_inv]
    rfl
  let e:VectorTorusChart (d+1) m≃L[ℂ]VectorTorusChart (d+1) m:=
    ContinuousLinearEquiv.equivOfInverse F J hLeft hRight
  refine ⟨(vectorTorusChartBasis (d+1) m).repr.symm.toContinuousLinearEquiv.trans
    (e.trans (referenceChart R).symm.toContinuousLinearEquiv),?_⟩
  intro v
  change (referenceChart R).symm (F ((vectorTorusChartBasis (d+1) m).repr.symm (lp.single 2 v 1)))=_
  rw [(vectorTorusChartBasis (d+1) m).repr_symm_single]
  simp only [vectorTorusChartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact actual_integer_mask_physical_atom R M hA P hIter v
end
end R157
