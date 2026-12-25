import R366.GaussianZakActual
import R366.ZakTorusRange
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal Interval ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance criticalUnitMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance criticalUnitHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance criticalUnitProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def torusTranslate (ζ:Torus2):TorusL2→ₗᵢ[ℂ] TorusL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z=>z+ζ) (measurePreserving_add_right volume ζ)
lemma torusTranslate_ae (ζ:Torus2)(f:TorusL2):torusTranslate ζ f=ᵐ[volume] fun z=>f (z+ζ) :=
  Lp.coeFn_compMeasurePreserving _ _
lemma torusTranslate_cancel (ζ:Torus2)(f:TorusL2):
    torusTranslate ζ (torusTranslate (-ζ) f)=f := by
  apply Lp.ext
  filter_upwards [torusTranslate_ae ζ (torusTranslate (-ζ) f),
    (measurePreserving_add_right volume ζ).quasiMeasurePreserving.ae (torusTranslate_ae (-ζ) f)] with z hz h2
  rw [hz]
  change torusTranslate (-ζ) f (z+ζ)=f z
  exact h2.trans (by simp)
def torusTranslateIso (ζ:Torus2):TorusL2≃ₗᵢ[ℂ] TorusL2 :=
  LinearIsometryEquiv.ofSurjective (torusTranslate ζ) (fun f=>⟨torusTranslate (-ζ) f,torusTranslate_cancel ζ f⟩)

def halfTorus:Torus2:=fun _=>((1/2:ℝ):UnitAddCircle)
def centeredZak:SignalL2≃ₗᵢ[ℂ] TorusL2:=actualZak.trans (torusTranslateIso halfTorus)
lemma centeredZak_ae (f:SignalL2):centeredZak f=ᵐ[volume] fun z=>actualZak f (z+halfTorus):=
  torusTranslate_ae _ _

lemma shifted_rep (u:UnitAddCircle):intRep 0 (u+((1/2:ℝ):UnitAddCircle))=centerRep u+1/2:=by
  have hR: centerRep u∈Ioc (-1/2) (-1/2+1):=(AddCircle.equivIoc 1 (-1/2) u).property
  have H:centerRep u+1/2∈Ioc (0:ℝ) (0+1):=⟨by linarith [hR.1],by linarith [hR.2]⟩
  have hQ:((centerRep u+1/2:ℝ):UnitAddCircle)=u+((1/2:ℝ):UnitAddCircle):=by rw [AddCircle.coe_add,centerRep_coe]
  exact (congrArg (intRep 0) hQ).symm.trans (intRep_ofReal H)

lemma unshiftedZak_shift (C γ:ℂ)(z:Torus2):
    unshiftedGaussianZak C γ (z+halfTorus)=gaussianZakC C γ (zakSquareRep z) := by
  unfold unshiftedGaussianZak gaussianZakC zakSquareRep
  simp only [Pi.add_apply,halfTorus,shifted_rep,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,mul_zero,zero_mul,mul_one,sub_zero,zero_sub,add_zero,zero_add,neg_zero]

lemma mFourier_add_arg {i:Fin 2→ℤ}(z w:Torus2):
    UnitAddTorus.mFourier i (z+w)=UnitAddTorus.mFourier i z*UnitAddTorus.mFourier i w := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

def actualGaborSample (C:ℂ){γ:ℂ}(hγ:0<γ.re)(f:SignalL2)(k:Z2):ℂ :=
  inner ℂ (gaborAtom C hγ (-k.2) k.1) f

theorem centeredZak_atom_ae (C:ℂ){γ:ℂ}(hγ:0<γ.re)(k:Z2):
    centeredZak (gaborAtom C hγ (-k.2) k.1)=ᵐ[volume] fun z:Torus2=>
      UnitAddTorus.mFourier (z2Fin k) z*UnitAddTorus.mFourier (z2Fin k) halfTorus*
        gaussianZakC C γ (zakSquareRep z) := by
  have H:=actualZak_gaborAtom_ae C hγ (-k.2) k.1
  filter_upwards [centeredZak_ae (gaborAtom C hγ (-k.2) k.1),
    (measurePreserving_add_right volume halfTorus).quasiMeasurePreserving.ae H] with z hz hA
  rw [hz]
  change actualZak (gaborAtom C hγ (-k.2) k.1) (z+halfTorus)=_
  rw [hA]
  simp only [neg_neg]
  change UnitAddTorus.mFourier (z2Fin k) (z+halfTorus)*unshiftedGaussianZak C γ (z+halfTorus)=_
  rw [mFourier_add_arg,unshiftedZak_shift]

theorem actualGabor_centered_integral (C:ℂ){γ:ℂ}(hγ:0<γ.re)(f:SignalL2)(k:Z2):
    actualGaborSample C hγ f k=
      conj (UnitAddTorus.mFourier (z2Fin k) halfTorus)*
      (∫ z:Torus2, UnitAddTorus.mFourier (-z2Fin k) z*(torusZakWindow C γ z*centeredZak f z)) := by
  unfold actualGaborSample
  rw [←centeredZak.inner_map_map,MeasureTheory.L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [centeredZak_atom_ae C hγ k] with z hz
  rw [hz,RCLike.inner_apply]
  simp only [map_mul,←UnitAddTorus.mFourier_neg,torusZakWindow]
  ring

lemma actualGabor_sample_norm (C:ℂ){γ:ℂ}(hγ:0<γ.re)(f:SignalL2)(k:Z2):
    ‖actualGaborSample C hγ f k‖=
      ‖∫ z:Torus2, UnitAddTorus.mFourier (-z2Fin k) z*(torusZakWindow C γ z*centeredZak f z)‖ := by
  rw [actualGabor_centered_integral,norm_mul,Complex.norm_conj,mFourier_z2_norm,one_mul]

/-- Critical-density uniqueness classification at the actual integer
lattice, for every genuinely chirped complex Gaussian window. -/
theorem critical_integer_chirped_gaussian {C γ:ℂ}(hC:C≠0)(hγ:0<γ.re):
    IsClosed (uniquenessSet (actualGaborSample C hγ)) ∧
    IsNowhereDense (uniquenessSet (actualGaborSample C hγ)) ∧
    (0:SignalL2)∈uniquenessSet (actualGaborSample C hγ) ∧
    (∃ f:SignalL2,f≠0 ∧ f∈uniquenessSet (actualGaborSample C hγ)) ∧
    ∀ f:SignalL2,f∈uniquenessSet (actualGaborSample C hγ)↔∃ j,DominantAt (actualGaborSample C hγ f) j := by
  obtain ⟨T,hT,RT⟩:=actual_critical_torus_range hC hγ
  let S:SignalL2→L[ℂ] SampleLp:=T.comp centeredZak.toLinearIsometry.toContinuousLinearMap
  have hR:CriticalSampleRange S:=by
    refine ⟨RT.injective.comp centeredZak.injective,fun f=>RT.boundary _,?_⟩
    intro F δ ho hs
    obtain ⟨u,hu⟩:=RT.realize F δ ho hs
    obtain ⟨f,hf⟩:=centeredZak.surjective u
    exact ⟨f,fun k=>by change T (centeredZak f) k=δ k;rw [hf];exact hu k⟩
  have hm:∀ f k,‖S f k‖=‖actualGaborSample C hγ f k‖:=by
    intro f k
    change ‖T (centeredZak f) k‖=_
    rw [hT,actualGabor_sample_norm]
  have hEq:uniquenessSet (fun f k=>S f k)=uniquenessSet (actualGaborSample C hγ):=by
    ext f
    constructor <;> intro H g hg <;> apply H g <;> intro k
    · rw [hm,hm];exact hg k
    · rw [←hm,←hm];exact hg k
  obtain ⟨hc,hn,h0,hnz,hD⟩:=criticalRange_classification hR
  rw [hEq] at hc hn h0 hnz hD
  exact ⟨hc,hn,h0,hnz,fun f=>(hD f).trans (by
    constructor <;> rintro ⟨j,hj⟩ <;> refine ⟨j,?_⟩
    · exact (norm_dominant_transfer (hm f)).mp hj
    · exact (norm_dominant_transfer (hm f)).mpr hj)⟩

end
end R366
