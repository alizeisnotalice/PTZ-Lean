import R157.ActualIntegerTorus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
namespace R157
open Set Filter Real Finset MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}
abbrev TorusChart (d:ℕ):=ℤ×Torus d
def torusChartVolume (d:ℕ):Measure (TorusChart d):=Measure.count.prod (torusVol d)
abbrev TorusChartL2 (d:ℕ):=Lp ℂ 2 (torusChartVolume d)
abbrev TorusChartIndex (d:ℕ):=ℤ×ZVec d
abbrev TorusScalarL2 (d:ℕ):=Lp ℂ 2 (torusVol d)
def scalarTorusBasis (d:ℕ):HilbertBasis (ZVec d) ℂ (TorusScalarL2 d):=mFourierBasis (d:=Fin d)
lemma scalarTorusBasis_ae (k:ZVec d):scalarTorusBasis d k=ᵐ[torusVol d] mFourier k:=by
  change mFourierBasis k=ᵐ[torusVol d] mFourier k
  rw [coe_mFourierBasis]
  exact coeFn_mFourierLp 2 k

def torusChartAtomFun (d:ℕ)(k:TorusChartIndex d)(z:TorusChart d):ℂ:=
  if z.1=k.1 then mFourier k.2 (z.2) else 0
lemma torusChartAtomFun_measurable (d:ℕ)(k:TorusChartIndex d):Measurable (torusChartAtomFun d k):=
  Measurable.ite (measurable_fst (measurableSet_singleton _))
    ((mFourier _).continuous.measurable.comp measurable_snd) measurable_const
lemma torusChartAtomFun_memLp (d:ℕ)(k:TorusChartIndex d):MemLp (torusChartAtomFun d k) 2 (torusChartVolume d):=by
  have hMe:=torusChartAtomFun_measurable d k
  rw [memLp_two_iff_integrable_sq_norm hMe.aestronglyMeasurable]
  have he:(fun z:TorusChart d=>‖torusChartAtomFun d k z‖^2)=(Prod.fst ⁻¹' {k.1}).indicator (fun _=>1):=by
    funext z
    by_cases h:z.1=k.1
    · simp [torusChartAtomFun,h,Set.indicator_of_mem,mFourier,fourier_apply,norm_prod,Circle.norm_coe]
    · simp [torusChartAtomFun,h,Set.indicator_of_notMem]
  rw [he,integrable_indicator_iff (measurable_fst (measurableSet_singleton _))]
  apply integrableOn_const
  · have H:Prod.fst ⁻¹' ({k.1}:Set ℤ) = {k.1} ×ˢ (Set.univ:Set (Torus d)):=by ext z;simp
    rw [H,torusChartVolume,Measure.prod_prod,Measure.count_singleton,measure_univ,mul_one]
    exact ENNReal.one_ne_top
  · exact ENNReal.one_ne_top
def torusChartAtom (d:ℕ)(k:TorusChartIndex d):TorusChartL2 d:=(torusChartAtomFun_memLp d k).toLp _
lemma torusChartAtom_ae (d:ℕ)(k:TorusChartIndex d):torusChartAtom d k=ᵐ[torusChartVolume d] torusChartAtomFun d k:=
  (torusChartAtomFun_memLp d k).coeFn_toLp

lemma torusChart_slice_ae_memLp (d:ℕ)(f:TorusChartL2 d) (j:ℤ):
    MemLp (fun w:Torus d=>f (j,w)) 2 (torusVol d):=by
  have hf:=Lp.memLp f
  have hI:Integrable (fun z:TorusChart d=>‖f z‖^2) (torusChartVolume d):=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hEach:∀j:ℤ,Integrable (fun w:Torus d=>‖f (j,w)‖^2) (torusVol d):=
    Measure.ae_count_iff.mp hI.prod_right_ae
  have hMe:∀j:ℤ,AEStronglyMeasurable (fun w:Torus d=>f (j,w)) (torusVol d):=
    Measure.ae_count_iff.mp hf.aestronglyMeasurable.prodMk_left
  exact (memLp_two_iff_integrable_sq_norm (hMe j)).2 (hEach j)
def torusChartSlice (d:ℕ)(f:TorusChartL2 d)(j:ℤ):TorusScalarL2 d:=(torusChart_slice_ae_memLp d f j).toLp _

/-- Exact inner product against one chart basis vector reduces to
the actual physical tile Hilbert basis at its scale. -/
lemma torusChartAtom_inner (d:ℕ)(k:TorusChartIndex d)(f:TorusChartL2 d):
    ⟪torusChartAtom d k,f⟫_ℂ=⟪scalarTorusBasis d k.2,torusChartSlice d f k.1⟫_ℂ:=by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  have hAe:(fun z:TorusChart d=>⟪torusChartAtom d k z,f z⟫_ℂ)=ᵐ[torusChartVolume d]
      fun z=>⟪torusChartAtomFun d k z,f z⟫_ℂ:=(torusChartAtom_ae d k).mono (fun x h=>by change inner ℂ (torusChartAtom d k x) (f x)=inner ℂ (torusChartAtomFun d k x) (f x);rw [h])
  have hI:Integrable (fun z:TorusChart d=>⟪torusChartAtomFun d k z,f z⟫_ℂ) (torusChartVolume d):=
    (MeasureTheory.L2.integrable_inner (torusChartAtom d k) f).congr hAe
  rw [integral_congr_ae hAe]
  have hProd:(∫ z:TorusChart d,⟪torusChartAtomFun d k z,f z⟫_ℂ ∂torusChartVolume d)=
      ∫ j:ℤ,∫ w:Torus d,⟪torusChartAtomFun d k (j,w),f (j,w)⟫_ℂ ∂torusVol d ∂Measure.count:=
    integral_prod (μ:=Measure.count) (ν:=torusVol d) _ hI
  rw [hProd]
  have hEq:(fun j:ℤ=>∫ w:Torus d,⟪torusChartAtomFun d k (j,w),f (j,w)⟫_ℂ ∂torusVol d)=
      ({k.1}:Set ℤ).indicator (fun _=>∫ w:Torus d,⟪mFourier k.2 (w),f (k.1,w)⟫_ℂ ∂torusVol d):=by
    funext j
    by_cases hj:j=k.1
    · subst j;simp [torusChartAtomFun]
    · simp [torusChartAtomFun,hj,inner_zero_left]
  rw [hEq,integral_indicator (measurableSet_singleton _),setIntegral_const,Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  apply integral_congr_ae
  filter_upwards [scalarTorusBasis_ae k.2,(torusChart_slice_ae_memLp d f k.1).coeFn_toLp] with w hw hF
  change torusChartSlice d f k.1 w=f (k.1,w) at hF
  rw [hw,hF]
lemma torusChartSlice_atom (d:ℕ)(j:ℤ)(k:TorusChartIndex d):
    torusChartSlice d (torusChartAtom d k) j=if j=k.1 then scalarTorusBasis d k.2 else 0:=by
  have hAe:∀j:ℤ,(fun w:Torus d=>torusChartAtom d k (j,w)) =ᵐ[torusVol d] (fun w=>torusChartAtomFun d k (j,w)):=
    Measure.ae_count_iff.mp (Measure.ae_ae_eq_curry_of_prod (torusChartAtom_ae d k))
  apply Lp.ext
  by_cases hj:j=k.1
  · rw [if_pos hj]
    filter_upwards [(torusChart_slice_ae_memLp d (torusChartAtom d k) j).coeFn_toLp,hAe j,scalarTorusBasis_ae k.2] with w h1 h2 h3
    change torusChartSlice d (torusChartAtom d k) j w=_
    rw [torusChartSlice,h1,h2,h3,torusChartAtomFun,if_pos hj]
  · rw [if_neg hj]
    filter_upwards [(torusChart_slice_ae_memLp d (torusChartAtom d k) j).coeFn_toLp,hAe j,Lp.coeFn_zero (μ:=torusVol d) (p:=2) (E:=ℂ)] with w h1 h2 h3
    rw [torusChartSlice,h1,h2,h3,torusChartAtomFun,if_neg hj]
    rfl

theorem torusChartAtom_orthonormal (d:ℕ):Orthonormal ℂ (torusChartAtom d):=by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [torusChartAtom_inner,torusChartSlice_atom]
  by_cases hj:k.1=l.1
  · rw [if_pos hj]
    rw [orthonormal_iff_ite.mp (scalarTorusBasis d).orthonormal]
    simp only [Prod.ext_iff,hj,true_and]
  · rw [if_neg hj,inner_zero_right,if_neg (fun he=>hj (congrArg Prod.fst he))]
lemma torusChartAtom_complete (d:ℕ):
    (Submodule.span ℂ (Set.range (torusChartAtom d)))ᗮ=⊥:=by
  apply le_antisymm _ bot_le
  intro f hf
  have hAll:∀j:ℤ,torusChartSlice d f j=0:=by
    intro j
    apply (scalarTorusBasis d).repr.injective
    ext k
    rw [HilbertBasis.repr_apply_apply,map_zero,lp.coeFn_zero,Pi.zero_apply,←torusChartAtom_inner d (j,k)]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (Set.mem_range_self _))
  have hAE:∀j:ℤ,(fun w:Torus d=>f (j,w)) =ᵐ[torusVol d] 0:=by
    intro j
    have h:torusChartSlice d f j=ᵐ[torusVol d] fun w=>f (j,w):=(torusChart_slice_ae_memLp d f j).coeFn_toLp
    rw [hAll j] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 (torusVol d))
  change f=0
  apply Lp.ext
  let g:=(Lp.aestronglyMeasurable f).mk f
  have hMe:Measurable g:=(Lp.aestronglyMeasurable f).measurable_mk
  have hfg:f=ᵐ[torusChartVolume d] g:=(Lp.aestronglyMeasurable f).ae_eq_mk
  have H:∀j:ℤ,(fun w=>f (j,w))=ᵐ[torusVol d] (fun w=>g (j,w)):=
    Measure.ae_count_iff.mp (Measure.ae_ae_eq_curry_of_prod hfg)
  have hg0:∀j:ℤ,(fun w=>g (j,w))=ᵐ[torusVol d] 0:=fun j=>(H j).symm.trans (hAE j)
  have hg: g=ᵐ[torusChartVolume d] 0:=by
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hMe measurable_const)).2
      (Measure.ae_count_iff.mpr hg0)
  exact (hfg.trans hg).trans (Lp.coeFn_zero ℂ 2 (torusChartVolume d)).symm
def torusChartBasis (d:ℕ):HilbertBasis (TorusChartIndex d) ℂ (TorusChartL2 d):=
  HilbertBasis.mkOfOrthogonalEqBot (torusChartAtom_orthonormal d) (torusChartAtom_complete d)
end
end R157
