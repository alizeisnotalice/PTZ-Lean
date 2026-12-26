import R157.ActualFrequencyChart
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
namespace R157
open Set Filter Real Finset MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}{D:DilationData d}
abbrev WaveIndex (d:ℕ):=ℤ×ZVec d

def chartAtomFun (T:TileData D)(k:WaveIndex (d+1))(z:TileChart T):ℂ:=
  if z.1=k.1 then mFourier k.2 (tileTorus T z.2) else 0
lemma chartAtomFun_measurable (T:TileData D)(k:WaveIndex (d+1)):Measurable (chartAtomFun T k):=
  Measurable.ite (measurable_fst (measurableSet_singleton _))
    ((mFourier _).continuous.measurable.comp ((tileTorus_measurePreserving T).measurable.comp measurable_snd)) measurable_const
lemma chartAtomFun_memLp (T:TileData D)(k:WaveIndex (d+1)):MemLp (chartAtomFun T k) 2 (tileChartVolume T):=by
  have hMe:=chartAtomFun_measurable T k
  rw [memLp_two_iff_integrable_sq_norm hMe.aestronglyMeasurable]
  have he:(fun z:TileChart T=>‖chartAtomFun T k z‖^2)=(Prod.fst ⁻¹' {k.1}).indicator (fun _=>1):=by
    funext z
    by_cases h:z.1=k.1
    · simp [chartAtomFun,h,Set.indicator_of_mem,mFourier,fourier_apply,norm_prod,Circle.norm_coe]
    · simp [chartAtomFun,h,Set.indicator_of_notMem]
  rw [he,integrable_indicator_iff (measurable_fst (measurableSet_singleton _))]
  apply integrableOn_const
  · have H:Prod.fst ⁻¹' ({k.1}:Set ℤ) = {k.1} ×ˢ (Set.univ:Set (TileFreq T)):=by ext z;simp
    rw [H,tileChartVolume,Measure.prod_prod,Measure.count_singleton,tileFreqVolume_univ,mul_one]
    exact ENNReal.one_ne_top
  · exact ENNReal.one_ne_top
def chartAtom (T:TileData D)(k:WaveIndex (d+1)):ChartL2 T:=(chartAtomFun_memLp T k).toLp _
lemma chartAtom_ae (T:TileData D)(k:WaveIndex (d+1)):chartAtom T k=ᵐ[tileChartVolume T] chartAtomFun T k:=
  (chartAtomFun_memLp T k).coeFn_toLp

lemma chart_slice_ae_memLp (T:TileData D)(f:ChartL2 T) (j:ℤ):
    MemLp (fun w:TileFreq T=>f (j,w)) 2 (tileFreqVolume T):=by
  have hf:=Lp.memLp f
  have hI:Integrable (fun z:TileChart T=>‖f z‖^2) (tileChartVolume T):=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hEach:∀j:ℤ,Integrable (fun w:TileFreq T=>‖f (j,w)‖^2) (tileFreqVolume T):=
    Measure.ae_count_iff.mp hI.prod_right_ae
  have hMe:∀j:ℤ,AEStronglyMeasurable (fun w:TileFreq T=>f (j,w)) (tileFreqVolume T):=
    Measure.ae_count_iff.mp hf.aestronglyMeasurable.prodMk_left
  exact (memLp_two_iff_integrable_sq_norm (hMe j)).2 (hEach j)
def chartSlice (T:TileData D)(f:ChartL2 T)(j:ℤ):TileL2 T:=(chart_slice_ae_memLp T f j).toLp _

/-- Exact inner product against one chart basis vector reduces to
the actual physical tile Hilbert basis at its scale. -/
lemma chartAtom_inner (T:TileData D)(k:WaveIndex (d+1))(f:ChartL2 T):
    ⟪chartAtom T k,f⟫_ℂ=⟪tileFourierBasis T k.2,chartSlice T f k.1⟫_ℂ:=by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  have hAe:(fun z:TileChart T=>⟪chartAtom T k z,f z⟫_ℂ)=ᵐ[tileChartVolume T]
      fun z=>⟪chartAtomFun T k z,f z⟫_ℂ:=(chartAtom_ae T k).mono (fun x h=>by change inner ℂ (chartAtom T k x) (f x)=inner ℂ (chartAtomFun T k x) (f x);rw [h])
  have hI:Integrable (fun z:TileChart T=>⟪chartAtomFun T k z,f z⟫_ℂ) (tileChartVolume T):=
    (MeasureTheory.L2.integrable_inner (chartAtom T k) f).congr hAe
  rw [integral_congr_ae hAe]
  have hProd:(∫ z:TileChart T,⟪chartAtomFun T k z,f z⟫_ℂ ∂tileChartVolume T)=
      ∫ j:ℤ,∫ w:TileFreq T,⟪chartAtomFun T k (j,w),f (j,w)⟫_ℂ ∂tileFreqVolume T ∂Measure.count:=
    integral_prod (μ:=Measure.count) (ν:=tileFreqVolume T) _ hI
  rw [hProd]
  have hEq:(fun j:ℤ=>∫ w:TileFreq T,⟪chartAtomFun T k (j,w),f (j,w)⟫_ℂ ∂tileFreqVolume T)=
      ({k.1}:Set ℤ).indicator (fun _=>∫ w:TileFreq T,⟪mFourier k.2 (tileTorus T w),f (k.1,w)⟫_ℂ ∂tileFreqVolume T):=by
    funext j
    by_cases hj:j=k.1
    · subst j;simp [chartAtomFun]
    · simp [chartAtomFun,hj,inner_zero_left]
  rw [hEq,integral_indicator (measurableSet_singleton _),setIntegral_const,Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  apply integral_congr_ae
  filter_upwards [tileFourierBasis_ae T k.2,(chart_slice_ae_memLp T f k.1).coeFn_toLp] with w hw hF
  change chartSlice T f k.1 w=f (k.1,w) at hF
  rw [hw,hF]
  rfl
lemma chartSlice_atom (T:TileData D)(j:ℤ)(k:WaveIndex (d+1)):
    chartSlice T (chartAtom T k) j=if j=k.1 then tileFourierBasis T k.2 else 0:=by
  have hAe:∀j:ℤ,(fun w:TileFreq T=>chartAtom T k (j,w)) =ᵐ[tileFreqVolume T] (fun w=>chartAtomFun T k (j,w)):=
    Measure.ae_count_iff.mp (Measure.ae_ae_eq_curry_of_prod (chartAtom_ae T k))
  apply Lp.ext
  by_cases hj:j=k.1
  · rw [if_pos hj]
    filter_upwards [(chart_slice_ae_memLp T (chartAtom T k) j).coeFn_toLp,hAe j,tileFourierBasis_ae T k.2] with w h1 h2 h3
    change chartSlice T (chartAtom T k) j w=_
    rw [chartSlice,h1,h2,h3,chartAtomFun,if_pos hj]
    rfl
  · rw [if_neg hj]
    filter_upwards [(chart_slice_ae_memLp T (chartAtom T k) j).coeFn_toLp,hAe j,Lp.coeFn_zero (μ:=tileFreqVolume T) (p:=2) (E:=ℂ)] with w h1 h2 h3
    rw [chartSlice,h1,h2,h3,chartAtomFun,if_neg hj]
    rfl

theorem chartAtom_orthonormal (T:TileData D):Orthonormal ℂ (chartAtom T):=by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [chartAtom_inner,chartSlice_atom]
  by_cases hj:k.1=l.1
  · rw [if_pos hj]
    rw [orthonormal_iff_ite.mp (tileFourierBasis T).orthonormal]
    simp only [Prod.ext_iff,hj,true_and]
  · rw [if_neg hj,inner_zero_right,if_neg (fun he=>hj (congrArg Prod.fst he))]
lemma chartAtom_complete (T:TileData D):
    (Submodule.span ℂ (Set.range (chartAtom T)))ᗮ=⊥:=by
  apply le_antisymm _ bot_le
  intro f hf
  have hAll:∀j:ℤ,chartSlice T f j=0:=by
    intro j
    apply (tileFourierBasis T).repr.injective
    ext k
    rw [HilbertBasis.repr_apply_apply,map_zero,lp.coeFn_zero,Pi.zero_apply,←chartAtom_inner T (j,k)]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (Set.mem_range_self _))
  have hAE:∀j:ℤ,(fun w:TileFreq T=>f (j,w)) =ᵐ[tileFreqVolume T] 0:=by
    intro j
    have h:chartSlice T f j=ᵐ[tileFreqVolume T] fun w=>f (j,w):=(chart_slice_ae_memLp T f j).coeFn_toLp
    rw [hAll j] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 (tileFreqVolume T))
  change f=0
  apply Lp.ext
  let g:=(Lp.aestronglyMeasurable f).mk f
  have hMe:Measurable g:=(Lp.aestronglyMeasurable f).measurable_mk
  have hfg:f=ᵐ[tileChartVolume T] g:=(Lp.aestronglyMeasurable f).ae_eq_mk
  have H:∀j:ℤ,(fun w=>f (j,w))=ᵐ[tileFreqVolume T] (fun w=>g (j,w)):=
    Measure.ae_count_iff.mp (Measure.ae_ae_eq_curry_of_prod hfg)
  have hg0:∀j:ℤ,(fun w=>g (j,w))=ᵐ[tileFreqVolume T] 0:=fun j=>(H j).symm.trans (hAE j)
  have hg: g=ᵐ[tileChartVolume T] 0:=by
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hMe measurable_const)).2
      (Measure.ae_count_iff.mpr hg0)
  exact (hfg.trans hg).trans (Lp.coeFn_zero ℂ 2 (tileChartVolume T)).symm
def chartBasis (T:TileData D):HilbertBasis (WaveIndex (d+1)) ℂ (ChartL2 T):=
  HilbertBasis.mkOfOrthogonalEqBot (chartAtom_orthonormal T) (chartAtom_complete T)
end
end R157
