import R157.ActualFrequencyCuts
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
namespace R157
open Set Filter MeasureTheory Real FourierTransform SchwartzMap
open scoped ENNReal Topology BigOperators ComplexConjugate FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ}

lemma deletedFrequency_reflect {D:DilationData d}(T:TileData D){x:X (d+1)}
    (hx:x∈deletedFrequency T):-x∈deletedFrequency T:=by
  rcases hx with h|h
  · obtain ⟨q,w,hw,he⟩:=Set.mem_iUnion.mp h
    apply Or.inl
    exact Set.mem_iUnion.mpr ⟨q,-w,waveletTile_neg T hw,by rw [map_neg,he]⟩
  · obtain ⟨w,hw,hEq⟩:=h
    have hg:=tile_freq_good T (Or.inl hw)
    have hRg:=goodFreq_residue D.B hg
    have hR:residue x∈openCube (d+1):=hEq ▸ hRg.2
    have hW:residue w∈openCube (d+1):=hRg.2
    apply Or.inr
    refine ⟨-w,lowTile_neg T hw,?_⟩
    rw [residue_neg_of_interior x (fun i=>(hR i).1),residue_neg_of_interior w (fun i=>(hW i).1),hEq]
lemma deletedFrequency_neg_iff {D:DilationData d}(T:TileData D)(x:X (d+1)):
    -x∈deletedFrequency T↔x∈deletedFrequency T:=by
  exact ⟨fun h=>by simpa only [neg_neg] using deletedFrequency_reflect T h,deletedFrequency_reflect T⟩

def ConjugateSymmetric (f:X (d+1)→ℂ):Prop:=∀x,f (-x)=conj (f x)
lemma editFrequency_symmetric {D:DilationData d}(T:TileData D){f:X (d+1)→ℂ}(hf:ConjugateSymmetric f):
    ConjugateSymmetric (editFrequency T f):=by
  intro x
  by_cases h:x∈deletedFrequency T
  · rw [editFrequency_zero T f h,editFrequency_zero T f (deletedFrequency_reflect T h),map_zero]
  · have hneg:-x∉deletedFrequency T:=fun h'=>h ((deletedFrequency_neg_iff T x).1 h')
    rw [editFrequency,Set.indicator_of_mem (show -x∈(deletedFrequency T)ᶜ from hneg),
      Set.indicator_of_mem (show x∈(deletedFrequency T)ᶜ from h),hf]
lemma waveletReference_symmetric {D:DilationData d}(T:TileData D):ConjugateSymmetric (waveletReference T):=by
  intro x
  by_cases h:x∈waveletTile T
  · simp [waveletReference,h,waveletTile_neg T h]
  · have hneg:-x∉waveletTile T:=fun h'=>h (by simpa only [neg_neg] using waveletTile_neg T h')
    simp [waveletReference,h,hneg]
lemma boundedFreqTrunc_symmetric {f:X (d+1)→ℂ}(hf:ConjugateSymmetric f)(n:ℕ):
    ConjugateSymmetric (boundedFreqTrunc f n):=by
  intro x
  have he:-x∈truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}↔x∈truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}:=by
    simp [truncAnnulus,hf x,Complex.norm_conj]
  by_cases h:x∈truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}
  · simp [boundedFreqTrunc,Set.indicator_of_mem h,Set.indicator_of_mem (he.2 h),hf x]
  · simp [boundedFreqTrunc,Set.indicator_of_notMem h,Set.indicator_of_notMem (fun H=>h (he.1 H))]

/-- Real-valuedness of an actual L² class, and Fourier conjugate
symmetry, formulated in genuine real-linear maps on L². -/
def conjugationLp : FreqL2 (d+1)→L[ℝ]FreqL2 (d+1):=
  (Complex.conjLIE.toContinuousLinearMap).compLpL (p:=2) (μ:=(volume:Measure (X (d+1))))
lemma conjugationLp_ae (f:FreqL2 (d+1)):conjugationLp f=ᵐ[volume] fun x=>conj (f x):=
  (Complex.conjLIE.toContinuousLinearMap).coeFn_compLp f
def negAut (d:ℕ):Aut d:=(LinearIsometryEquiv.neg ℝ (E:=X d)).toContinuousLinearEquiv
lemma negAut_apply (x:X d):negAut d x=-x:=rfl
def reflectionLp :FreqL2 (d+1)≃ₗᵢ[ℂ]FreqL2 (d+1):=
  measureEmbedding_L2_equiv (aut_measurableEmbedding (negAut (d+1))) (Measure.measurePreserving_neg volume)
lemma reflectionLp_ae (f:FreqL2 (d+1)):reflectionLp f=ᵐ[volume] fun x=>f (-x):=
  measureEmbedding_L2_equiv_apply _ _ _
def realLp (f:FreqL2 (d+1)):Prop:=conjugationLp f=f
def symmetricLp (f:FreqL2 (d+1)):Prop:=conjugationLp (reflectionLp f)=f

lemma schwartzConj_toLp (f:𝓢(X (d+1),ℂ)):
    conjugationLp (f.toLp 2)=(f.postcompCLM (Complex.conjLIE.toContinuousLinearMap)).toLp 2:=by
  apply Lp.ext
  filter_upwards [conjugationLp_ae (f.toLp 2),f.coeFn_toLp 2,
    (f.postcompCLM (Complex.conjLIE.toContinuousLinearMap)).coeFn_toLp 2] with x h1 h2 h3
  rw [h1,h2,h3,SchwartzMap.postcompCLM_apply]
  rfl
lemma integral_fourier_conj (f:X (d+1)→ℂ)(ξ:X (d+1)):
    𝓕 (fun x=>conj (f x)) ξ=conj (𝓕 f (-ξ)):=by
  rw [Real.fourier_eq',Real.fourier_eq',←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul,map_mul,←Complex.exp_conj,inner_neg_right,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 2
  push_cast
  ring

theorem actualFourier_conj (f:FreqL2 (d+1)):
    actualFourier _ (conjugationLp f)=conjugationLp (reflectionLp (actualFourier _ f)):=by
  let P:=fun f:FreqL2 (d+1)=>actualFourier _ (conjugationLp f)=conjugationLp (reflectionLp (actualFourier _ f))
  apply DenseRange.induction_on (p:=P) (SchwartzMap.denseRange_toLpCLM (p:=2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq ((actualFourier _).continuous.comp conjugationLp.continuous)
      (conjugationLp.continuous.comp (reflectionLp.continuous.comp (actualFourier _).continuous))
  · intro s
    change actualFourier _ (conjugationLp (s.toLp 2))=conjugationLp (reflectionLp (actualFourier _ (s.toLp 2)))
    rw [schwartzConj_toLp]
    change 𝓕 ((s.postcompCLM (Complex.conjLIE.toContinuousLinearMap)).toLp 2)=conjugationLp (reflectionLp (𝓕 (s.toLp 2)))
    rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have h1:reflectionLp ((𝓕 s).toLp 2)=ᵐ[volume] fun x=>(𝓕 s) (-x):=
      (reflectionLp_ae _).trans ((Measure.measurePreserving_neg (volume:Measure (X (d+1)))).quasiMeasurePreserving.ae_eq_comp ((𝓕 s).coeFn_toLp 2))
    filter_upwards [conjugationLp_ae (reflectionLp ((𝓕 s).toLp 2)),h1,
      (𝓕 (s.postcompCLM (Complex.conjLIE.toContinuousLinearMap))).coeFn_toLp 2] with x ha hb hc
    rw [hc,ha,hb]
    rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe]
    exact integral_fourier_conj s x

lemma actualFourier_real_iff (f:FreqL2 (d+1)):realLp f↔symmetricLp (actualFourier _ f):=by
  unfold realLp symmetricLp
  rw [←actualFourier_conj]
  exact ⟨fun h=>congrArg (actualFourier (d+1)) h,fun h=>(actualFourier (d+1)).injective h⟩
lemma symmetricLp_iff_ae (f:FreqL2 (d+1)):
    symmetricLp f↔(∀ᵐx:X (d+1) ∂volume,conj (f (-x))=f x):=by
  have h:= (conjugationLp_ae (reflectionLp f)).trans ((reflectionLp_ae f).mono fun x hx=>by change conj (reflectionLp f x)=conj (f (-x));rw [hx])
  constructor
  · intro hEq;unfold symmetricLp at hEq
    rw [hEq] at h
    exact h.symm
  · intro H
    apply Lp.ext
    exact h.trans H
lemma realLp_iff_ae (f:FreqL2 (d+1)):realLp f↔∀ᵐx ∂(volume:Measure (X (d+1))),conj (f x)=f x:=by
  have h:=conjugationLp_ae f
  constructor
  · intro H;unfold realLp at H;rw [H] at h;exact h.symm
  · intro H;exact Lp.ext (h.trans H)

end
end R157
