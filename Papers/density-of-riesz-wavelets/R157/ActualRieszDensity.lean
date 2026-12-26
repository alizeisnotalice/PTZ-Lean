import R157.LatticeConjugation
import R157.FrequencySymmetry
namespace R157
open Set Filter Real MeasureTheory Metric
open scoped ENNReal Topology BigOperators lp ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

/-- Fourier-side compact-annulus support and uniform essential boundedness
are statements about an actual measurable representative of an L² class. -/
def CompactFourierAnnulus (F:FreqL2 (d+1)):Prop:=
  ∃f:X (d+1)→ℂ,Measurable f∧F=ᵐ[volume] f∧
    ∃a b M:ℝ,0<a∧(∀x,‖f x‖≤M)∧∀x,¬(a≤‖x‖∧‖x‖≤b)→f x=0

/-- Use an actual measurable representative, symmetrized whenever the
frequency L² class is conjugate symmetric. The symmetrization changes
only a null set and gives the exact pointwise symmetry used by the cut. -/
def symmetricFreqRep (F:FreqL2 (d+1)):X (d+1)→ℂ:=by
  classical
  exact if symmetricLp F then fun x=>(measurableLpRep F x+conj (measurableLpRep F (-x)))/2
    else measurableLpRep F

lemma symmetricFreqRep_measurable (F:FreqL2 (d+1)):Measurable (symmetricFreqRep F):=by
  unfold symmetricFreqRep
  split_ifs
  · exact ((measurableLpRep_measurable F).add (Complex.continuous_conj.measurable.comp
      ((measurableLpRep_measurable F).comp measurable_neg))).div_const _
  · exact measurableLpRep_measurable F

lemma symmetricFreqRep_ae (F:FreqL2 (d+1)):symmetricFreqRep F=ᵐ[volume] F:=by
  classical
  unfold symmetricFreqRep
  split_ifs with H
  · have h1:=measurableLpRep_ae F
    have h2 := (Measure.measurePreserving_neg (volume:Measure (X (d+1)))).quasiMeasurePreserving.ae_eq_comp h1
    have h3:∀ᵐx:X (d+1) ∂volume,conj (F (-x))=F x:=(symmetricLp_iff_ae F).1 H
    filter_upwards [h1,h2,h3] with x h1 h2 h3
    simp only [Function.comp_apply] at h2
    rw [h1,h2,h3]
    ring
  · exact measurableLpRep_ae F

lemma symmetricFreqRep_symmetric (F:FreqL2 (d+1))(H:symmetricLp F):ConjugateSymmetric (symmetricFreqRep F):=by
  intro x
  rw [symmetricFreqRep,if_pos H]
  simp only [neg_neg,map_div₀,map_add,Complex.conj_conj,map_ofNat]
  ring

lemma truncated_target_close (F:FreqL2 (d+1)){ε:ℝ}(hε:0<ε):
    ∃f:X (d+1)→ℂ,Measurable f∧(symmetricLp F→ConjugateSymmetric f)∧
      ∃n:ℕ,∃hf:MemLp (boundedFreqTrunc f n) 2 volume,
      ‖F-hf.toLp (boundedFreqTrunc f n)‖<ε:=by
  let f:=symmetricFreqRep F
  have hfMe:=symmetricFreqRep_measurable F
  have hfMem:MemLp f 2 volume:=(Lp.memLp F).ae_eq (symmetricFreqRep_ae F).symm
  have hLim:=boundedFreqTrunc_error_tendsto hfMe hfMem
  have hEventually:=hLim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨n,hn⟩:=eventually_atTop.1 hEventually
  let hF:=boundedFreqTrunc_memLp hfMe hfMem n
  let g:=boundedFreqTrunc f n
  have hAe: F-hF.toLp g=ᵐ[volume] (fun x=>f x-g x):=
    (Lp.coeFn_sub _ _).trans ((symmetricFreqRep_ae F).symm.sub hF.coeFn_toLp)
  refine ⟨f,hfMe,symmetricFreqRep_symmetric F,n,hF,?_⟩
  rw [Lp.norm_def,eLpNorm_congr_ae hAe]
  exact (ENNReal.toReal_lt_toReal (ne_top_of_lt (hn n le_rfl)) ENNReal.ofReal_ne_top).2 (hn n le_rfl) |>.trans_eq (ENNReal.toReal_ofReal hε.le)

lemma cutWaveletData_exists (D:DilationData d)(T:TileData D){f:X (d+1)→ℂ}{K:Set (X (d+1))}{R M:ℝ}
    (hf:Measurable f)(hKme:MeasurableSet K)(hR:0<R)(hM:0≤M)
    (hK:∀x∈K,‖x‖≤R)(hB:∀x,‖f x‖≤M)(hSupp:∀x∉K,f x=0)
    (hEsc:∀j:ℕ,Disjoint ((D.B^j) '' highTile T) K):
    ∃P:CutWaveletData T,P.h=editFrequency T f∧P.K=K∧P.M=M:=by
  obtain ⟨n,hn⟩:=exists_nat_ge (R+1)
  obtain ⟨N,hN⟩:=actual_cut_finite_levels T hR hK
  let P:CutWaveletData T:={
    h := editFrequency T f
    hMe := editFrequency_measurable T hf
    K := K
    Kme := hKme
    R := R
    M := M
    Rpos := hR
    Mnonneg := hM
    Kbound := hK
    hBound := editFrequency_bounded T hM hB
    hSupport := editFrequency_supported T hSupp
    n := n
    N := N
    nLarge := hn
    finiteLevels := hN
    escape := hEsc
    hNegativeZero := fun q w hw=>editFrequency_negative_zero T f q hw
    hLowZero := fun w hw=>editFrequency_low_zero T f hw
    hResidueZero := fun x hx=>editFrequency_zero T f (Or.inr hx) }
  exact ⟨P,rfl,rfl,rfl⟩

lemma edited_plus_reference_annulus (D:DilationData d)(T:TileData D)(f:X (d+1)→ℂ)
    (hf:Measurable f){K:Set (X (d+1))}{a b M δ:ℝ}(ha:0<a)(hM:0≤M)(hδ:0<δ)
    (hB:∀x,‖f x‖≤M)(hK:∀x∈K,a≤‖x‖∧‖x‖≤b)(hSupp:∀x∉K,f x=0)
    (hfL:MemLp f 2 volume):
    CompactFourierAnnulus ((editFrequency_memLp T hfL).toLp (editFrequency T f)+(δ:ℂ)•waveletReferenceL2 T):=by
  let h:=fun x=>editFrequency T f x+(δ:ℂ)*waveletReference T x
  have hMe:Measurable h:=(editFrequency_measurable T hf).add (measurable_const.mul (measurable_const.indicator (waveletTile_measurable T)))
  have hAe:((editFrequency_memLp T hfL).toLp (editFrequency T f)+(δ:ℂ)•waveletReferenceL2 T)=ᵐ[volume] h:=
    (Lp.coeFn_add _ _).trans ((editFrequency_memLp T hfL).coeFn_toLp.add
      ((Lp.coeFn_smul _ _).trans ((waveletReference_memLp T).coeFn_toLp.const_smul _)))
  obtain ⟨a',b',ha',hW⟩:=waveletTile_bounds T
  refine ⟨h,hMe,hAe,min a a',max b b',M+δ,lt_min ha ha',?_ ,?_⟩
  · intro x
    refine (norm_add_le _ _).trans ?_
    have h1:=editFrequency_bounded T hM hB x
    have h2:‖(δ:ℂ)*waveletReference T x‖≤δ:=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      calc
        δ*‖waveletReference T x‖≤δ*1:=mul_le_mul_of_nonneg_left (by
          by_cases hx:x∈waveletTile T <;> simp [waveletReference,hx]) hδ.le
        _=δ:=mul_one _
    exact add_le_add h1 h2
  · intro x hx
    have hOutK:x∉K:=fun h=>hx ⟨(min_le_left _ _).trans (hK x h).1,(hK x h).2.trans (le_max_left _ _)⟩
    have hOutW:x∉waveletTile T:=fun h=>hx ⟨(min_le_right _ _).trans (hW x h).1,(hW x h).2.trans (le_max_right _ _)⟩
    unfold h
    rw [editFrequency_supported T hSupp x hOutK,waveletReference,Set.indicator_of_notMem hOutW,mul_zero,add_zero]

/-- Actual complex density for the standard integer lattice; the Fourier
transform is the genuine L² Fourier isometry. -/
theorem actual_standard_Riesz_density_real_aware (A:Aut (d+1))(hA:Expansive A)(g:FreqL2 (d+1)){ε:ℝ}(hε:0<ε):
    ∃u:FreqL2 (d+1),ActualRieszWavelet A u∧‖u-g‖<ε∧CompactFourierAnnulus (actualFourier _ u)∧(realLp g→ realLp u):=by
  let F:=actualFourier _ g
  obtain ⟨f,hfMe,hSym,n,hfL,hClose⟩:=truncated_target_close F (ε:=ε/3) (by positivity)
  let f0:=boundedFreqTrunc f n
  let M:ℝ:=(n:ℝ)+1
  let K:=truncAnnulus d n
  have hM:0<M:=by unfold M;positivity
  have hMeK:MeasurableSet K:=(truncAnnulus_compact d n).measurableSet
  have hK:∀x∈K,M⁻¹≤‖x‖∧‖x‖≤M:=fun x hx=>hx
  have hB:∀x,‖f0 x‖≤M:=boundedFreqTrunc_bound f n
  have hSupp:∀x∉K,f0 x=0:=fun x hx=>boundedFreqTrunc_support f n hx
  have hMe0:Measurable f0:=boundedFreqTrunc_measurable hfMe n
  obtain ⟨D,hD⟩:=spatial_expansive_adjoint_data A hA
  let η:ℝ:=(ε/(3*(M+1)))^2
  have hη:0<η:=by unfold η;positivity
  obtain ⟨T,hEsc,hCost⟩:=actual_small_cut_double_tile D K hM (fun x hx=>(hK x hx).2) hη
  obtain ⟨P,hPh,hPK,hPM⟩:=cutWaveletData_exists D T hMe0 hMeK hM hM.le
    (fun x hx=>(hK x hx).2) hB hSupp hEsc
  let hL:=editFrequency_memLp T hfL
  let δ:ℝ:=ε/3
  have hδ:0<δ:=by unfold δ;positivity
  have hPL:MemLp P.h 2 volume:=hPh.symm ▸ hL
  let G:=hL.toLp (editFrequency T f0)+(δ:ℂ)•waveletReferenceL2 T
  have hG:ActualFourierRieszWavelet D.B G:=by
    have H:=actual_cut_wavelet_riesz P hPL hδ
    have hEq:hPL.toLp P.h=hL.toLp (editFrequency T f0):=by
      apply Lp.ext
      have hAe:P.h=ᵐ[(volume:Measure (X (d+1)))] editFrequency T f0:=
        Filter.Eventually.of_forall (fun x=>congrFun hPh x)
      exact hPL.coeFn_toLp.trans (hAe.trans hL.coeFn_toLp.symm)
    rw [hEq] at H
    exact H
  have hEdit:‖hfL.toLp f0-hL.toLp (editFrequency T f0)‖≤M*Real.sqrt η:=
    editFrequencyL2_error T hMe0 hfL hM.le hB hSupp hMeK hη hCost
  have hSmall:M*Real.sqrt η<ε/3:=by
    unfold η
    rw [Real.sqrt_sq (by positivity)]
    have hDen:0<3*(M+1):=by positivity
    rw [←mul_div_assoc,div_lt_iff₀ hDen]
    nlinarith
  have hAdd:‖G-hL.toLp (editFrequency T f0)‖=δ:=by
    unfold G
    rw [add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,waveletReferenceL2_norm,mul_one]
  have hCloseG:‖G-F‖<ε:=by
    rw [show G-F=(G-hL.toLp (editFrequency T f0))+
      ((hL.toLp (editFrequency T f0)-hfL.toLp f0)+(hfL.toLp f0-F)) by abel]
    refine (norm_add_le _ _).trans_lt ?_
    refine (add_le_add le_rfl (norm_add_le _ _)).trans_lt ?_
    rw [hAdd,norm_sub_rev _ (hfL.toLp f0),norm_sub_rev _ F]
    unfold δ
    linarith [hClose,(hEdit.trans_lt hSmall)]
  let u:FreqL2 (d+1):=(actualFourier _).symm G
  have huF:actualFourier _ u=G:=(actualFourier _).apply_symm_apply _
  refine ⟨u,?_ ,?_ ,?_ ,?_⟩
  · apply (spatial_fourier_riesz_equiv A u).mpr
    rw [huF,←hD]
    exact hG
  · rw [←(actualFourier (d+1)).norm_map,map_sub,huF]
    exact hCloseG
  · rw [huF]
    exact edited_plus_reference_annulus D T f0 hMe0 (inv_pos.mpr hM) hM.le hδ hB hK hSupp hfL
  · intro hg
    have hFS:symmetricLp F:=(actualFourier_real_iff g).1 hg
    have hF0S:ConjugateSymmetric f0:=boundedFreqTrunc_symmetric (hSym hFS) n
    have hGS:ConjugateSymmetric (fun x=>editFrequency T f0 x+(δ:ℂ)*waveletReference T x):=by
      intro x
      simp only [editFrequency_symmetric T hF0S x,waveletReference_symmetric T x,map_add,map_mul,Complex.conj_ofReal]
    let H:X (d+1)→ℂ:=fun x=>editFrequency T f0 x+(δ:ℂ)*waveletReference T x
    have hAe:G=ᵐ[volume] H:=
      (Lp.coeFn_add _ _).trans (hL.coeFn_toLp.add
        ((Lp.coeFn_smul _ _).trans ((waveletReference_memLp T).coeFn_toLp.const_smul _)))
    have hAeN: (fun x=>G (-x))=ᵐ[volume] (fun x=>H (-x)):=
      (Measure.measurePreserving_neg (volume:Measure (X (d+1)))).quasiMeasurePreserving.ae_eq_comp hAe
    apply (actualFourier_real_iff u).2
    rw [huF,symmetricLp_iff_ae]
    filter_upwards [hAe,hAeN] with x hx hxn
    change ConjugateSymmetric H at hGS
    rw [hx,hxn,hGS x,Complex.conj_conj]

theorem actual_standard_Riesz_density (A:Aut (d+1))(hA:Expansive A)(g:FreqL2 (d+1)){ε:ℝ}(hε:0<ε):
    ∃u:FreqL2 (d+1),ActualRieszWavelet A u∧‖u-g‖<ε∧CompactFourierAnnulus (actualFourier _ u):=by
  obtain ⟨u,h1,h2,h3,_⟩:=actual_standard_Riesz_density_real_aware A hA g hε
  exact ⟨u,h1,h2,h3⟩

end
end R157
