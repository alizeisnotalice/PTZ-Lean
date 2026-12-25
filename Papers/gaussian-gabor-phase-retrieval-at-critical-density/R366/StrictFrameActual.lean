import R366.StrictDensity
import R366.CriticalRangeReceiver
import Mathlib.Analysis.Normed.Group.Tannery
namespace R366
open Set Filter
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 2200000

lemma sample_norm_sq (c:SampleLp):‖c‖^2=∑' j:Z2,‖c j‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) c

lemma sample_summable_sq (c:SampleLp):Summable (fun j:Z2=>‖c j‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.memℓp c).summable (by norm_num:0<(2:ℝ≥0∞).toReal)

def phaseOf (z:ℂ):Circle:=
  ⟨if z=0 then 1 else z/(‖z‖:ℂ),by
    split_ifs with h
    · simp
    · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]⟩

lemma phaseOf_eq (z:ℂ):((phaseOf z:Circle):ℂ)*(‖z‖:ℂ)=z := by
  unfold phaseOf
  split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

def phasePack (c:SampleLp)(w:Z2→Circle):SampleLp:=
  ⟨fun j=>(w j:ℂ)*(‖c j‖:ℂ),by
    change Memℓp (fun j:Z2=>(w j:ℂ)*(‖c j‖:ℂ)) 2
    rw [memℓp_gen_iff (by norm_num:0<(2:ℝ≥0∞).toReal)]
    simpa [norm_mul,(w _).property,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using sample_summable_sq c⟩

lemma phasePack_mag (c:SampleLp)(w:Z2→Circle)(j:Z2):‖phasePack c w j‖=‖c j‖:=by
  change ‖(w j:ℂ)*(‖c j‖:ℂ)‖=_
  rw [norm_mul,(w j).property,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),one_mul]

lemma phasePack_continuous (c:SampleLp):Continuous (phasePack c) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  let F(v:Z2→Circle)(j:Z2):ℝ:=‖(phasePack c v-phasePack c w) j‖^2
  have hS:Summable (fun j:Z2=>4*‖c j‖^2):=(sample_summable_sq c).mul_left 4
  have hPt:∀ j, Tendsto (fun v:Z2→Circle=>F v j) (𝓝 w) (𝓝 0):=by
    intro j
    have hC:Continuous (fun v:Z2→Circle=>((v j:ℂ)*(‖c j‖:ℂ))):=
      ((continuous_subtype_val : Continuous (fun w:Circle=>(w:ℂ))).comp (continuous_apply j)).mul continuous_const
    have hH:Tendsto (fun v:Z2→Circle=>(v j:ℂ)*(‖c j‖:ℂ)) (𝓝 w) (𝓝 ((w j:ℂ)*(‖c j‖:ℂ))) :=hC.continuousAt.tendsto
    have H:=((hH.sub_const ((w j:ℂ)*(‖c j‖:ℂ))).norm.pow 2)
    simpa [F,phasePack,lp.coeFn_sub,Pi.sub_apply] using H
  have hD:∀ᶠ v:Z2→Circle in 𝓝 w,∀ j,‖F v j‖≤4*‖c j‖^2:=by
    exact Filter.Eventually.of_forall (fun v j=>by
      have h:‖(phasePack c v-phasePack c w) j‖≤2*‖c j‖:=by
        rw [lp.coeFn_sub,Pi.sub_apply]
        exact (norm_sub_le _ _).trans_eq (by rw [phasePack_mag,phasePack_mag,two_mul])
      dsimp[F]
      rw [abs_of_nonneg (sq_nonneg _)]
      change ‖phasePack c v j-phasePack c w j‖≤2*‖c j‖ at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring))
  have h:=tendsto_tsum_of_dominated_convergence hS hPt hD
  have he:(fun v:Z2→Circle=>∑' j,F v j)=(fun v=>‖phasePack c v-phasePack c w‖^2):=
    funext fun v=>(sample_norm_sq _).symm
  rw [he,tsum_zero] at h
  have H:=Real.continuous_sqrt.continuousAt.tendsto.comp h
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using H

lemma sample_norm_le_of_pointwise {a b:SampleLp}(h:∀ j,‖a j‖≤‖b j‖):‖a‖≤‖b‖:=by
  have hs:(‖a‖^2:ℝ)≤‖b‖^2:=by
    rw [sample_norm_sq,sample_norm_sq]
    exact (sample_summable_sq a).tsum_le_tsum (fun j=>pow_le_pow_left₀ (norm_nonneg _) (h j) 2) (sample_summable_sq b)
  nlinarith [norm_nonneg a,norm_nonneg b]

lemma rephase_near {c d y:SampleLp}(h:∀ j,‖y j‖=‖d j‖):
    ‖phasePack c (fun j=>phaseOf (y j))-y‖≤‖c-d‖ := by
  apply sample_norm_le_of_pointwise
  intro j
  rw [lp.coeFn_sub,lp.coeFn_sub,Pi.sub_apply,Pi.sub_apply]
  have hEq:phasePack c (fun j=>phaseOf (y j)) j-y j=
      (phaseOf (y j):ℂ)*((‖c j‖:ℂ)-(‖y j‖:ℂ)):=by
    change (phaseOf (y j):ℂ)*(‖c j‖:ℂ)-y j=_
    rw [mul_sub,phaseOf_eq]
  rw [hEq,norm_mul,(phaseOf (y j)).property,one_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,h j]
  exact abs_norm_sub_norm_le _ _

/-- Actual closed-ambiguity lemma for bounded-below integer-lattice
samples on any complete normed complex signal space. No weak compactness
or extra sampling hypothesis beyond the lemma's actual assumptions. -/
theorem frame_ambiguity_closed {H:Type*}[NormedAddCommGroup H][NormedSpace ℂ H][CompleteSpace H]
    (T:H→L[ℂ] SampleLp) {B:ℝ}(hB:0<B)(hLower:∀ f,‖f‖≤B*‖T f‖)(δ:ℝ):
    IsClosed (ambiguitySet (fun f k=>T f k) δ) := by
  rw [←isSeqClosed_iff_isClosed]
  intro fseq f hseq hLim
  choose hseq' hMag hDist using hseq
  let c:=T f
  let y(j:ℕ):SampleLp:=T (hseq' j)
  let v(j:ℕ):SampleLp:=phasePack c (fun k=>phaseOf (y j k))
  have hC:IsCompact (range (phasePack c)):=isCompact_range (phasePack_continuous c)
  obtain ⟨z,hz,φ,hφ,hv⟩:=hC.isSeqCompact (x:=v) (fun n=>⟨_,rfl⟩)
  have hTF:Tendsto (fun n=>T (fseq (φ n))) atTop (𝓝 c):=T.continuous.continuousAt.tendsto.comp (hLim.comp hφ.tendsto_atTop)
  have hNear:Tendsto (fun n=>‖v (φ n)-y (φ n)‖) atTop (𝓝 0):=by
    apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>rephase_near (hMag (φ n))) _
    simpa [norm_sub_rev,c] using (hTF.sub_const c).norm
  have hy:Tendsto (y∘φ) atTop (𝓝 z):=by
    -- hNear is a norm limit, turn the actual difference into a zero-vector limit.
    have hDiff:Tendsto (fun n=>v (φ n)-y (φ n)) atTop (𝓝 0):=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hNear)
    convert hv.sub hDiff using 1 <;> simp [Function.comp_def]
  have hyC:CauchySeq (y∘φ):=hy.cauchySeq
  have hhC:CauchySeq (hseq'∘φ):=by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hyC (ε/B) (div_pos hε hB)
    refine ⟨N,fun n hn m hm=>?_⟩
    rw [Function.comp_apply,Function.comp_apply,dist_eq_norm]
    have H:=hLower (hseq' (φ n)-hseq' (φ m))
    rw [map_sub] at H
    have hD:=hN n hn m hm
    rw [dist_eq_norm] at hD
    exact H.trans_lt (by simpa [y,Function.comp_def,mul_comm] using (lt_div_iff₀ hB).mp hD)
  obtain ⟨h,hh⟩:=cauchySeq_tendsto_of_complete hhC
  have hTh:Tendsto (y∘φ) atTop (𝓝 (T h)):=T.continuous.continuousAt.tendsto.comp hh
  have heq:T h=z:=tendsto_nhds_unique hTh hy
  have hMag' : ∀ k,‖T h k‖=‖T f k‖ := by
    obtain ⟨w,rfl⟩:=hz
    simpa [heq,c] using phasePack_mag c w
  refine ⟨h,hMag',?_⟩
  have hF:=hLim.comp hφ.tendsto_atTop
  have H1:Tendsto (fun n=>‖fseq (φ n)-f‖+‖hseq' (φ n)-h‖) atTop (𝓝 0):=by
    simpa using ((hF.sub_const f).norm.add (hh.sub_const h).norm)
  have H2:Tendsto (fun n=>phaseDist (fseq (φ n)) (hseq' (φ n))) atTop (𝓝 (phaseDist f h)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _=>norm_nonneg _) _ H1
    intro n
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [phaseDist_sub_le f h (fseq (φ n)) (hseq' (φ n)),norm_sub_rev f (fseq (φ n)),norm_sub_rev h (hseq' (φ n))],phaseDist_sub_le _ _ _ _⟩
  have H3:∀ᶠ n:ℕ in atTop,δ≤phaseDist (fseq (φ n)) (hseq' (φ n)):=Filter.Eventually.of_forall (fun n=>hDist (φ n))
  exact ge_of_tendsto H2 H3

theorem frame_unique_Gdelta {H:Type*}[NormedAddCommGroup H][NormedSpace ℂ H][CompleteSpace H]
    (T:H→L[ℂ] SampleLp) {B:ℝ}(hB:0<B)(hLower:∀ f,‖f‖≤B*‖T f‖):
    IsGδ (uniquenessSet (fun f k=>T f k)) := by
  rw [uniquenessSet_eq_compl_iUnion_ambiguitySet]
  simp_rw [Set.compl_iUnion]
  exact IsGδ.iInter_of_isOpen (fun n=>(frame_ambiguity_closed T hB hLower _).isOpen_compl)

end
end R366
