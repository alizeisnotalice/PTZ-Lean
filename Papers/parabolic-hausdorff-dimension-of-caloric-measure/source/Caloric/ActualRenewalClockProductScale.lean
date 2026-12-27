import Caloric.ActualRenewalTailClockScale
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Independent discarded-prefix/retained-tail phase product and
true Lebesgue change of variable for parabolic time. These two
receivers are necessary to pass the actual correction joint law
to the source normalized Lemma7 operator with no missing clock
factor, time Jacobian, or conditioning on future proposals.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 900000

def renewalPrefixTailIndexEquiv {n m:ℕ}(hm:m≤n):
    Fin m ⊕ Fin (n+1-m)≃Fin (n+1):=
  finSumFinEquiv.trans (finCongr (by omega))

/-- All original clocks exactly reassembled from independent
discarded prefix and active contiguous tail, with no dummy phase. -/
def renewalPrefixTailJoin {n m:ℕ}(hm:m≤n):
    RenewalFamily m×RenewalFamily (n+1-m)≃ᵐ RenewalFamily (n+1):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:Fin m⊕Fin (n+1-m)=>RenewalPhase)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:Fin (n+1)=>RenewalPhase) (renewalPrefixTailIndexEquiv hm))

theorem renewalPrefixTailJoin_measurePreserving {n m:ℕ}(hm:m≤n):
    MeasurePreserving (renewalPrefixTailJoin hm)
      ((renewalEnvironment m).prod (renewalEnvironment (n+1-m))) (renewalEnvironment (n+1)):=by
  unfold renewalPrefixTailJoin renewalEnvironment
  exact (measurePreserving_piCongrLeft (fun _:Fin (n+1)=>renewalClockMeasure)
      (renewalPrefixTailIndexEquiv hm)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _:Fin m⊕Fin (n+1-m)=>renewalClockMeasure))

theorem renewalPrefixTailJoin_tail {n m:ℕ}(hm:m≤n)
    (v:RenewalFamily m×RenewalFamily (n+1-m))(j:Fin (n+1-m)):
    renewalPrefixTailJoin hm v (renewalTailClockIndex j)=v.2 j:=by
  have he:renewalPrefixTailIndexEquiv hm (Sum.inr j)=renewalTailClockIndex j:=by
    apply Fin.ext
    simp [renewalPrefixTailIndexEquiv,renewalTailClockIndex,finSumFinEquiv_apply_right]
  rw [←he]
  unfold renewalPrefixTailJoin
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem renewalTailClocks_join {n m:ℕ}(hm:m≤n)
    (v:RenewalFamily m×RenewalFamily (n+1-m)):
    renewalTailClocks m (renewalPrefixTailJoin hm v)=v.2:=by
  funext j
  exact renewalPrefixTailJoin_tail hm v j

theorem renewalPrefixTailJoin_lintegral {n m:ℕ}(hm:m≤n)
    (F:RenewalFamily (n+1)→ℝ≥0∞):
    (∫⁻w,F w∂renewalEnvironment (n+1))=
      ∫⁻v,F (renewalPrefixTailJoin hm v)∂(renewalEnvironment m).prod (renewalEnvironment (n+1-m)):=by
  exact ((renewalPrefixTailJoin_measurePreserving hm).lintegral_comp_emb
    (renewalPrefixTailJoin hm).measurableEmbedding F).symm

/-- Exact normalized Lebesgue time measure. The factor is d
(not sqrt d or 1/d) under the map s↦s/d. -/
theorem actual_time_normalize_volume {d:ℝ≥0}(hd:0<d):
    Measure.map (fun s:ℝ=>s/(d:ℝ)) (volume:Measure ℝ)=(d:ℝ≥0∞)•volume:=by
  have hdR:0<(d:ℝ):=hd
  simp only [div_eq_mul_inv]
  rw [Real.map_volume_mul_right (inv_ne_zero hdR.ne'),inv_inv,abs_of_pos hdR]
  congr 1
  exact ENNReal.ofReal_coe_nnreal

/-- All time densities transform exactly, including arbitrary
nonnegative Borel inputs without an integrability premise. -/
theorem actual_time_normalize_density {d:ℝ≥0}(hd:0<d)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    Measure.map (fun s:ℝ=>s/(d:ℝ)) (volume.withDensity f)=
      volume.withDensity (fun u=>(d:ℝ≥0∞)*f ((d:ℝ)*u)):=by
  let T:ℝ→ℝ:=fun s=>s/(d:ℝ)
  let U:ℝ→ℝ:=fun u=>(d:ℝ)*u
  have hdR:0<(d:ℝ):=hd
  have hT:Measurable T:=measurable_id.div_const _
  have hU:Measurable U:=measurable_const.mul measurable_id
  have hTU:∀s,U (T s)=s:=fun s=>by dsimp [U,T];field_simp [hdR.ne']
  have hN:Measure.map T (volume:Measure ℝ)=(d:ℝ≥0∞)•volume:=actual_time_normalize_volume hd
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hT]
  change (∫⁻s,(g∘T) s∂volume.withDensity f)=_
  let W:ℝ→ℝ≥0∞:=(fun _=>(d:ℝ≥0∞))*(f∘U)
  have hW:Measurable W:=measurable_const.mul (hf.comp hU)
  change (∫⁻s,(g∘T) s∂volume.withDensity f)=∫⁻u,g u∂volume.withDensity W
  rw [lintegral_withDensity_eq_lintegral_mul _ hf (hg.comp hT),
    lintegral_withDensity_eq_lintegral_mul _ hW hg]
  let F:ℝ→ℝ≥0∞:=fun u=>f (U u)*g u
  have hF:Measurable F:=(hf.comp hU).mul hg
  calc
    _=(∫⁻s,F (T s)∂volume):=by
      apply lintegral_congr
      intro s
      unfold F
      rw [hTU]
      rfl
    _=(∫⁻u,F u∂Measure.map T volume):=(lintegral_map hF hT).symm
    _=(∫⁻u,F u∂((d:ℝ≥0∞)•(volume:Measure ℝ))):=by rw [hN]
    _=_:=by
      rw [lintegral_smul_measure,smul_eq_mul,←lintegral_const_mul _ hF]
      apply lintegral_congr
      intro u
      unfold F U W
      change (d:ℝ≥0∞)*(f ((d:ℝ)*u)*g u)=((d:ℝ≥0∞)*f ((d:ℝ)*u))*g u
      exact (mul_assoc _ _ _).symm

/-- Exact p-energy conversion; the normalized density and the
physical density differ by d, and normalized dt contributes
1/d. Thus energy is multiplied by d^(p−1). -/
theorem actual_time_normalize_energy {d:ℝ≥0}(hd:0<d)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f){p:ℝ}(hp:1≤p):
    (∫⁻u,((d:ℝ≥0∞)*f ((d:ℝ)*u))^p∂volume)=
      (d:ℝ≥0∞)^(p-1)*(∫⁻s,f s^p∂volume):=by
  have hdR:0<(d:ℝ):=hd
  have hD:(d:ℝ≥0∞)≠0:=by exact_mod_cast hd.ne'
  have hTop:(d:ℝ≥0∞)≠⊤:=ENNReal.coe_ne_top
  have hMul:Measurable (fun u:ℝ=>(d:ℝ)*u):=measurable_const.mul measurable_id
  have hMap:Measure.map (fun u:ℝ=>(d:ℝ)*u) (volume:Measure ℝ)=
      (d:ℝ≥0∞)⁻¹•volume:=by
    rw [Real.map_volume_mul_left hdR.ne',abs_of_pos (inv_pos.mpr hdR)]
    congr 1
    rw [←ENNReal.coe_inv hd.ne']
    change ENNReal.ofReal ((d⁻¹:ℝ≥0):ℝ)=(d⁻¹:ℝ≥0)
    exact ENNReal.ofReal_coe_nnreal
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith :0≤p)]
  have hF:Measurable (fun u:ℝ=>f ((d:ℝ)*u)^p):=(hf.comp hMul).pow_const p
  rw [lintegral_const_mul _ hF,←lintegral_map (hf.pow_const p) hMul,hMap,lintegral_smul_measure]
  have he:(d:ℝ≥0∞)^p*(d:ℝ≥0∞)⁻¹=(d:ℝ≥0∞)^(p-1):=by
    rw [←ENNReal.rpow_neg_one,←ENNReal.rpow_add p (-1) hD hTop]
    rw [sub_eq_add_neg]
  rw [smul_eq_mul,←mul_assoc,he]

end Caloric.Actual
