import Directional.ActualTheoremA
import R17.ActualStrongMax
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000

def ballStrongC (d:ℕ) (α p:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (2*(1+α)^d*3^d*p*2^(p-1)/(p-1))

def clip {d:ℕ} (f:EVec d→ℝ≥0∞) (n:ℕ) (x:EVec d):ℝ≥0∞:=
  if ‖x‖ ≤ (n:ℝ) then min (f x) (n:ℝ≥0∞) else 0
lemma clip_measurable {d:ℕ} {f:EVec d→ℝ≥0∞} (hf:Measurable f) (n:ℕ):Measurable (clip f n):=
  (hf.min measurable_const).ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
lemma clip_mono {d:ℕ} (f:EVec d→ℝ≥0∞):Monotone (clip f):=by
  intro n m hnm x
  unfold clip
  split_ifs with hn hm
  · exact min_le_min_left _ (by exact_mod_cast hnm)
  · exfalso;exact hm (hn.trans (by exact_mod_cast hnm))
  · exact zero_le _
  · rfl
lemma clip_le {d:ℕ} (f:EVec d→ℝ≥0∞) (n:ℕ) (x:EVec d):clip f n x ≤ f x:=by
  unfold clip;split_ifs
  · exact min_le_left _ _
  · exact zero_le _
lemma clip_bound {d:ℕ} (f:EVec d→ℝ≥0∞) (n:ℕ) (x:EVec d):clip f n x ≤ (n:ℝ≥0∞):=by
  unfold clip;split_ifs
  · exact min_le_right _ _
  · exact zero_le _
lemma clip_iSup {d:ℕ} (f:EVec d→ℝ≥0∞) (x:EVec d): (⨆ n,clip f n x)=f x:=by
  apply le_antisymm (iSup_le (fun n=>clip_le f n x))
  by_contra! H
  obtain ⟨m,hm⟩:=(lt_iSup_iff.mp (show (⨆ n,clip f n x)<⨆ n:ℕ,(n:ℝ≥0∞) by
    rw [ENNReal.iSup_natCast];exact H.trans_le le_top))
  obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
  let n:=max k m
  have hn:‖x‖ ≤ (n:ℝ):=hk.le.trans (by exact_mod_cast (le_max_left k m))
  have hh:(⨆ n,clip f n x)<(n:ℝ≥0∞):=hm.trans_le (by exact_mod_cast (le_max_right k m))
  have H':(⨆ n,clip f n x) < min (f x) (n:ℝ≥0∞):=lt_min H hh
  have hle:=le_iSup (fun n=>clip f n x) n
  unfold clip at hle
  rw [if_pos hn] at hle
  exact (not_lt_of_ge hle) H'

lemma posMax_monotone {d:ℕ} (α:ℝ):Monotone (R136.posMax (d:=d) α):=by
  intro f g hfg x
  unfold R136.posMax R136.posApertureAvg
  apply iSup_mono
  intro r
  apply iSup_mono
  intro y
  split_ifs
  · exact ENNReal.div_le_div_right (lintegral_mono hfg) _
  · rfl

lemma posMax_clip_bound {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (f:EVec d→ℝ≥0∞)
    (n:ℕ) (x:EVec d):R136.posMax α (clip f n) x ≤ (n:ℝ≥0∞):=by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le; intro r
  apply iSup_le; intro y
  split_ifs with h
  · refine le_trans ?_ (R17.posBallAvg_const (d:=d) (n:ℝ≥0∞) y h.1).le
    unfold R136.posBallAvg
    exact ENNReal.div_le_div_right (lintegral_mono (clip_bound f n)) _
  · exact zero_le _

lemma posMax_iSup_clip {d:ℕ} (α:ℝ) (f:EVec d→ℝ≥0∞) (hf:Measurable f) (x:EVec d):
    R136.posMax α f x=⨆ n,R136.posMax α (clip f n) x:=by
  apply le_antisymm ?_ (iSup_le (fun n=>posMax_monotone α (clip_le f n) x))
  conv_lhs=>unfold R136.posMax R136.posApertureAvg
  refine iSup_le (fun r=>iSup_le (fun y=>?_))
  split_ifs with h
  · have hAvg:R136.posBallAvg f y r=⨆ n,R136.posBallAvg (clip f n) y r:=by
      unfold R136.posBallAvg
      have He:f=(fun z=>⨆ n,clip f n z):=funext (fun z=>(clip_iSup f z).symm)
      conv_lhs=>rw [He]
      rw [lintegral_iSup (fun n=>clip_measurable hf n) (clip_mono f),
        ENNReal.div_eq_inv_mul,ENNReal.mul_iSup]
      simp [ENNReal.div_eq_inv_mul]
    rw [hAvg]
    exact iSup_le (fun n=>(R136.posAvg_le_max h.1 h.2).trans
      (le_iSup (fun n=>R136.posMax α (clip f n) x) n))
  · exact zero_le _

lemma ennreal_rpow_iSup_mono (p:ℝ) (hp:0 ≤ p) (f:ℕ→ℝ≥0∞) (hf:Monotone f):
    (⨆ n,f n)^p=⨆ n,(f n)^p:=by
  have H:Tendsto (fun n=>(f n)^p) atTop (𝓝 ((⨆ n,f n)^p)):=
    ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (tendsto_atTop_iSup hf)
  have HM:Monotone (fun n=>(f n)^p):=fun n m hnm=>ENNReal.rpow_le_rpow (hf hnm) hp
  exact tendsto_nhds_unique H (tendsto_atTop_iSup HM)

lemma clip_real_integrable {d:ℕ} (f:EVec d→ℝ≥0∞) (hf:Measurable f) (n:ℕ):
    Integrable (fun x=>(clip f n x).toReal) volume:=by
  let B:Set (EVec d):=closedBall 0 (n:ℝ)
  have hI:Integrable (B.indicator (fun _:EVec d=>(n:ℝ))) volume:=
    (integrableOn_const (by exact measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  apply hI.mono' (clip_measurable hf n).aemeasurable.ennreal_toReal.aestronglyMeasurable
  filter_upwards with x
  by_cases hx:x∈B
  · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (clip_bound f n x)).trans_eq (by simp)
  · have hx':¬‖x‖ ≤ (n:ℝ):=by simpa [B,mem_closedBall,dist_eq_norm] using hx
    rw [indicator_of_notMem hx,clip,if_neg hx',ENNReal.toReal_zero,norm_zero]

/-- Strong p bound for the actual full continuum nonnegative aperture
maximal operator, including all measurable extended inputs. Extends
the independently audited real integrable R17 theorem by monotone
bounded-support truncations, not by a new maximal assumption. -/
theorem actual_ball_strong_measurable {d:ℕ} [Nonempty (Fin d)] (f:EVec d→ℝ≥0∞)
    (hf:Measurable f) {α p:ℝ} (hα:0 ≤ α) (hp:1<p):
    (∫⁻ x,(R136.posMax α f x)^p) ≤ ballStrongC d α p*(∫⁻ x,(f x)^p):=by
  have hclip {n:ℕ}: (∫⁻ x,(R136.posMax α (clip f n) x)^p) ≤ 
      ballStrongC d α p*(∫⁻ x,(clip f n x)^p):=by
    let g:=fun x=>(clip f n x).toReal
    have hfg:Measurable g:=(clip_measurable hf n).ennreal_toReal
    have hin:=clip_real_integrable f hf n
    have hgne:∀ x,ENNReal.ofReal (g x)=clip f n x:=fun x=>ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (clip_bound f n x))
    have H:=R17.actual_maximal_strong_rpow hfg hin (fun _=>ENNReal.toReal_nonneg) hα hp
    have hEq:∀ x,ENNReal.ofReal ((R17.maxReal α g x)^p)=(R136.posMax α (clip f n) x)^p:=by
      intro x
      unfold R17.maxReal
      simp only [hgne]
      rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (posMax_clip_bound α f n x))]
    have hgEq:∀ x,ENNReal.ofReal (g x^p)=(clip f n x)^p:=fun x=>by
      rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),hgne]
    simpa only [hEq,hgEq,ballStrongC] using H
  have hM:Monotone (fun n x=>R136.posMax α (clip f n) x):=fun n m hnm=>posMax_monotone α (clip_mono f hnm)
  have he:∀ x,(R136.posMax α f x)^p=⨆ n,(R136.posMax α (clip f n) x)^p:=by
    intro x
    rw [posMax_iSup_clip α f hf x]
    exact ennreal_rpow_iSup_mono p (by linarith) _ (fun n m hnm=>hM hnm x)
  simp_rw [he]
  rw [lintegral_iSup (f:=fun n x=>(R136.posMax α (clip f n) x)^p) (fun n=>ENNReal.continuous_rpow_const.measurable.comp (R136.posMax_measurable hα _))
    (fun n m hnm x=>ENNReal.rpow_le_rpow (hM hnm x) (by linarith))]
  exact iSup_le (fun n=>(hclip (n:=n)).trans (mul_le_mul_left' (lintegral_mono (fun x=>
      ENNReal.rpow_le_rpow (clip_le f n x) (by linarith))) _))
end
end Directional
