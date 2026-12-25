import R245.ActualHeatMaxComplete
import R245.ActualSubcaloricComplete
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def rotaSnell {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) :
    ℕ→HeatSpace d→ℝ≥0∞
  | 0 => rotaValue δ g j
  | n+1 => fun x=>max (rotaValue δ g j x) (heatPos δ (rotaSnell δ g (j+1) n) x)

lemma rotaSnell_measurable {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ):
    Measurable (rotaSnell δ g j n) := by
  induction n generalizing j with
  | zero => exact heatPos_measurable _ hg
  | succ n ih => exact (heatPos_measurable _ hg).max (heatPos_measurable _ (ih (j+1)))

lemma rotaValue_le_snell {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (x:HeatSpace d):
    rotaValue δ g j x≤rotaSnell δ g j n x := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

lemma rotaMoment_current {d:ℕ} (r δ:ℝ) (hr:0<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (B:ℝ≥0∞) (hB:B≠⊤) (hgB:∀ x,g x≤B)
    (j n:ℕ) (x:HeatSpace d):
    rotaValue δ g j x^r≤rotaMoment r δ g j n x := by
  have he:=heatPos_hit_formula 0 (le_rfl:0≤(0:ℝ)) (heatPos_measurable _ hg)
    (rotaValue_finite δ hδ g B hB hgB j) hr x
  change heatPos 0 (fun y=>rotaValue δ g j y^r) x=
    ∫⁻ a in Ioi (0:ℝ),layerWeight r a*heatPos 0 (rotaHit δ g j a) x at he
  simp only [heatPos_zero] at he
  rw [he]
  exact lintegral_mono (fun a=>mul_le_mul_left' (rotaHit_le_tail δ hδ g j n a x) _)

lemma rotaMoment_advances {d:ℕ} (r δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (j n:ℕ) (x:HeatSpace d):
    heatPos δ (rotaMoment r δ g (j+1) n) x≤rotaMoment r δ g j (n+1) x := by
  have htm:Measurable (fun ax:ℝ×HeatSpace d=>layerWeight r ax.1*rotaTail δ g (j+1) n ax.1 ax.2):=
    ((layerWeight_measurable _).comp measurable_fst).mul (rotaTail_joint_measurable δ hg _ _)
  have hcomm :
      heatPos δ (rotaMoment r δ g (j+1) n) x=
        ∫⁻ a in Ioi (0:ℝ),layerWeight r a*heatPos δ (rotaTail δ g (j+1) n a) x := by
    by_cases hz:δ=0
    · simp [hz,heatPos_zero,rotaMoment]
    have hδp:=lt_of_le_of_ne hδ (Ne.symm hz)
    letI := heatProbability_isProbability δ x hδp
    rw [heatPos_prob_integral δ hδp (rotaMoment_measurable r δ hg _ _)]
    unfold rotaMoment
    rw [lintegral_lintegral_swap (f:=fun y a=>layerWeight r a*rotaTail δ g (j+1) n a y)
      (htm.comp (measurable_snd.prodMk measurable_fst)).aemeasurable]
    apply lintegral_congr
    intro a
    rw [lintegral_const_mul _ (rotaTail_measurable δ hg _ _ a),
      heatPos_prob_integral δ hδp (rotaTail_measurable δ hg _ _ a)]
  rw [hcomm]
  exact lintegral_mono (fun a=>mul_le_mul_left' (rotaTail_advance δ g j n a x) _)

lemma rotaSnell_moment {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (B:ℝ≥0∞) (hB:B≠⊤) (hgB:∀ x,g x≤B)
    (j n:ℕ) (x:HeatSpace d):
    rotaSnell δ g j n x^r≤rotaMoment r δ g j n x := by
  induction n generalizing j x with
  | zero => exact rotaMoment_current r δ (by linarith) hδ hg B hB hgB j 0 x
  | succ n ih =>
    rw [rotaSnell]
    dsimp
    rw [max_def]
    split
    · apply (heatPos_jensen δ r hδ hr (rotaSnell_measurable δ hg (j+1) n) x).trans
      apply (heatPos_mono δ (ih (j+1)) x).trans
      exact rotaMoment_advances r δ hδ hg j n x
    · exact rotaMoment_current r δ (by linarith) hδ hg B hB hgB j (n+1) x

theorem rotaSnell_energy {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hF:(∫⁻ x,g x^r)≠⊤) (n:ℕ):
    (∫⁻ x,rotaSnell δ g 0 n x^r)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r):=
  (lintegral_mono (rotaSnell_moment r δ hr hδ hg _ ENNReal.ofReal_ne_top hgB 0 n)).trans
    (rotaMoment_sharp r δ hr hδ hg hB hgB hF n)

def energyVariance {d:ℕ} (δ:ℝ) (e:ℕ→HeatSpace d→ℝ≥0∞) (j:ℕ) (x:HeatSpace d):ℝ≥0∞ :=
    heatPos δ (e j) x-e (j+1) x

def varianceCost {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (e:ℕ→HeatSpace d→ℝ≥0∞)
    (j:ℕ) : ℕ→ℝ≥0∞
  | 0 => 0
  | n+1 => (∫⁻ x,rotaValue δ g (j+1) x*energyVariance δ e j x)+varianceCost δ g e (j+1) n

/-- Exact deterministic Snell telescoping of actual reversible heat
variance. The assumed energy submartingale comparison is discharged by
the continuum gradient identity separately. -/
theorem varianceCost_le_snell {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    {e:ℕ→HeatSpace d→ℝ≥0∞} (hem:∀ j,Measurable (e j))
    (he:∀ j x,e (j+1) x≤heatPos δ (e j) x) (j n:ℕ):
    varianceCost δ g e j n≤∫⁻ x,rotaSnell δ g j n x*e j x := by
  induction n generalizing j with
  | zero => simp [varianceCost]
  | succ n ih =>
    have hv:Measurable (energyVariance δ e j):=(heatPos_measurable _ (hem j)).sub (hem (j+1))
    have hs:=rotaSnell_measurable δ hg (j+1) n
    rw [varianceCost]
    calc
      _ ≤ (∫⁻ x,rotaSnell δ g (j+1) n x*energyVariance δ e j x)+
          (∫⁻ x,rotaSnell δ g (j+1) n x*e (j+1) x) :=
        add_le_add (lintegral_mono fun x=>mul_le_mul_right' (rotaValue_le_snell δ g (j+1) n x) _) (ih (j+1))
      _ = ∫⁻ x,rotaSnell δ g (j+1) n x*(energyVariance δ e j x+e (j+1) x) := by
        simp_rw [mul_add]
        rw [lintegral_add_left (hs.mul hv)]
      _ = ∫⁻ x,rotaSnell δ g (j+1) n x*heatPos δ (e j) x:=by
        apply lintegral_congr
        intro x; rw [energyVariance,tsub_add_cancel_of_le (he j x)]
      _ = ∫⁻ x,e j x*heatPos δ (rotaSnell δ g (j+1) n) x:=heatPos_reversible δ hs (hem j)
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        change e j x*heatPos δ (rotaSnell δ g (j+1) n) x≤rotaSnell δ g j (n+1) x*e j x
        rw [mul_comm (e j x),rotaSnell]
        exact mul_le_mul_right' (le_max_right _ _) _

lemma varianceCost_sum {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    {e:ℕ→HeatSpace d→ℝ≥0∞} (hem:∀ j,Measurable (e j)) (j n:ℕ):
    varianceCost δ g e j n=∑ i∈Finset.range n,
      ∫⁻ x,g x*heatPos (((j+i+1):ℕ)*δ) (energyVariance δ e (j+i)) x := by
  induction n generalizing j with
  | zero => simp [varianceCost]
  | succ n ih =>
    rw [varianceCost,ih,Finset.sum_range_succ']
    have hv:Measurable (energyVariance δ e j):=(heatPos_measurable _ (hem j)).sub (hem (j+1))
    have he : (∫⁻ x,rotaValue δ g (j+1) x*energyVariance δ e j x)=
        ∫⁻ x,g x*heatPos (((j+1):ℕ)*δ) (energyVariance δ e j) x := by
      unfold rotaValue
      simp_rw [mul_comm (heatPos _ g _)]
      rw [heatPos_reversible _ hv hg]
    rw [he]
    have hs : (∑ i∈Finset.range n,∫⁻ x,g x*heatPos (((j+1+i+1):ℕ)*δ) (energyVariance δ e (j+1+i)) x)=
      ∑ i∈Finset.range n,∫⁻ x,g x*heatPos (((j+(i+1)+1):ℕ)*δ) (energyVariance δ e (j+(i+1))) x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show j+1+i=j+(i+1) by omega]
    rw [hs]
    simp only [Nat.add_zero]
    exact add_comm _ _

theorem varianceCost_bound {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hF:(∫⁻ x,g x^r)≠⊤) {e:ℕ→HeatSpace d→ℝ≥0∞} (hem:∀ j,Measurable (e j))
    (he:∀ j x,e (j+1) x≤heatPos δ (e j) x) (n:ℕ):
    (∑ i∈Finset.range n,∫⁻ x,g x*heatPos (((i+1):ℕ)*δ) (energyVariance δ e i) x)≤
      ENNReal.ofReal (r/(r-1))*(∫⁻ x,g x^r)^(1/r)*
        (∫⁻ x,e 0 x^(r/(r-1)))^((r-1)/r) := by
  have hh:=varianceCost_le_snell δ hg hem he 0 n
  rw [varianceCost_sum δ hg hem 0 n] at hh
  simp only [Nat.zero_add] at hh
  apply hh.trans
  have hc:=Real.HolderConjugate.conjExponent hr
  have hH:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc
    (rotaSnell_measurable δ hg 0 n).aemeasurable (hem 0).aemeasurable
  have hnorm := ENNReal.rpow_le_rpow (rotaSnell_energy r δ hr hδ hg hB hgB hF n) (div_nonneg zero_le_one (by linarith : 0≤r))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one (by linarith : 0≤r)),←ENNReal.rpow_mul,
    show r*(1/r)=1 by field_simp [ne_of_gt (by linarith:0<r)],ENNReal.rpow_one] at hnorm
  rw [Real.conjExponent,show 1/(r/(r-1))=(r-1)/r by field_simp [ne_of_gt (by linarith:0<r-1),ne_of_gt (by linarith:0<r)]] at hH
  exact hH.trans (mul_le_mul_right' hnorm _)

end
end R245
#print axioms R245.varianceCost_bound
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def heatDuhamelCurve {d:ℕ} (T s:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):ℝ :=
  heatR s (heatG (T-s) f) x

def heatDuhamelRate {d:ℕ} (T s:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):ℝ :=
  heatR s (heatGradSq (T-s) f) x

lemma heatR_neg_actual {d:ℕ} (s:ℝ) (g:HeatSpace d→ℝ) (x:HeatSpace d):
    heatR s (fun y=>-g y) x= - heatR s g x := by
  by_cases hz:s=0
  · simp [heatR,hz]
  · simp only [heatR,if_neg hz,mul_neg,integral_neg]

lemma actualDuhamel_deriv {d:ℕ} (T s:ℝ) (hs:0<s) (ht:s<T)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    HasDerivAt (fun s=>heatDuhamelCurve T s f x) (2*heatDuhamelRate T s f x) s := by
  let t:=T-s
  have htp:0<t:=by dsimp [t]; linarith
  obtain ⟨M,hM,hb⟩:=heatG_bounded_all (by positivity:0<t/2) (by linarith:t/2≤3*t/2) hf
  have hball (v:ℝ) (hv:v∈Metric.ball s (t/2)) : T-v∈Icc (t/2) (3*t/2) := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hv
    dsimp [t] at *
    exact ⟨by linarith [hv.2],by linarith [hv.1]⟩
  have hder (v:ℝ) (hv:v∈Metric.ball s (t/2)) (y:HeatSpace d):
      HasDerivAt (fun v=>heatG (T-v) f y) (-heatGT (T-v) f y) v := by
    have h:= (heatG_time_deriv (T-v) (lt_of_lt_of_le (by positivity) (hball v hv).1) hf y).comp v
      ((hasDerivAt_const v T).sub (hasDerivAt_id v))
    simpa only [zero_sub,mul_neg,mul_one,Function.comp_def] using h
  have H:=evolving_heatR_deriv 1 s (by norm_num) hs
    (g:=fun v=>heatG (T-v) f) (gT:=fun v y=>-heatGT (T-v) f y)
    (fun v=>heatG_measurable _ hfm) (fun v=>(heatGT_measurable _ hfm).neg)
    (t/2) M M (by positivity) hM.le hM.le
    (fun v hv y=>(hb _ (hball v hv) y).1)
    (fun v hv y=>by rw [abs_neg]; exact (hb _ (hball v hv) y).2.1)
    hder x
  simp only [one_mul,heatR_neg_actual] at H
  have hBt (y:HeatSpace d):=hb t (by constructor <;> linarith : t∈Icc (t/2) (3*t/2)) y
  have hcomm:=heatR_time_commute s hs (heatG_measurable t hfm)
    (fun i=>heatG1_measurable t i hfm) (fun i=>heatG2_measurable t i hfm)
    M M M hM.le hM.le hM.le (fun y=>(hBt y).1) (fun i y=>((hBt y).2.2 i).1)
    (fun i y=>((hBt y).2.2 i).2) x
    (fun i y h=>heatG1_deriv t htp hf i y h)
    (fun i y h=>heatG2_deriv t htp hf i y h)
  rw [hcomm,heatR_finsetSum s hs.le Finset.univ _
    (fun i _=>heatG2_measurable t i hfm) M hM.le (fun i _ y=>((hBt y).2.2 i).2) x] at H
  have he:=heatF_subcaloric_identity (s/t) t (div_nonneg hs.le htp.le) htp hf hfm x
  have hst:s/t*t=s:=div_mul_cancel₀ _ (ne_of_gt htp)
  unfold heatFT heatF2 heatQReal at he
  rw [hst] at he
  have hh:(∑ i,heatR s (heatG2 t f i) x)-heatR s (heatGT t f) x=2*heatDuhamelRate T s f x:=by
    unfold heatDuhamelRate
    change (∑ i,heatR s (heatG2 t f i) x)-heatR s (heatGT t f) x=2*heatR s (heatGradSq t f) x
    have hring : (1+s/t)*(∑ i,heatR s (heatG2 t f i) x)-(s/t*(∑ i,heatR s (heatG2 t f i) x)+heatR s (heatGT t f) x) = (∑ i,heatR s (heatG2 t f i) x)-heatR s (heatGT t f) x := by ring
    rw [hring] at he
    exact he
  rw [←sub_eq_add_neg,hh] at H
  exact H

lemma heatGradSq_reflected_joint {d:ℕ} (T:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f):
    Measurable (fun sx:ℝ×HeatSpace d=>heatGradSq (T-sx.1) f sx.2) := by
  let hmap : ℝ×HeatSpace d→ℝ×HeatSpace d := fun sx=>(T-sx.1,sx.2)
  have hm1 : Measurable hmap :=
    (measurable_const.sub (measurable_fst : Measurable (Prod.fst : ℝ×HeatSpace d→ℝ))).prodMk measurable_snd
  let G : ℝ×HeatSpace d → ℝ := fun sx=>heatGradSq sx.1 f sx.2
  have hG : Measurable G := heatGradSq_joint_measurable hf
  have H : Measurable (G ∘ hmap) := hG.comp hm1
  have he : (fun sx:ℝ×HeatSpace d=>heatGradSq (T-sx.1) f sx.2)=G ∘ hmap:=rfl
  rw [he]
  exact H

lemma heatDuhamelRate_joint_measurable {d:ℕ} (T:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f):
    Measurable (fun sx:ℝ×HeatSpace d=>heatDuhamelRate T sx.1 f sx.2) := by
  let G : ℝ→HeatSpace d→ℝ := fun s=>heatGradSq (T-s) f
  have hm:Measurable (Function.uncurry G):=heatGradSq_reflected_joint T hf
  have H:=heatR_family_joint_measurable (d:=d) 1 (g:=G) hm
  change Measurable (fun sx:ℝ×HeatSpace d=>heatR sx.1 (G sx.1) sx.2)
  simpa only [one_mul] using H

lemma heatDuhamelRate_nonneg {d:ℕ} (T s:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):
    0≤heatDuhamelRate T s f x:=heatR_nonneg _ _ (fun y=>heatGradSq_nonneg _ _ _) _

/-- Actual normalized positive-time Duhamel identity for the quadratic heat
energy; the lower endpoint is strictly positive, so no artificial initial
kernel or continuity assumption is introduced. -/
theorem actualDuhamel_interval {d:ℕ} {T u v:ℝ} (hu:0<u) (huv:u≤v) (hv:v<T)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    heatDuhamelCurve T v f x-heatDuhamelCurve T u f x=
      2*(∫ s in Ioc u v,heatDuhamelRate T s f x) := by
  have ht:0<T-v:=by linarith
  obtain ⟨M,hM,hb⟩:=heat_complex_bounded_all ht (show T-v≤T-u by linarith) hf
  have hI : IntegrableOn (fun s=>heatDuhamelRate T s f x) (Ioc u v) := by
    have hconst:IntegrableOn (fun _:ℝ=>(d:ℝ)*M^2) (Ioc u v):=
      integrableOn_const (ne_of_lt measure_Ioc_lt_top)
    apply hconst.mono'
      ((heatDuhamelRate_joint_measurable T hfm).comp measurable_prodMk_right).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hts:T-s∈Icc (T-v) (T-u):=⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hbound (y:HeatSpace d):|heatGradSq (T-s) f y|≤(d:ℝ)*M^2:=by
      rw [abs_of_nonneg (heatGradSq_nonneg _ _ _)]
      unfold heatGradSq
      calc
        _ ≤ ∑ i:Fin d,M^2:=Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) ((hb _ hts y).2.2 i).1 _
        _ = _ := by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
    exact heatR_bounded s (hu.trans hs.1) (heatGradSq_measurable _ hfm) _ (by positivity) hbound x
  have H : (∫ s in u..v,2*heatDuhamelRate T s f x)=heatDuhamelCurve T v f x-heatDuhamelCurve T u f x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [uIcc_of_le huv] at hs
      exact actualDuhamel_deriv T s (hu.trans_le hs.1) (hs.2.trans_lt hv) hf hfm x
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2 (hI.const_mul 2)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le huv] at H
  exact H.symm

lemma heatPos_ofReal_nonneg {d:ℕ} (s:ℝ) (hs:0≤s) {g:HeatSpace d→ℝ}
    (hg:Measurable g) (hn:∀ x,0≤g x) (B:ℝ) (hB:0≤B) (hb:∀ x,|g x|≤B) (x:HeatSpace d):
    heatPos s (fun y=>ENNReal.ofReal (g y)) x=ENNReal.ofReal (heatR s g x):=by
  by_cases h:s=0
  · simp [h,heatPos_zero,heatR]
  have hsp:=lt_of_le_of_ne hs (Ne.symm h)
  unfold heatPos heatR
  simp only [if_neg h]
  rw [ofReal_integral_eq_lintegral_ofReal (heatR_bounded_integrable s hsp hg B hB hb x)
    (Eventually.of_forall fun y=>mul_nonneg (heatKernel_nonneg _ _ _) (hn y))]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_mul (heatKernel_nonneg _ _ _)]

end
end R245
#print axioms R245.actualDuhamel_interval
