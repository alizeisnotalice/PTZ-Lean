import R245.ActualSquareDualCore
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def squareIntegral {d:ℕ} (lam:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) :=
    ∫⁻ t in Ioi (0:ℝ),actualQ lam t f x

lemma squareIntegral_measurable {d:ℕ} (lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f):
    Measurable (squareIntegral lam f) :=
  ((actualQ_joint_measurable lam hf).comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'

lemma squareOutputEnergy_eq_integral {d:ℕ} (p lam:ℝ) (f:HeatSpace d→ℂ):
    squareOutputEnergy p lam f=∫⁻ x,squareIntegral lam f x^(p/2) := by
  unfold squareOutputEnergy actualSquare squareIntegral
  simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]

theorem S1_dual_general {d:ℕ} (r:ℝ) (hr:1<r)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (hgF:(∫⁻ x,g x^r)≠⊤)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f):
    (∫⁻ x,g x*squareIntegral 1 f x)≤
      ENNReal.ofReal (r/(2*(r-1)))*(∫⁻ x,g x^r)^(1/r)*
      (complexInputEnergy (2*(r/(r-1))) f)^((r-1)/r) := by
  have he:(fun x=>g x*squareIntegral 1 f x)=(fun x=>⨆ n,heatTrunc g n x*squareIntegral 1 f x):=by
    funext x; rw [←ENNReal.iSup_mul,heatTrunc_iSup]
  rw [he]
  rw [lintegral_iSup (fun n=>(heatTrunc_measurable hg n).mul (squareIntegral_measurable 1 hfm))
    (fun i j hij x=>mul_le_mul_right' (heatTrunc_mono g hij x) _)]
  apply iSup_le
  intro n
  have htr:(∫⁻ x,heatTrunc g n x^r)≤∫⁻ x,g x^r:=
    lintegral_mono (fun x=>ENNReal.rpow_le_rpow (min_le_left _ _) (by linarith))
  apply (S1_dual_actual r hr (heatTrunc_measurable hg n) (B:=(n:ℝ)) (by positivity)
    (fun x=>by simpa [heatTrunc] using min_le_right (g x) (n:ℝ≥0∞))
    (ne_top_of_le_ne_top hgF htr) hf hfm).trans
  exact mul_le_mul_right' (mul_le_mul_left' (ENNReal.rpow_le_rpow htr (div_nonneg zero_le_one (by linarith))) _) _

lemma heatQ_aperture_semigroup {d:ℕ} (lam t:ℝ) (hla:1≤lam) (ht:0<t) {f:HeatSpace d→ℂ} (hfm:Measurable f)
    (x:HeatSpace d):
    actualQ lam t f x=heatPos ((lam-1)*t) (actualQ 1 t f) x := by
  unfold actualQ
  rw [one_mul,heatPos_semigroup ((lam-1)*t) t (mul_nonneg (sub_nonneg.mpr hla) ht.le) ht.le
    (heatGradSq_measurable t hfm).ennreal_ofReal,show (lam-1)*t+t=lam*t by ring]

lemma squareIntegral_dual_compare {d:ℕ} (lam:ℝ) (hla:1≤lam)
    {f:HeatSpace d→ℂ} (hfm:Measurable f)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g):
    (∫⁻ x,g x*squareIntegral lam f x)≤∫⁻ x,actualHeatMax g x*squareIntegral 1 f x := by
  have hswap (L:ℝ) {v:HeatSpace d→ℝ≥0∞} (hv:Measurable v):
      (∫⁻ x,v x*squareIntegral L f x)=∫⁻ t in Ioi (0:ℝ),∫⁻ x,v x*actualQ L t f x := by
    unfold squareIntegral
    have hh (x:HeatSpace d):v x*(∫⁻ t in Ioi (0:ℝ),actualQ L t f x)=
        ∫⁻ t in Ioi (0:ℝ),v x*actualQ L t f x := by
      have hm:Measurable (fun t=>actualQ L t f x):=
        (actualQ_joint_measurable L hfm).comp measurable_prodMk_right
      exact (lintegral_const_mul _ hm).symm
    simp_rw [hh]
    exact lintegral_lintegral_swap
      (f:=fun x t=>v x*actualQ L t f x)
      (((hv.comp measurable_fst).mul ((actualQ_joint_measurable L hfm).comp
        (measurable_snd.prodMk measurable_fst))).aemeasurable)
  rw [hswap lam hg,hswap 1 (actualHeatMax_measurable hg)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp_rw [heatQ_aperture_semigroup lam t hla ht hfm]
  have hQm:Measurable (actualQ 1 t f):=
    (actualQ_joint_measurable 1 hfm).comp (measurable_const.prodMk measurable_id)
  rw [heatPos_reversible _ hg hQm]
  apply lintegral_mono
  intro x
  change actualQ 1 t f x*heatPos ((lam-1)*t) g x≤actualHeatMax g x*actualQ 1 t f x
  rw [mul_comm (actualQ 1 t f x)]
  exact mul_le_mul_right' (heatPos_le_actualHeatMax _ (mul_nonneg (sub_nonneg.mpr hla) ht.le) hg x) _

theorem Slarge_dual {d:ℕ} (r lam:ℝ) (hr:1<r) (hla:1≤lam)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (hgF:(∫⁻ x,g x^r)≠⊤)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f):
    (∫⁻ x,g x*squareIntegral lam f x)≤
      ENNReal.ofReal ((r/(r-1))^2/2)*(∫⁻ x,g x^r)^(1/r)*
      (complexInputEnergy (2*(r/(r-1))) f)^((r-1)/r) := by
  have hm:=actualHeatMax_measurable hg
  have hE:=actualHeatMax_energy r hr hg hgF
  have hEfin:(∫⁻ x,actualHeatMax g x^r)≠⊤:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) hgF) hE
  apply (squareIntegral_dual_compare lam hla hfm hg).trans
  apply (S1_dual_general r hr hm hEfin hf hfm).trans
  have hnorm:=ENNReal.rpow_le_rpow hE (div_nonneg zero_le_one (by linarith : 0≤r))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one (by linarith : 0≤r)),
    ←ENNReal.rpow_mul,show r*(1/r)=1 by field_simp [ne_of_gt (by linarith : 0<r)],ENNReal.rpow_one] at hnorm
  have he:ENNReal.ofReal ((r/(r-1))^2/2)=ENNReal.ofReal (r/(2*(r-1)))*ENNReal.ofReal (r/(r-1)) := by
    rw [←ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)),show (r/(r-1))^2/2=r/(2*(r-1))*(r/(r-1)) by field_simp [ne_of_gt (by linarith:0<r-1)] <;> ring]
  rw [he]
  calc
    _≤ENNReal.ofReal (r/(2*(r-1)))*(ENNReal.ofReal (r/(r-1))*(∫⁻ x,g x^r)^(1/r))*
      (complexInputEnergy (2*(r/(r-1))) f)^((r-1)/r) :=
      mul_le_mul_right' (mul_le_mul_left' hnorm _) _
    _=_:=by ac_rfl

lemma lintegral_time_double {G:ℝ→ℝ≥0∞} (hG:Measurable G):
    (∫⁻ t in Ioi (0:ℝ),G t)=2*(∫⁻ t in Ioi (0:ℝ),G (2*t)) := by
  let H:ℝ→ℝ≥0∞:=(Ioi (0:ℝ)).indicator G
  have hHm:Measurable H:=hG.indicator measurableSet_Ioi
  have hmap:Measurable (fun t:ℝ=>2*t):=measurable_const.mul measurable_id
  have he:(∫⁻ t,H t)=2*(∫⁻ t,H (2*t)) := by
    have hscale: (2:ℝ≥0∞) • Measure.map (fun t:ℝ=>2*t) volume=volume:=by
      convert Real.smul_map_volume_mul_left (a:=(2:ℝ)) (by norm_num) using 1
      norm_num
    calc
      _ = ∫⁻ t,H t ∂((2:ℝ≥0∞) • Measure.map (fun t:ℝ=>2*t) volume):=by rw [hscale]
      _ = 2*(∫⁻ t,H t ∂Measure.map (fun t:ℝ=>2*t) volume):=by rw [lintegral_smul_measure];rfl
      _ = _ :=by rw [lintegral_map hHm hmap]
  have hH : (fun t:ℝ=>H (2*t))=(Ioi (0:ℝ)).indicator (fun t=>G (2*t)):=by
    funext t
    unfold H
    by_cases ht:0<t
    · rw [Set.indicator_of_mem (show 2*t∈Ioi (0:ℝ) by change 0<2*t; positivity),
          Set.indicator_of_mem (show t∈Ioi (0:ℝ) from ht)]
    · rw [Set.indicator_of_notMem (show 2*t∉Ioi (0:ℝ) by change ¬0<2*t; linarith),
          Set.indicator_of_notMem (show t∉Ioi (0:ℝ) from ht)]
  simp only [hH] at he
  change (∫⁻ t,(Ioi (0:ℝ)).indicator G t)=2*(∫⁻ t,(Ioi (0:ℝ)).indicator (fun t=>G (2*t)) t) at he
  rw [lintegral_indicator measurableSet_Ioi,lintegral_indicator measurableSet_Ioi] at he
  exact he

lemma squareIntegral_double_aperture {d:ℕ} (lam:ℝ) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    squareIntegral lam f x≤2*squareIntegral (2*lam+1) f x := by
  unfold squareIntegral
  have hm : Measurable (fun t:ℝ=>actualQ lam t f x):=(actualQ_joint_measurable lam hfm).comp measurable_prodMk_right
  rw [lintegral_time_double hm]
  apply mul_le_mul_left'
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have he:=heatGradSq_semigroup_Jensen t ht hf hfm x
  have h1 : ∀ y:HeatSpace d,ENNReal.ofReal (heatGradSq (2*t) f y)≤actualQ 1 t f y :=
    heatGradSq_semigroup_Jensen t ht hf hfm
  unfold actualQ at *
  simp only [one_mul] at h1
  apply (heatPos_mono _ h1 x).trans_eq
  rw [heatPos_semigroup _ _ (mul_nonneg hla (mul_nonneg (by norm_num) ht.le)) ht.le (heatGradSq_measurable t hfm).ennreal_ofReal,
    show lam*(2*t)+t=(2*lam+1)*t by ring]

theorem Sany_dual {d:ℕ} (r lam:ℝ) (hr:1<r) (hla:0≤lam)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (hgF:(∫⁻ x,g x^r)≠⊤)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f):
    (∫⁻ x,g x*squareIntegral lam f x)≤
      ENNReal.ofReal ((r/(r-1))^2)*(∫⁻ x,g x^r)^(1/r)*
      (complexInputEnergy (2*(r/(r-1))) f)^((r-1)/r) := by
  have h:=Slarge_dual r (2*lam+1) hr (by linarith) hg hgF hf hfm
  have h1:(∫⁻ x,g x*squareIntegral lam f x)≤2*(∫⁻ x,g x*squareIntegral (2*lam+1) f x):=by
    rw [←lintegral_const_mul _ (hg.mul (squareIntegral_measurable _ hfm))]
    apply lintegral_mono
    intro x
    calc _≤g x*(2*squareIntegral (2*lam+1) f x):=mul_le_mul_left' (squareIntegral_double_aperture lam hla hf hfm x) _
      _=_:=by ac_rfl
  apply h1.trans
  have he : 2*ENNReal.ofReal ((r/(r-1))^2/2)=ENNReal.ofReal ((r/(r-1))^2):=by
    rw [←show ENNReal.ofReal (2:ℝ)=2 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    congr 1; ring
  simpa only [←mul_assoc,he] using mul_le_mul_left' h (2:ℝ≥0∞)

end
end R245
#print axioms R245.Sany_dual
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma ennreal_absorb_power {A K:ℝ≥0∞} (hA:A≠⊤) {q:ℝ} (hq:1<q)
    (h:A≤K*A^((q-1)/q)):A≤K^q := by
  by_cases hz:A=0
  · simp [hz]
  have hq0:0<q:=by linarith
  have hs:0<(q-1)/q:=div_pos (by linarith) hq0
  have hpow0 : A^((q-1)/q)≠0:=fun h=>hz ((ENNReal.rpow_eq_zero_iff_of_pos hs).1 h)
  have hpowtop : A^((q-1)/q)≠⊤:=ENNReal.rpow_ne_top_of_nonneg hs.le hA
  have he:A^(1/q)*A^((q-1)/q)=A:=by
    rw [←ENNReal.rpow_add_of_nonneg (1/q) ((q-1)/q) (div_nonneg zero_le_one hq0.le) hs.le,
      show 1/q+(q-1)/q=1 by field_simp [ne_of_gt hq0] <;> ring,ENNReal.rpow_one]
  have hh:A^(1/q)≤K:=(ENNReal.mul_le_mul_right hpow0 hpowtop).mp (he.trans_le h)
  have hh':=(ENNReal.rpow_le_rpow hh hq0.le)
  rw [←ENNReal.rpow_mul,show 1/q*q=1 by field_simp [ne_of_gt hq0],ENNReal.rpow_one] at hh'
  exact hh'

def energyCut {d:ℕ} (U:HeatSpace d→ℝ≥0∞) (n:ℕ) :=
    (Metric.closedBall (0:HeatSpace d) (n:ℝ)).indicator (fun x=>min (U x) (n:ℝ≥0∞))

lemma energyCut_measurable {d:ℕ} {U:HeatSpace d→ℝ≥0∞} (hU:Measurable U) (n:ℕ):
    Measurable (energyCut U n):=(hU.min measurable_const).indicator measurableSet_closedBall

lemma energyCut_le {d:ℕ} (U:HeatSpace d→ℝ≥0∞) (n:ℕ) (x:HeatSpace d):
    energyCut U n x≤U x := by
  unfold energyCut
  by_cases hx:x∈Metric.closedBall (0:HeatSpace d) (n:ℝ)
  · rw [indicator_of_mem hx]; exact min_le_left _ _
  · rw [indicator_of_notMem hx]; simp

lemma energyCut_mono {d:ℕ} (U:HeatSpace d→ℝ≥0∞):Monotone (energyCut U) := by
  intro n m hnm x
  unfold energyCut
  by_cases hx:x∈Metric.closedBall (0:HeatSpace d) (n:ℝ)
  · have hx':x∈Metric.closedBall (0:HeatSpace d) (m:ℝ):=Metric.closedBall_subset_closedBall (by exact_mod_cast hnm) hx
    rw [indicator_of_mem hx,indicator_of_mem hx']; exact min_le_min le_rfl (by exact_mod_cast hnm)
  · rw [indicator_of_notMem hx]; simp

lemma energyCut_iSup {d:ℕ} (U:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):
    (⨆ n,energyCut U n x)=U x := by
  apply le_antisymm (iSup_le (fun n=>energyCut_le U n x)) _
  obtain ⟨N,hN⟩:=exists_nat_gt ‖x‖
  have h (n:ℕ):min (U x) (n:ℝ≥0∞)≤energyCut U (max n N) x:=by
    unfold energyCut
    rw [indicator_of_mem]
    · exact min_le_min le_rfl (by exact_mod_cast (le_max_left n N))
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact hN.le.trans (by exact_mod_cast (le_max_right n N))
  rw [←heatTrunc_iSup U x]
  exact iSup_le fun n=>(h n).trans (le_iSup (fun n=>energyCut U n x) (max n N))

lemma energyCut_power_finite {d:ℕ} (U:HeatSpace d→ℝ≥0∞) (n:ℕ) {q:ℝ} (hq:0<q):
    (∫⁻ x,energyCut U n x^q)≠⊤ := by
  have htop:((n:ℝ≥0∞)^q)*volume (Metric.closedBall (0:HeatSpace d) (n:ℝ))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.natCast_ne_top n))
      ((isCompact_closedBall _ _).measure_ne_top)
  apply ne_top_of_le_ne_top htop
  calc
      _ ≤ ∫⁻ x,(Metric.closedBall (0:HeatSpace d) (n:ℝ)).indicator (fun _=>(n:ℝ≥0∞)^q) x:=by
        apply lintegral_mono
        intro x
        change ((Metric.closedBall (0:HeatSpace d) (n:ℝ)).indicator (fun y=>min (U y) (n:ℝ≥0∞)) x)^q≤(Metric.closedBall (0:HeatSpace d) (n:ℝ)).indicator (fun _=>(n:ℝ≥0∞)^q) x
        by_cases hx:x∈Metric.closedBall (0:HeatSpace d) (n:ℝ)
        · rw [indicator_of_mem hx,indicator_of_mem hx]
          exact ENNReal.rpow_le_rpow (min_le_right _ _) hq.le
        · rw [indicator_of_notMem hx,indicator_of_notMem hx,ENNReal.zero_rpow_of_pos hq]
      _ = _ :=lintegral_indicator_const measurableSet_closedBall _

/-- Genuine positive dualization on Euclidean Lebesgue measure, by bounded
finite-support dual tests and monotone convergence. -/
theorem energy_from_dual {d:ℕ} (q:ℝ) (hq:1<q) {U:HeatSpace d→ℝ≥0∞} (hU:Measurable U)
    (K:ℝ≥0∞)
    (h:∀ g:HeatSpace d→ℝ≥0∞,Measurable g→(∫⁻ x,g x^(q/(q-1)))≠⊤→
          (∫⁻ x,g x*U x)≤K*(∫⁻ x,g x^(q/(q-1)))^((q-1)/q)):
    (∫⁻ x,U x^q)≤K^q := by
  have hq0:0<q:=by linarith
  have hq1:0<q-1:=by linarith
  simp_rw [←energyCut_iSup U,ennreal_iSup_rpow _ hq0]
  rw [lintegral_iSup (fun n=>(energyCut_measurable hU n).pow_const q)
    (fun i j hij x=>ENNReal.rpow_le_rpow (energyCut_mono U hij x) hq0.le)]
  apply iSup_le
  intro n
  let V:=energyCut U n
  let g:=fun x=>V x^(q-1)
  have hVm:Measurable V:=energyCut_measurable hU n
  have he (x:HeatSpace d):g x^(q/(q-1))=V x^q:=by
    unfold g
    rw [←ENNReal.rpow_mul,show (q-1)*(q/(q-1))=q by field_simp [ne_of_gt hq1]]
  have hfin:(∫⁻ x,V x^q)≠⊤:=energyCut_power_finite U n hq0
  have hgfin:(∫⁻ x,g x^(q/(q-1)))≠⊤:=by simp_rw [he];exact hfin
  have hh:=h g (hVm.pow_const _) hgfin
  simp_rw [he] at hh
  have hA:(∫⁻ x,V x^q)≤∫⁻ x,g x*U x:=by
    apply lintegral_mono
    intro x
    have he' : V x^q=g x*V x:=by
      unfold g
      calc V x^q=V x^((q-1)+1):=by congr 1;ring
        _=V x^(q-1)*V x^((1:ℝ)):=ENNReal.rpow_add_of_nonneg (q-1) 1 hq1.le zero_le_one
        _=_:=by rw [ENNReal.rpow_one]
    change V x^q≤g x*U x
    rw [he']
    exact mul_le_mul_left' (energyCut_le U n x) _
  exact ennreal_absorb_power hfin hq (hA.trans hh)

/-- All-aperture dimension-free p>2 bound for true Gaussian gradients,
with explicit (non-optimized) operator bound p/2. -/
theorem actual_pgt2_L1 {d:ℕ} (p lam:ℝ) (hp:2<p) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (hfin:complexInputEnergy p f<⊤):
    squareOutputEnergy p lam f≤ENNReal.ofReal (p/2)^p*complexInputEnergy p f := by
  let q:=p/2
  let r:=q/(q-1)
  have hq:1<q:=by dsimp[q];linarith
  have hq1:0<q-1:=by linarith
  have hr:1<r:=(one_lt_div hq1).2 (by linarith)
  have hrq:r/(r-1)=q:=by
    dsimp [r]
    field_simp [ne_of_gt hq1,ne_of_gt (by linarith : 0<q)]
    <;>ring
  have hqr: (r-1)/r=1/q:=by dsimp [r]; field_simp [ne_of_gt hq1,ne_of_gt (by linarith:0<q)] <;> ring
  have hqr':1/r=(q-1)/q:=by dsimp [r]; field_simp [ne_of_gt hq1,ne_of_gt (by linarith:0<q)]
  let K:=ENNReal.ofReal (q^2)*complexInputEnergy p f^(1/q)
  have hdual (g:HeatSpace d→ℝ≥0∞) (hg:Measurable g) (hgfin:(∫⁻ x,g x^(q/(q-1)))≠⊤):
      (∫⁻ x,g x*squareIntegral lam f x)≤K*(∫⁻ x,g x^(q/(q-1)))^((q-1)/q) := by
    have h:=Sany_dual r lam hr hla hg hgfin hf hfm
    rw [hrq,hqr,hqr',show 2*q=p by dsimp [q];ring] at h
    exact h.trans_eq (by unfold K r; ac_rfl)
  rw [squareOutputEnergy_eq_integral]
  apply (energy_from_dual q hq (squareIntegral_measurable lam hfm) K hdual).trans_eq
  unfold K
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,
    show 1/q*q=1 by field_simp [ne_of_gt (by linarith:0<q)],ENNReal.rpow_one,
    ENNReal.ofReal_pow (by linarith : 0≤q),←ENNReal.rpow_two,←ENNReal.rpow_mul,show 2*q=p by dsimp [q];ring]

theorem actual_pgt2 {d:ℕ} (p lam:ℝ) (hp:2<p) (hla:0≤lam):
    heatAdmissible d p lam (ENNReal.ofReal (p/2)) :=
  heatLp_extend p lam (by linarith) hla _ (fun f hm hi hF=>actual_pgt2_L1 p lam hp hla hi hm hF)
end
end R245
#print axioms R245.actual_pgt2
