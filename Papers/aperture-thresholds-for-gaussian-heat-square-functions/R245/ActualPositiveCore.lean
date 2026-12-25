import R245.ActualSubcriticalEnergy
import R245.ActualPgt2Complete
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma weighted_extract_point {F G Q:ℝ≥0∞} {q:ℝ} (hq:0<q) (hq1:q<1)
    (hFG:F≤G) (hF:F≠⊤) (hW:F^(q-1)*Q≠⊤) :
    Q≤G^(1-q)*(F^(q-1)*Q) := by
  by_cases hz:F=0
  · subst F
    by_cases hQ:Q=0
    · simp [hQ]
    · exfalso; apply hW
      rw [ENNReal.zero_rpow_of_neg (by linarith:q-1<0),ENNReal.top_mul hQ]
  have he:F^(1-q)*F^(q-1)=1:=by
    rw [←ENNReal.rpow_add _ _ hz hF,show 1-q+(q-1)=0 by ring,ENNReal.rpow_zero]
  calc Q=F^(1-q)*(F^(q-1)*Q):=by rw [←mul_assoc,he,one_mul]
    _≤_:=mul_le_mul_right' (ENNReal.rpow_le_rpow hFG (by linarith)) _

def Fmajor {d:ℕ} (p0:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):ℝ≥0∞ :=
  (actualHeatMax (fun y=>‖f y‖ₑ^p0) x)^(2/p0)

def heatWeightedInt {d:ℕ} (q lam:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):ℝ≥0∞ :=
    ∫⁻ t in Ioi (0:ℝ),heatWeightedEn q lam t f x

lemma Fmajor_measurable {d:ℕ} (p0:ℝ) {f:HeatSpace d→ℂ} (hfm:Measurable f):
    Measurable (Fmajor p0 f):=(actualHeatMax_measurable (hfm.enorm.pow_const p0)).pow_const _

lemma heatWeightedInt_measurable {d:ℕ} (q lam:ℝ) {f:HeatSpace d→ℂ} (hfm:Measurable f):
    Measurable (heatWeightedInt q lam f):=
  ((heatWeightedEn_joint_measurable q lam hfm).comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'

lemma Fmajor_dom {d:ℕ} (p0 lam t:ℝ) (hp0:0<p0) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hfm:Measurable f) (hcomp:heatComparison p0 lam f) (x:HeatSpace d):
    heatFEn lam t f x≤Fmajor p0 f x :=
  (hcomp t ht x).trans (ENNReal.rpow_le_rpow
    (heatPos_le_actualHeatMax _ (by positivity) (hfm.enorm.pow_const _) x) (div_nonneg zero_le_two hp0.le))

lemma Fmajor_energy {d:ℕ} (p p0:ℝ) (hp0:0<p0) (hp0p:p0<p)
    {f:HeatSpace d→ℂ} (hfm:Measurable f) (hfin:complexInputEnergy p f<⊤):
    (∫⁻ x,Fmajor p0 f x^(p/2))≤ENNReal.ofReal ((p/p0)/(p/p0-1))^(p/p0)*complexInputEnergy p f := by
  have hr:1<p/p0:=(one_lt_div hp0).2 hp0p
  have he:(∫⁻ x,(‖f x‖ₑ^p0)^(p/p0))=complexInputEnergy p f:=by
    unfold complexInputEnergy
    simp_rw [←ENNReal.rpow_mul,show p0*(p/p0)=p by field_simp [ne_of_gt hp0]]
  have hF:(∫⁻ x,(‖f x‖ₑ^p0)^(p/p0))≠⊤:=by rw [he];exact hfin.ne
  have hh:=actualHeatMax_energy (p/p0) hr (hfm.enorm.pow_const p0) hF
  unfold Fmajor
  simp_rw [←ENNReal.rpow_mul,show 2/p0*(p/2)=p/p0 by ring]
  rwa [he] at hh

lemma heatWeighted_pointwise_extraction {d:ℕ} (q p0 lam:ℝ) (hq:0<q) (hq1:q<1)
    (hp0:0<p0) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hfm:Measurable f) (hcomp:heatComparison p0 lam f) (x:HeatSpace d)
    (hW:heatWeightedInt q lam f x≠⊤):
    squareIntegral lam f x≤(Fmajor p0 f x)^(1-q)*heatWeightedInt q lam f x := by
  let μ:Measure ℝ:=volume.restrict (Ioi (0:ℝ))
  have hm:Measurable (fun t=>heatWeightedEn q lam t f x):=
    (heatWeightedEn_joint_measurable q lam hfm).comp measurable_prodMk_right
  have hAE:∀ᵐ t ∂μ,heatWeightedEn q lam t f x<⊤:=ae_lt_top hm hW
  unfold squareIntegral heatWeightedInt
  rw [←lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [hAE,ae_restrict_mem measurableSet_Ioi] with t hWt ht
  exact weighted_extract_point hq hq1 (Fmajor_dom p0 lam t hp0 hla ht hfm hcomp x)
    ENNReal.ofReal_ne_top hWt.ne

lemma subcritical_holder {d:ℕ} (p p0 lam:ℝ) (hp:1<p) (hp2:p<2)
    (hp0:0<p0) (hp0p:p0<p) (hla:0≤lam) (heta:0<eta p lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (hfin:complexInputEnergy p f<⊤)
    (hcomp:heatComparison p0 lam f):
    squareOutputEnergy p lam f≤
      (ENNReal.ofReal ((p/p0)/(p/p0-1))^(p/p0)*complexInputEnergy p f)^(1-p/2)*
      ((ENNReal.ofReal (eta p lam))⁻¹*complexInputEnergy p f)^(p/2) := by
  let q:=p/2
  have hq:0<q:=by dsimp[q];linarith
  have hq1:q<1:=by dsimp[q];linarith
  have hE:=heatWeightedEn_global_energy p p0 lam hp hp2 hp0 hp0p hla heta hf hfm hcomp
  have hEfin:(∫⁻ x,heatWeightedInt q lam f x)≠⊤:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr heta))) hfin.ne) hE
  have hWAE := ae_lt_top (heatWeightedInt_measurable q lam hfm) hEfin
  rw [squareOutputEnergy_eq_integral]
  have hH:(∫⁻ x,squareIntegral lam f x^q)≤∫⁻ x,(Fmajor p0 f x^q)^(1-q)*heatWeightedInt q lam f x^q := by
    apply lintegral_mono_ae
    filter_upwards [hWAE] with x hx
    have hh:=ENNReal.rpow_le_rpow (heatWeighted_pointwise_extraction q p0 lam hq hq1 hp0 hla hfm hcomp x hx.ne) hq.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,←ENNReal.rpow_mul] at hh
    rw [←ENNReal.rpow_mul,show q*(1-q)=(1-q)*q by ring]
    exact hh
  apply hH.trans
  have hr:1<1/(1-q):=(one_lt_div (by linarith)).2 (by linarith)
  have hc:Real.HolderConjugate (1/(1-q)) (1/q):=by
    rw [Real.holderConjugate_iff]
    exact ⟨hr,by field_simp [ne_of_gt (by linarith:0<1-q),ne_of_gt hq] <;> ring⟩
  have hm:=Fmajor_measurable p0 hfm
  have hw:=heatWeightedInt_measurable q lam hfm
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc
    ((hm.pow_const q).pow_const (1-q)).aemeasurable ((hw.pow_const q).aemeasurable)
  change (∫⁻ x,(Fmajor p0 f x^q)^(1-q)*heatWeightedInt q lam f x^q)≤
    (∫⁻ x,((Fmajor p0 f x^q)^(1-q))^(1/(1-q)))^(1/(1/(1-q)))*
    (∫⁻ x,(heatWeightedInt q lam f x^q)^(1/q))^(1/(1/q)) at hh
  simp only [←ENNReal.rpow_mul,one_div,inv_inv] at hh
  rw [show q*(1-q)*(1-q)⁻¹=q by field_simp [ne_of_gt (by linarith:0<1-q)],
    mul_inv_cancel₀ (ne_of_gt hq)] at hh
  simp only [ENNReal.rpow_one] at hh
  simp_rw [←ENNReal.rpow_mul]
  apply hh.trans
  exact mul_le_mul (ENNReal.rpow_le_rpow (Fmajor_energy p p0 hp0 hp0p hfm hfin) (by linarith))
    (ENNReal.rpow_le_rpow hE hq.le) (zero_le _) (zero_le _)

def subcriticalConstant (p p0 lam:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal (((p/p0)/(p/p0-1))^((1-p/2)/p0)*(eta p lam)^(-(1/2:ℝ)))

lemma subcritical_constant_identity (p p0 lam:ℝ) (hp:1<p) (hp2:p<2) (hp0:0<p0) (hp0p:p0<p)
    (heta:0<eta p lam) (energy:ℝ≥0∞):
    (ENNReal.ofReal ((p/p0)/(p/p0-1))^(p/p0)*energy)^(1-p/2)*
      ((ENNReal.ofReal (eta p lam))⁻¹*energy)^(p/2)=subcriticalConstant p p0 lam ^ p*energy := by
  let r:=p/p0
  let q:=p/2
  have hr:1<r:=(one_lt_div hp0).2 hp0p
  have hq:0<q:=by dsimp[q];linarith
  have hq1:q<1:=by dsimp[q];linarith
  have hD:0<r/(r-1):=div_pos (by linarith) (by linarith)
  change (ENNReal.ofReal (r/(r-1))^r*energy)^(1-q)*((ENNReal.ofReal (eta p lam))⁻¹*energy)^q=_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤1-q),ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ←ENNReal.rpow_mul]
  have hinv:((ENNReal.ofReal (eta p lam))⁻¹)^q=(ENNReal.ofReal (eta p lam))^(-q):=by
    rw [ENNReal.inv_rpow,ENNReal.rpow_neg]
  rw [hinv]
  have hI:energy^(1-q)*energy^q=energy:=by rw [←ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq.le,show 1-q+q=1 by ring,ENNReal.rpow_one]
  calc
    _ = (ENNReal.ofReal (r/(r-1))^(r*(1-q))*(ENNReal.ofReal (eta p lam))^(-q))*(energy^(1-q)*energy^q) := by
      ac_rfl
    _ = (ENNReal.ofReal (r/(r-1))^(r*(1-q))*(ENNReal.ofReal (eta p lam))^(-q))*energy :=by rw [hI]
    _ = _ :=by
      unfold subcriticalConstant
      change _=(ENNReal.ofReal ((r/(r-1))^((1-q)/p0)*(eta p lam)^(-(1/2:ℝ))))^p*energy
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _),←ENNReal.ofReal_rpow_of_pos hD,
        ←ENNReal.ofReal_rpow_of_pos heta,ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
      simp_rw [←ENNReal.rpow_mul]
      rw [show (1-q)/p0*p=r*(1-q) by dsimp [r]; ring,
        show -(1/2:ℝ)*p= -q by dsimp[q]; ring]

theorem subcritical_upper_of_comparison {d:ℕ} (p p0 lam:ℝ) (hp:1<p) (hp2:p<2)
    (hla:0≤lam) (hp0lo:1+lam/(1+lam)<p0) (hp0p:p0<p)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (hfin:complexInputEnergy p f<⊤)
    (hcomp:heatComparison p0 lam f):
    squareOutputEnergy p lam f≤(subcriticalConstant p p0 lam)^p*complexInputEnergy p f := by
  have hp0:0<p0:=by have h:=div_nonneg hla (by linarith:0≤1+lam);linarith
  have heta:0<eta p lam:=(eta_pos_iff hp hp2).2 ((hypercontractivity_threshold_iff hp hp2 hla).1 (hp0lo.trans hp0p))
  exact (subcritical_holder p p0 lam hp hp2 hp0 hp0p hla heta hf hfm hfin hcomp).trans_eq
    (subcritical_constant_identity p p0 lam hp hp2 hp0 hp0p heta _)

end
end R245
#print axioms R245.subcritical_upper_of_comparison
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma heatR_joint_fixed_measurable {d:ℕ} {g:HeatSpace d→ℝ} (hg:Measurable g):
    Measurable (fun tx:ℝ×HeatSpace d=>heatR tx.1 g tx.2) := by
  have hh:Measurable (Function.uncurry (fun _:ℝ=>g)):=hg.comp measurable_snd
  simpa only [one_mul] using heatR_family_joint_measurable (d:=d) 1 (g:=fun _=>g) hh

lemma heatR_DK_joint_measurable {d:ℕ} (i:Fin d) {g:HeatSpace d→ℝ} (hg:Measurable g):
    Measurable (fun tx:ℝ×HeatSpace d=>heatR_DK tx.1 g i tx.2) := by
  let K: (ℝ×HeatSpace d)×HeatSpace d→ℝ := fun z=>heatDK z.1.1 i z.1.2 z.2
  have hK : Measurable K:=by dsimp[K]; unfold heatDK heatKernel heat1;fun_prop
  exact (hK.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma heatR_D2_joint_measurable {d:ℕ} (i:Fin d) {g:HeatSpace d→ℝ} (hg:Measurable g):
    Measurable (fun tx:ℝ×HeatSpace d=>heatR_D2 tx.1 g i tx.2) := by
  let K: (ℝ×HeatSpace d)×HeatSpace d→ℝ := fun z=>heatD2K z.1.1 i z.1.2 z.2
  have hK : Measurable K:=by dsimp[K]; unfold heatD2K heatKernel heat1;fun_prop
  exact (hK.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma heatR_Dt_joint_measurable {d:ℕ} {g:HeatSpace d→ℝ} (hg:Measurable g):
    Measurable (fun tx:ℝ×HeatSpace d=>heatR_Dt tx.1 g tx.2) := by
  let K: (ℝ×HeatSpace d)×HeatSpace d→ℝ := fun z=>heatDtK z.1.1 z.1.2 z.2
  have hK : Measurable K:=by dsimp[K]; unfold heatDtK heatKernel heat1 radiusSq;fun_prop
  exact (hK.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma kernel_bound_integral {d:ℕ} {K g:HeatSpace d→ℝ} (hK:Measurable K) (hg:Measurable g)
    (C M b:ℝ) (hC:0≤C) (hM:0≤M) (hb:0<b) (x:HeatSpace d)
    (hKb:∀ y,|K y|≤C*heatKernel d b x y) (hgb:∀ y,|g y|≤M):
    |∫ y,K y*g y|≤C*M := by
  have hdom:Integrable (fun y=>C*M*heatKernel d b x y):=(heatKernel_integrable _ _ hb).const_mul _
  have hbn (y:HeatSpace d):‖K y*g y‖≤C*M*heatKernel d b x y:=by
    rw [Real.norm_eq_abs,abs_mul]
    calc _≤(C*heatKernel d b x y)*M:=mul_le_mul (hKb y) (hgb y) (abs_nonneg _) (mul_nonneg hC (heatKernel_nonneg _ _ _))
      _=_:=by ring
  have hI:Integrable (fun y=>K y*g y):=hdom.mono' (hK.mul hg).aestronglyMeasurable (Eventually.of_forall hbn)
  calc
    _ ≤ ∫ y,‖K y*g y‖ :=norm_integral_le_integral_norm _
    _ ≤ ∫ y,C*M*heatKernel d b x y :=integral_mono hI.norm hdom hbn
    _ = _ :=by rw [integral_const_mul,heatKernel_mass _ _ hb,mul_one]

theorem heatR_bounded_derivs {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {g:HeatSpace d→ℝ} (hg:Measurable g) (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M):
    ∃ C:ℝ,0<C∧∀ t∈Icc a b,∀ x:HeatSpace d,
      |heatR t g x|≤C∧|heatR_Dt t g x|≤C∧∀ i:Fin d,
      |heatR_DK t g i x|≤C∧|heatR_D2 t g i x|≤C := by
  obtain ⟨D,hD,hDb⟩:=heatKernel_all_envelopes (d:=d) ha hab
  let C:=1+M+D*M
  have hC:0<C:=by dsimp[C];positivity
  have hMC:M≤C:=by dsimp[C]; nlinarith [mul_nonneg hD.le hM]
  have hDMC:D*M≤C:=by dsimp[C]; linarith
  refine ⟨C,hC,?_⟩
  intro t ht x
  have htp:=ha.trans_le ht.1
  have hb:0<2*b:=by linarith
  have hTm:Measurable (heatDtK t x):=by unfold heatDtK heatKernel heat1 radiusSq;fun_prop
  refine ⟨(heatR_bounded t htp hg M hM hgb x).trans hMC,?_,?_⟩
  · unfold heatR_Dt
    exact (kernel_bound_integral hTm hg D M _ hD.le hM hb x (fun y=>(hDb t ht x y).2.1) hgb).trans hDMC
  · intro i
    have hKm:Measurable (heatDK t i x):=by unfold heatDK heatKernel heat1;fun_prop
    have h2m:Measurable (heatD2K t i x):=by unfold heatD2K heatKernel heat1;fun_prop
    exact ⟨(kernel_bound_integral hKm hg D M _ hD.le hM hb x (fun y=>((hDb t ht x y).2.2 i).1) hgb).trans hDMC,
      (kernel_bound_integral h2m hg D M _ hD.le hM hb x (fun y=>((hDb t ht x y).2.2 i).2) hgb).trans hDMC⟩

lemma heatR_preserves_bounds {d:ℕ} (t:ℝ) (ht:0≤t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    {ε M:ℝ} (he:0≤ε) (hM:0≤M) (hgb:∀ y,ε≤g y∧g y≤M) (x:HeatSpace d):
    ε≤heatR t g x∧heatR t g x≤M := by
  by_cases hz:t=0
  · simpa [heatR,hz] using hgb x
  have htp:=lt_of_le_of_ne ht (Ne.symm hz)
  have hI:=heatR_bounded_integrable t htp hg M hM
    (fun y=>by rw [abs_of_nonneg (he.trans (hgb y).1)]; exact (hgb y).2) x
  unfold heatR
  rw [if_neg hz]
  constructor
  · calc ε=∫ y,ε*heatKernel d t x y:=by rw [integral_const_mul,heatKernel_mass _ _ htp,mul_one]
      _≤_:=integral_mono ((heatKernel_integrable t x htp).const_mul _) hI
        (fun y=>by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left (hgb y).1 (heatKernel_nonneg _ _ _))
  · calc
      _≤∫ y,M*heatKernel d t x y:=integral_mono hI ((heatKernel_integrable t x htp).const_mul M)
        (fun y=>by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hgb y).2 (heatKernel_nonneg _ _ _))
      _=M:=by rw [integral_const_mul,heatKernel_mass _ _ htp,mul_one]

lemma heatR_semigroup_nonnegative {d:ℕ} (s t:ℝ) (hs:0≤s) (ht:0≤t)
    {g:HeatSpace d→ℝ} (hg:Measurable g) (M:ℝ) (hM:0≤M) (hgb:∀ y,0≤g y∧g y≤M) (x:HeatSpace d):
    heatR s (heatR t g) x=heatR (s+t) g x := by
  have hgb' (y:HeatSpace d):|g y|≤M:=by rw [abs_of_nonneg (hgb y).1];exact (hgb y).2
  have hPt (y:HeatSpace d):0≤heatR t g y∧heatR t g y≤M:=heatR_preserves_bounds t ht hg le_rfl hM hgb y
  have htm:Measurable (heatR t g):=heatR_point_measurable t hg
  have hEt:=heatR_to_heatPos t ht hg (fun y=>(hgb y).1) M hM hgb'
  have hEs:=heatR_to_heatPos s hs htm (fun y=>(hPt y).1) M hM
    (fun y=>by rw [abs_of_nonneg (hPt y).1];exact (hPt y).2) x
  have hEst:=heatR_to_heatPos (s+t) (add_nonneg hs ht) hg (fun y=>(hgb y).1) M hM hgb' x
  simp_rw [hEt,heatPos_semigroup s t hs ht hg.ennreal_ofReal] at hEs
  exact ENNReal.ofReal_eq_ofReal_iff (heatR_nonneg _ _ (fun y=>(hPt y).1) x) (heatR_nonneg _ _ (fun y=>(hgb y).1) x) |>.mp (hEs.trans hEst.symm)

lemma coordinate_Lipschitz {d:ℕ} {g:HeatSpace d→ℝ} {g1:Fin d→HeatSpace d→ℝ}
    (M:ℝ) (hM:0≤M) (hb:∀ i x,|g1 i x|≤M)
    (hD:∀ i x h,HasDerivAt (fun h=>g (coordLine x i h)) (g1 i (coordLine x i h)) h)
    (x y:HeatSpace d):|g y-g x|≤(d:ℝ)*M*‖y-x‖ := by
  classical
  let z (s:Finset (Fin d)):HeatSpace d:=fun i=>if i∈s then y i else x i
  have hstep (s:Finset (Fin d)) (i:Fin d) (hi:i∉s):
      |g (z (insert i s))-g (z s)|≤M*|y i-x i| := by
    have he:z (insert i s)=coordLine (z s) i (y i-x i):=by
      funext j
      by_cases hj:j=i
      · subst j; simp [z,coordLine,hi]
      · simp [z,coordLine,hj,Ne.symm hj]
    rw [he,←coordLine_zero (z s) i]
    have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun h:ℝ=>g (coordLine (z s) i h))
      (f':=fun h=>g1 i (coordLine (z s) i h))
      (s:=Set.univ) (fun h _=>(hD i (z s) h).hasDerivWithinAt)
      (fun h _=>by rw[Real.norm_eq_abs]; exact hb i _) convex_univ (Set.mem_univ (0:ℝ))
      (Set.mem_univ (y i-x i))
    simpa [Real.norm_eq_abs] using hh
  have hsum (s:Finset (Fin d)):|g (z s)-g x|≤∑ i∈s,M*|y i-x i|:=by
    induction s using Finset.induction_on with
    | empty =>
      have he:z ∅=x:=by funext i; simp[z]
      simp [he]
    | insert i s hi ih =>
      calc
        _ ≤ |g (z (insert i s))-g (z s)|+|g (z s)-g x|:=by
          have hh:=abs_add_le (g (z (insert i s))-g (z s)) (g (z s)-g x)
          rwa [show g (z (insert i s))-g (z s)+(g (z s)-g x)=g (z (insert i s))-g x by ring] at hh
        _ ≤ _:=by rw [Finset.sum_insert hi]; exact add_le_add (hstep s i hi) ih
  have he:z Finset.univ=y:=by funext i; simp[z]
  have hh:=hsum Finset.univ
  rw [he] at hh
  apply hh.trans
  calc ∑ i:Fin d,M*|y i-x i| ≤∑ _:Fin d,M*‖y-x‖:=Finset.sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (y-x) i) hM
    _=_:=by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul];ring

lemma coordinate_Lipschitz_continuous {d:ℕ} {g:HeatSpace d→ℝ} {g1:Fin d→HeatSpace d→ℝ}
    (M:ℝ) (hM:0≤M) (hb:∀ i x,|g1 i x|≤M)
    (hD:∀ i x h,HasDerivAt (fun h=>g (coordLine x i h)) (g1 i (coordLine x i h)) h):
    Continuous g := by
  have hh:LipschitzWith ⟨(d:ℝ)*M,by positivity⟩ g:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H:=coordinate_Lipschitz M hM hb hD y x
    simpa [Real.dist_eq,dist_eq_norm] using H
  exact hh.continuous

lemma heatR_continuous_space {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M):
    Continuous (heatR t g) := by
  obtain ⟨C,hC,hb⟩:=heatR_bounded_derivs (a:=t) (b:=t) ht le_rfl hg M hM hgb
  exact coordinate_Lipschitz_continuous C hC.le (g1:=heatR_DK t g)
    (fun i x=>((hb t ⟨le_rfl,le_rfl⟩ x).2.2 i).1)
    (fun i x h=>coordDeriv_recenter i (fun x=>heatR_coord_kernel_deriv t ht hg M hM hgb x i) x h)

end
end R245
#print axioms R245.heatR_continuous_space
