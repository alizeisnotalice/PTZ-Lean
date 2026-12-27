import Caloric.ActualEntropyElementary
import Caloric.ActualEntropyProxy

/-! A computable rational evaluator for the actual entropy integrals.
All rounding is directed and the soundness lemmas connect to the exact
real scalar functions in the manuscript. The final sum is separate. -/
namespace Caloric.Actual
open Set Real Finset MeasureTheory intervalIntegral
open scoped BigOperators ENNReal NNReal

def certPairSLo (n : ℕ) (r : ℚ) : ℚ :=
  certDown ((∑ k ∈ range 12, ((r+(k+1:ℕ)*26)*certSqrtHi (r+(k+1:ℕ)*26))⁻¹)
    +2/(26*certSqrtHi (r+n*26)))
def certPairSHi (n : ℕ) (r : ℚ) : ℚ :=
  certUp ((∑ k ∈ range 12, ((r+(k+1:ℕ)*26)*certSqrtLo (r+(k+1:ℕ)*26))⁻¹)
    +2/(26*certSqrtLo (r+n*26)))

def certSHiOK (n : ℕ) (r : ℚ) : Prop :=
  (∀ k:Fin 12,0<certSqrtLo (r+(k.val+1:ℕ)*26)) ∧ 0<certSqrtLo (r+n*26)
instance (n : ℕ) (r : ℚ) : Decidable (certSHiOK n r) := by
  unfold certSHiOK;infer_instance

lemma certPairSLo_le {n : ℕ} (hn : 1≤n) {r : ℚ} (hr : -1≤r) :
    (certPairSLo n r:ℝ)≤pairS n (r:ℝ) := by
  have hr' : (-1:ℝ)≤r := by exact_mod_cast hr
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  let R (k : ℕ) : ℚ := r+k*26
  have hp (k : ℕ) (hk : 1≤k) : 0<R k := by
    have hk' : (1:ℚ)≤k := by exact_mod_cast hk
    unfold R;linarith
  have hroot (k : ℕ) (hk : 1≤k) := (certSqrt_encloses (R k) (hp k hk).le).2
  have hR (k:ℕ) : (R k:ℝ)=(r:ℝ)+(k:ℝ)*pairSpacing := by
    unfold R pairSpacing;push_cast;rfl
  unfold certPairSLo
  have hD := certDown_le ((∑ k ∈ range 12,(R (k+1)*certSqrtHi (R (k+1)))⁻¹)+2/(26*certSqrtHi (R n)))
  have hD' : ((certDown ((∑ k ∈ range 12,(R (k+1)*certSqrtHi (R (k+1)))⁻¹)
      +2/(26*certSqrtHi (R n)))):ℝ)≤
      (((∑ k ∈ range 12,(R (k+1)*certSqrtHi (R (k+1)))⁻¹)+2/(26*certSqrtHi (R n))):ℚ) := by exact_mod_cast hD
  change (certDown ((∑ k ∈ range 12,(R (k+1)*certSqrtHi (R (k+1)))⁻¹)
      +2/(26*certSqrtHi (R n))):ℝ)≤_
  apply hD'.trans
  push_cast
  unfold pairS
  apply add_le_add
  · apply sum_le_sum
    intro k hk
    have hK : 1≤k+1 := by omega
    have hRpos : (0:ℝ)<R (k+1) := by exact_mod_cast hp _ hK
    have hB := hroot (k+1) hK
    unfold pairPower
    rw [←hR]
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hB hRpos.le
  · rw [←hR]
    apply div_le_div_of_nonneg_left (by norm_num)
    · have hpos : (0:ℝ)<R n := by exact_mod_cast hp n hn
      exact mul_pos (by norm_num [pairSpacing]) (sqrt_pos.2 hpos)
    · exact mul_le_mul_of_nonneg_left (hroot n hn) (by norm_num [pairSpacing])

lemma certPairSHi_ge {n : ℕ} (hn : 1≤n) {r : ℚ} (hr : -1≤r) (hOK:certSHiOK n r) :
    pairS n (r:ℝ)≤(certPairSHi n r:ℝ) := by
  let R (k : ℕ) : ℚ := r+k*26
  have hp (k : ℕ) (hk : 1≤k) : 0<R k := by
    have hk' : (1:ℚ)≤k := by exact_mod_cast hk
    unfold R;linarith
  have hroot (k : ℕ) (hk : 1≤k) := (certSqrt_encloses (R k) (hp k hk).le).1
  have hR (k:ℕ) : (R k:ℝ)=(r:ℝ)+(k:ℝ)*pairSpacing := by
    unfold R pairSpacing;push_cast;rfl
  have hD := le_certUp ((∑ k ∈ range 12,(R (k+1)*certSqrtLo (R (k+1)))⁻¹)
      +2/(26*certSqrtLo (R n)))
  have hD' : ((((∑ k ∈ range 12,(R (k+1)*certSqrtLo (R (k+1)))⁻¹)
      +2/(26*certSqrtLo (R n))):ℚ):ℝ)≤
      (certUp ((∑ k ∈ range 12,(R (k+1)*certSqrtLo (R (k+1)))⁻¹)
      +2/(26*certSqrtLo (R n))):ℝ) := by exact_mod_cast hD
  unfold certPairSHi
  change _≤(certUp ((∑ k ∈ range 12,(R (k+1)*certSqrtLo (R (k+1)))⁻¹)
      +2/(26*certSqrtLo (R n))):ℝ)
  apply le_trans _ hD'
  push_cast
  unfold pairS
  apply add_le_add
  · apply sum_le_sum
    intro k hk
    have hK : 1≤k+1 := by omega
    have hRpos : (0:ℝ)<R (k+1) := by exact_mod_cast hp _ hK
    have hL : (0:ℝ)<certSqrtLo (R (k+1)) := by
      have h := hOK.1 ⟨k,mem_range.1 hk⟩
      change 0<certSqrtLo (R (k+1)) at h
      exact_mod_cast h
    have hB := hroot (k+1) hK
    unfold pairPower
    rw [←hR]
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hB hRpos.le
  · rw [←hR]
    have hL : (0:ℝ)<certSqrtLo (R n) := by
      have h := hOK.2
      change 0<certSqrtLo (R n) at h
      exact_mod_cast h
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num [pairSpacing]) hL)
    exact mul_le_mul_of_nonneg_left (hroot n hn) (by norm_num [pairSpacing])

def certPairB : ℚ := 1/2^18
def certEtaHi : ℚ :=
  2*certPairSHi 12 (-1)/(3*certPiLo)+
    16*certPairB^2/certPiLo^3*(1/25^2+1/(26*25))
def certCapHi : ℚ := certUp (1/(1-certEtaHi))

lemma certEtaHi_ge (h0:certSHiOK 12 (-1)) : pairEta≤(certEtaHi:ℝ) := by
  have hs := certPairSHi_ge (n:=12) (by norm_num) (r:=-1) (by norm_num) h0
  have hp := pairS_pos (n:=12) (by norm_num) (r:=-1) (by norm_num)
  have hn : (0:ℝ)<certPiLo := by exact_mod_cast certPiLo_pos
  have hB : (certPairB:ℝ)=pairWidth := by norm_num [certPairB,pairWidth]
  unfold certEtaHi pairEta
  push_cast
  rw [hB]
  apply add_le_add
  · calc
      _≤2*(certPairSHi 12 (-1):ℝ)/(3*π) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)
      _≤_ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ)≤2) (hp.le.trans hs))
        (by positivity) (mul_le_mul_of_nonneg_left certPiLo_le (by norm_num))
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ hn.le certPiLo_le _

lemma certCapHi_ge (h0:certSHiOK 12 (-1)) (h1:certEtaHi<1) :
    pairEta<1 ∧ pairCap≤(certCapHi:ℝ) := by
  have he := certEtaHi_ge h0
  have h1' : (certEtaHi:ℝ)<1 := by exact_mod_cast h1
  have hp := he.trans_lt h1'
  refine ⟨hp,?_⟩
  unfold pairCap certCapHi
  have hD := le_certUp (1/(1-certEtaHi))
  have hD' : (1/(1-(certEtaHi:ℝ)))≤(certUp (1/(1-certEtaHi)):ℝ) := by exact_mod_cast hD
  rw [one_div] at hD'
  exact (inv_anti₀ (by linarith : 0<1-(certEtaHi:ℝ)) (by linarith)).trans hD'

def certJLo (v : ℚ) : ℚ := certDown ((v⁻¹-atanCertHi v⁻¹)/certPiHi)
def certJHi (v : ℚ) : ℚ := certUp ((v⁻¹-atanCertLo v⁻¹)/certPiLo)

lemma certJ_bounds {v : ℚ} (hv : 0<v) (hL:0<certJLo v) :
    (certJLo v:ℝ)≤exteriorJ ((v:ℝ)^2) ∧ exteriorJ ((v:ℝ)^2)≤(certJHi v:ℝ) := by
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have he := exteriorJ_eq_inv_sqrt (r:=(v:ℝ)^2) (by positivity)
  rw [sqrt_sq hv'.le] at he
  obtain ⟨haL,haU⟩ := atanCert_bounds (x:=v⁻¹) (inv_nonneg.2 hv.le)
  push_cast at haL haU
  have hp1 : (0:ℝ)<certPiLo := by exact_mod_cast certPiLo_pos
  have hp2 : (0:ℝ)<certPiHi := by exact_mod_cast certPiHi_pos
  have h1 : 0<(certJLo v:ℝ) := by exact_mod_cast hL
  have hd := certDown_le ((v⁻¹-atanCertHi v⁻¹)/certPiHi)
  have hu := le_certUp ((v⁻¹-atanCertLo v⁻¹)/certPiLo)
  have hd' : (certJLo v:ℝ)≤((v:ℝ)⁻¹-(atanCertHi v⁻¹:ℝ))/(certPiHi:ℝ) := by exact_mod_cast hd
  have hu' : ((v:ℝ)⁻¹-(atanCertLo v⁻¹:ℝ))/(certPiLo:ℝ)≤(certJHi v:ℝ) := by exact_mod_cast hu
  have hn : 0≤(v:ℝ)⁻¹-(atanCertHi v⁻¹:ℝ) := by
    have hh := h1.trans_le hd'
    have hpos := (lt_div_iff₀ hp2).mp hh
    simpa only [zero_mul] using hpos.le
  have hn' : 0≤(v:ℝ)⁻¹-arctan (v:ℝ)⁻¹ :=
    (sub_pos.2 (arctan_lt_self (inv_pos.2 hv'))).le
  rw [he]
  constructor
  · exact hd'.trans ((div_le_div_of_nonneg_left hn pi_pos certPiHi_ge).trans
      (div_le_div_of_nonneg_right (by linarith) pi_pos.le))
  · exact ((div_le_div_of_nonneg_left hn' hp1 certPiLo_le).trans
      (div_le_div_of_nonneg_right (by linarith) hp1.le)).trans hu'

def certEndpointLo (v : ℚ) : ℚ :=
  certDown (certJLo v+(25/26:ℚ)*certPairSLo 13 (v^2)/(3*certPiHi))
def certEndpointHi (v : ℚ) : ℚ :=
  certUp (certCapHi*(certJHi v+certPairSHi 12 (v^2)/(3*certPiLo)))
def certPsiHi (x : ℚ) : ℚ :=
  certUp ((1+x)*logCertHi (1+x)+x*logCertHi x)
def certDriftHi (v : ℚ) : ℚ :=
  certUp (max 0 (-2-logCertLo (certJLo v*(1+certJLo v))))

def certEndpointOK (v : ℚ) : Prop :=
  0<v ∧ 0<certJLo v ∧ 0≤certPairSLo 13 (v^2) ∧ certSHiOK 12 (v^2) ∧
  logCertOK (certEndpointLo v) ∧ logCertOK (1+certEndpointLo v) ∧
  logCertOK (certEndpointHi v) ∧ logCertOK (1+certEndpointHi v) ∧
  logCertOK (certJLo v*(1+certJLo v))
instance (v : ℚ) : Decidable (certEndpointOK v) := by unfold certEndpointOK;infer_instance

lemma certEndpoint_encloses (hC:certSHiOK 12 (-1)) (hE:certEtaHi<1)
    {v : ℚ} (hV:certEndpointOK v) :
    (certEndpointLo v:ℝ)≤pairLo ((v:ℝ)^2) ∧ pairHi ((v:ℝ)^2)≤(certEndpointHi v:ℝ) := by
  obtain ⟨hv,hj,hS0,hSOK,hlogL,hlogL1,hlogH,hlogH1,hlogJ⟩ := hV
  obtain ⟨hEta,hCap⟩ := certCapHi_ge hC hE
  obtain ⟨hjL,hjH⟩ := certJ_bounds hv hj
  have hR : (-1:ℚ)≤v^2 := by nlinarith [sq_nonneg v]
  have hsL := certPairSLo_le (n:=13) (by norm_num) hR
  have hsH := certPairSHi_ge (n:=12) (by norm_num) hR hSOK
  push_cast at hsL hsH
  have hS0' : (0:ℝ)≤certPairSLo 13 (v^2) := by exact_mod_cast hS0
  have hx := certDown_le (certJLo v+(25/26:ℚ)*certPairSLo 13 (v^2)/(3*certPiHi))
  have hy := le_certUp (certCapHi*(certJHi v+certPairSHi 12 (v^2)/(3*certPiLo)))
  have hx' : (certEndpointLo v:ℝ)≤(certJLo v:ℝ)+
      (25/26:ℝ)*(certPairSLo 13 (v^2):ℝ)/(3*(certPiHi:ℝ)) := by
    have hh : (certEndpointLo v:ℝ)≤((certJLo v+(25/26:ℚ)*certPairSLo 13 (v^2)/(3*certPiHi)):ℚ) := by exact_mod_cast hx
    push_cast at hh
    exact hh
  have hy' : (certCapHi:ℝ)*((certJHi v:ℝ)+
      (certPairSHi 12 (v^2):ℝ)/(3*(certPiLo:ℝ)))≤(certEndpointHi v:ℝ) := by exact_mod_cast hy
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hpL : (0:ℝ)<certPiLo := by exact_mod_cast certPiLo_pos
  have hpH : (0:ℝ)<certPiHi := by exact_mod_cast certPiHi_pos
  have hj0 := exteriorJ_pos (r:=(v:ℝ)^2) (by positivity)
  have hs0 := pairS_pos (n:=12) (by norm_num) (r:=(v:ℝ)^2) (by nlinarith [sq_nonneg (v:ℝ)])
  have hSHi : (0:ℝ)<certPairSHi 12 (v^2) := hs0.trans_le hsH
  have hCL : 0≤pairCap := zero_le_one.trans (pairCap_ge_one hEta)
  unfold pairLo pairHi
  constructor
  · apply hx'.trans
    apply add_le_add hjL
    calc
      _≤(25/26:ℝ)*(certPairSLo 13 (v^2):ℝ)/(3*π) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left certPiHi_ge (by norm_num))
      _≤_ := by
        have he : 1-1/pairSpacing=(25/26:ℝ) := by norm_num [pairSpacing]
        rw [he]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsL (by norm_num)) (by positivity)
  · apply le_trans _ hy'
    have hB : 0≤exteriorJ ((v:ℝ)^2)+pairS 12 ((v:ℝ)^2)/(3*π) :=
      add_nonneg hj0.le (div_nonneg hs0.le (by positivity))
    apply mul_le_mul hCap _ hB (hCL.trans hCap)
    apply add_le_add hjH
    calc
      _≤(pairS 12 ((v:ℝ)^2))/(3*(certPiLo:ℝ)) :=
        div_le_div_of_nonneg_left hs0.le (by positivity)
          (mul_le_mul_of_nonneg_left certPiLo_le (by norm_num))
      _≤_ := div_le_div_of_nonneg_right hsH (by positivity)

lemma certPsiHi_ge {x : ℚ} (h0:logCertOK x) (h1:logCertOK (1+x)) :
    pairPsi (x:ℝ)≤(certPsiHi x:ℝ) := by
  have h0p : (0:ℝ)<x := by exact_mod_cast h0.1
  have h0' := (logCert_bounds h0).2
  have h1' := (logCert_bounds h1).2
  push_cast at h1'
  have hD := le_certUp ((1+x)*logCertHi (1+x)+x*logCertHi x)
  have hD' : (1+(x:ℝ))*(logCertHi (1+x):ℝ)+(x:ℝ)*(logCertHi x:ℝ)≤(certPsiHi x:ℝ) := by exact_mod_cast hD
  unfold pairPsi
  exact (add_le_add (mul_le_mul_of_nonneg_left h1' (by positivity))
    (mul_le_mul_of_nonneg_left h0' h0p.le)).trans hD'

lemma certDriftHi_ge {v : ℚ} (hV:certEndpointOK v) :
    pairDrift ((v:ℝ)^2)≤(certDriftHi v:ℝ) := by
  obtain ⟨hv,hj,hs,hSOK,hL,hL1,hH,hH1,hjlog⟩ := hV
  have hJL := (certJ_bounds hv hj).1
  have hj' : (0:ℝ)<certJLo v := by exact_mod_cast hj
  have hJ := hj'.trans_le hJL
  have h1 : (certJLo v:ℝ)*(1+(certJLo v:ℝ))≤
      exteriorJ ((v:ℝ)^2)*(1+exteriorJ ((v:ℝ)^2)) :=
    mul_le_mul hJL (by linarith) (by positivity) hJ.le
  have hl := Real.log_le_log (by positivity) h1
  have h2 := (logCert_bounds hjlog).1
  push_cast at h2
  have hD := le_certUp (max 0 (-2-logCertLo (certJLo v*(1+certJLo v))))
  have hD' : max (0:ℝ) (-2-(logCertLo (certJLo v*(1+certJLo v)):ℝ))≤(certDriftHi v:ℝ) := by exact_mod_cast hD
  unfold pairDrift
  exact (max_le_max le_rfl (by linarith [h2.trans hl])).trans hD'

def certPanelEntropy (v w : ℚ) : ℚ :=
  (w^2-v^2)*max (certPsiHi (certEndpointLo w)) (certPsiHi (certEndpointHi v))
def certPanelDrift (v w : ℚ) : ℚ := (w^2-v^2)*certDriftHi w

theorem actual_cert_entropy_panel (hC:certSHiOK 12 (-1)) (hE:certEtaHi<1)
    {v w : ℚ} (hV:certEndpointOK v) (hW:certEndpointOK w) (hvw:v≤w) :
    (∫ r in ((v:ℝ)^2)..((w:ℝ)^2),pairProxy r)≤(certPanelEntropy v w:ℝ) := by
  have hp : (0:ℝ)<v := by exact_mod_cast hV.1
  have hp' : (0:ℝ)<w := by exact_mod_cast hW.1
  have hVW : (v:ℝ)^2≤(w:ℝ)^2 :=
    pow_le_pow_left₀ hp.le (by exact_mod_cast hvw) _
  obtain ⟨hEta,hCap⟩ := certCapHi_ge hC hE
  obtain ⟨hL,hU⟩ := certEndpoint_encloses hC hE hV
  obtain ⟨hL',hU'⟩ := certEndpoint_encloses hC hE hW
  have hL0 : (0:ℝ)≤certEndpointLo w := by exact_mod_cast hW.2.2.2.2.1.1.le
  have hU0 : (0:ℝ)≤certEndpointHi v := by exact_mod_cast hV.2.2.2.2.2.2.1.1.le
  have hPL := certPsiHi_ge hW.2.2.2.2.1 hW.2.2.2.2.2.1
  have hPH := certPsiHi_ge hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.1
  have hPoint (r:ℝ) (hr:r∈Icc ((v:ℝ)^2) ((w:ℝ)^2)) :
      pairProxy r≤max (certPsiHi (certEndpointLo w):ℝ)
        (certPsiHi (certEndpointHi v):ℝ) := by
    have hr0 : 0<r := (sq_pos_of_pos hp).trans_le hr.1
    have hLL := hL'.trans (pairLo_antitone hr0 hr.2)
    have hUU := (pairHi_antitone hEta (sq_pos_of_pos hp) hr.1).trans hU
    have hLU := pairLo_le_hi hEta hr0
    exact (max_le
      (pairPsi_convex.le_max_of_mem_Icc hL0 hU0 ⟨hLL,hLU.trans hUU⟩)
      (pairPsi_convex.le_max_of_mem_Icc hL0 hU0 ⟨hLL.trans hLU,hUU⟩)).trans
      (max_le_max hPL hPH)
  have hi := intervalIntegral.integral_mono_on hVW
    (pairProxy_integrable (sq_pos_of_pos hp) hVW)
    (intervalIntegrable_const (μ:=volume) (a:=(v:ℝ)^2) (b:=(w:ℝ)^2)) hPoint
  unfold certPanelEntropy
  push_cast
  simpa using hi

theorem actual_cert_drift_panel {v w : ℚ} (hV:certEndpointOK v) (hW:certEndpointOK w)
    (hvw:v≤w) :
    (∫ r in ((v:ℝ)^2)..((w:ℝ)^2),pairDrift r)≤(certPanelDrift v w:ℝ) := by
  have hp : (0:ℝ)<v := by exact_mod_cast hV.1
  have hVW : (v:ℝ)^2≤(w:ℝ)^2 := pow_le_pow_left₀ hp.le (by exact_mod_cast hvw) _
  have h := actual_drift_panel_integral (sq_pos_of_pos hp) hVW
  unfold certPanelDrift
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_left (certDriftHi_ge hW) (sub_nonneg.2 hVW))

end Caloric.Actual
