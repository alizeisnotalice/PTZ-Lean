import R339.CSWZStickyAverage
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def stickyWindowL (m:ℕ):ℝ:=(2:ℝ)^(m+3)
def stickyWindowK (m:ℕ):ℝ:=2*stickyWindowL m
def stickyLocalC (m:ℕ):ℝ:=(7*stickyWindowK m)^m

lemma sticky_windowL_bound (m:ℕ):(m:ℝ)+3 ≤ stickyWindowL m:=by
  unfold stickyWindowL
  have H:(m+3:ℕ) ≤ 2^(m+3):=Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
  exact_mod_cast H

lemma sticky_windowK_pow (m:ℕ):stickyWindowK m=(dyScale (m+4))⁻¹:=by
  unfold stickyWindowK stickyWindowL
  rw [dyScale_inv_nat,show m+4=(m+3)+1 by omega,pow_succ]
  ring

lemma sticky_window_scale_eq (m p q:ℕ)(hqp:q ≤ p)(hK:m+4 ≤ q):
    windowScale (stickyWindowL m) (dyScale q)*dyScale p=dyScale (p-q+(m+4)):=by
  have hR:dyScale q=dyScale (m+4)*dyScale (q-(m+4)):=by rw [←dyScale_mul,Nat.add_sub_of_le hK]
  have hK':stickyWindowK m*dyScale q=dyScale (q-(m+4)):=by
    rw [sticky_windowK_pow m,hR,←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]
  have hQ:q-(m+4) ≤ p:=by omega
  have hP:p=(q-(m+4))+(p-q+(m+4)):=by omega
  unfold windowScale
  change (stickyWindowK m*dyScale q)⁻¹*dyScale p=_
  rw [hK']
  conv_lhs=> rw [hP,dyScale_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]

lemma sticky_window_threshold {m:ℕ}{r R σ:ℝ}(hr:0 < r)(hR:0 < R)(hσ:0 ≤ σ)(hσm:σ ≤ m):
    (windowScale (stickyWindowL m) R*r)^(-σ) ≤ stickyLocalC m*(R/r)^σ/(7:ℝ)^m:=by
  let K:=stickyWindowK m
  have hL:=sticky_windowL_bound m
  have hK:1 ≤ K:=by unfold K stickyWindowK;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hA:windowScale (stickyWindowL m) R*r=(K*(R/r))⁻¹:=by
    unfold windowScale K stickyWindowK
    field_simp [hr.ne',hR.ne',show stickyWindowL m≠0 by linarith [sticky_windowL_bound m,Nat.cast_nonneg (α:=ℝ) m]]  <;>  ring
  have hKR:0≤K*(R/r):=mul_nonneg (by linarith) (div_nonneg hR.le hr.le)
  rw [hA,Real.inv_rpow hKR,←Real.rpow_neg hKR,neg_neg,Real.mul_rpow (show 0 ≤ K by linarith) (div_nonneg hR.le hr.le)]
  have H:K^σ ≤ K^m:=by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hK hσm
  refine (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (div_nonneg hR.le hr.le) _)).trans_eq ?_
  unfold stickyLocalC K
  rw [mul_pow]
  field_simp [show (7:ℝ)^m≠0 by positivity]  <;>  ring

lemma sticky_window_threshold_large {m q:ℕ}{r σ:ℝ}(hr:0 < r)(hq:q < m+4)(hσ:0 ≤ σ)(hσm:σ ≤ m):
    r^(-σ) ≤ stickyLocalC m*(dyScale q/r)^σ:=by
  let K:=stickyWindowK m
  let R:=dyScale q
  have hK:1 ≤ K:=by unfold K stickyWindowK;linarith [sticky_windowL_bound m,Nat.cast_nonneg (α:=ℝ) m]
  have hKR:1 ≤ K*R:=by
    unfold K
    rw [sticky_windowK_pow]
    have H:dyScale (m+4) ≤ R:=dyScale_le _ _ hq.le
    exact (by rw [←inv_mul_cancel₀ (dyScale_pos (m+4)).ne'];exact mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (dyScale_pos (m+4)).le))
  have hP:K^σ ≤ K^m:=by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hK hσm
  have hKR':1 ≤ (K*R)^σ:=Real.one_le_rpow hKR hσ
  have HH:r^(-σ) ≤ (K*R)^σ*r^(-σ):=by simpa using mul_le_mul_of_nonneg_right hKR' (Real.rpow_nonneg hr.le _)
  calc
    _ ≤ (K*R)^σ*r^(-σ):=HH
    _=K^σ*(R/r)^σ:=by rw [Real.mul_rpow (show 0 ≤ K by linarith) (dyScale_pos q).le,Real.div_rpow (dyScale_pos q).le hr.le,Real.rpow_neg hr.le];ring
    _ ≤ K^m*(R/r)^σ:=mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (div_nonneg (dyScale_pos q).le hr.le) _)
    _ ≤ stickyLocalC m*(R/r)^σ:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (div_nonneg (dyScale_pos q).le hr.le) _)
      unfold stickyLocalC
      exact pow_le_pow_left₀ (by linarith) (by nlinarith only [hK,show K=stickyWindowK m by rfl]) _

/-- Quantitative local bad expectation at every pair of actual dyadic
scales, from a previous true global theorem. This covers both short
physical windows and the large radius end, without hidden regularity. -/
theorem sticky_local_pair_eventually {k m:ℕ}{s t σ e η b:ℝ}(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)
    (he:0 < e)(hη:0 < η)(hb:0 ≤ b)(hbη:b < η*e)
    (J0:ℕ)(H:∀j ≥ J0,StickyAverageAt k m j s t σ e):
    ∃J:ℕ,∀j ≥ J,∀p q:ℕ,q ≤ p → p ≤ j → dyScale p/dyScale q ≤ (dyScale j)^η → 
    ∀(P:Finset (Param (k+m)))(μ:Param (k+m) → ℝ),
      (∀x∈P,x∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)) → 
    ∀{I:Type}(center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ),
      F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → 
      (∀i∈F,∀a,|center i a| ≤ 1) → (∀i∈F,(cells i).Nonempty) → 
      (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) → 
      WeightedIndexedLiteralSpread j cells F ν s ((dyScale j)^(-b)) → 
      (∑i∈F,ν i*finiteMass (highFiberSet P (center i) (dyScale p) (dyScale q)
        (stickyLocalC m*(dyScale q/dyScale p)^σ)) μ) ≤ 
        (stickyWindowK m)^t*(dyScale j)^(η*e-b):=by
  have hTail:∀ᶠ j:ℕ in atTop,(7:ℝ)^(k+m)*(dyScale j)^(η*e-b) ≤ 1:=
    (((dyScale_pos_power_zero (sub_pos.mpr hbη)).const_mul ((7:ℝ)^(k+m))).eventually
      (gt_mem_nhds (by simp:(7:ℝ)^(k+m)*0 < 1))).mono (fun _ h=>h.le)
  have hSmall:∀ᶠ j:ℕ in atTop,(dyScale j)^η < dyScale J0:=(dyScale_pos_power_zero hη).eventually (gt_mem_nhds (dyScale_pos J0))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hTail.and hSmall)
  refine ⟨J,?_⟩
  intro j hj p q hqp hpj hRatio P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  let r:=dyScale p
  let R:=dyScale q
  let K:=stickyWindowK m
  let M:=stickyLocalC m*(R/r)^σ
  have hδ:=dyScale_pos j
  have hδ1:=dyScale_le_one j
  have hr:=dyScale_pos p
  have hR:=dyScale_pos q
  have hrδ:=dyScale_le _ _ hpj
  have hrR:=dyScale_le _ _ hqp
  have hR1:=dyScale_le_one q
  have hL:=sticky_windowL_bound m
  have hK:1 ≤ K:=by unfold K stickyWindowK;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hRratio:r ≤ δ^η:=by
    calc
      _=(r/R)*R:=by field_simp [hR.ne']
      _ ≤ δ^η*1:=mul_le_mul hRatio hR1 hR.le (Real.rpow_nonneg hδ.le _)
      _=_:=mul_one _
  have hConst:(7:ℝ)^(k+m)*δ^(-b) ≤ (δ^η)^(-e):=by
    have H0:(7:ℝ)^(k+m)*δ^(η*e-b) ≤ 1:=(hJ j hj).1
    have H1:=mul_le_mul_of_nonneg_right H0 (Real.rpow_nonneg hδ.le (-η*e))
    rw [mul_assoc,←Real.rpow_add hδ,show η*e-b + -η*e = -b by ring,one_mul] at H1
    rw [←Real.rpow_mul hδ.le,show η*(-e)= -η*e by ring]
    exact H1
  have hC0a:δ^(-b) ≤ (7:ℝ)^(k+m)*δ^(-b):=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=k+m) (show 1 ≤ (7:ℝ) by norm_num)) (Real.rpow_nonneg hδ.le (-b))
  have hC0:=hC0a.trans hConst
  have hC1:1 ≤ δ^(-b):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith: -b ≤ 0)
  by_cases hq:m+4 ≤ q
  · let a:=windowScale (stickyWindowL m) R
    let j':=p-q+(m+4)
    let δ':=dyScale j'
    have haE:a*r=δ':=sticky_window_scale_eq m p q hqp hq
    have hj'j:j' ≤ j:=by unfold j';omega
    have ha:0 < a:=window_scale_pos (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hR
    have hδ'η:δ' ≤ δ^η:=by
      have hE:a*r=(r/R)/K:=by unfold a windowScale K stickyWindowK;field_simp [show R≠0 from hR.ne',show r≠0 from hr.ne',show stickyWindowL m≠0 by linarith [sticky_windowL_bound m,Nat.cast_nonneg (α:=ℝ) m]] <;> ring
      rw [←haE,hE]
      exact (div_le_self (by positivity) hK).trans hRatio
    have hJ':J0 ≤ j':=by
      by_cases hn:J0≤j'
      · exact hn
      · exact False.elim (((dyScale_le _ _ (le_of_lt (lt_of_not_ge hn))).trans hδ'η).not_lt (hJ j hj).2)
    have hConst':(7:ℝ)^(k+m)*δ^(-b) ≤ δ'^(-e):=hConst.trans (Real.rpow_le_rpow_of_nonpos (dyScale_pos j') hδ'η (by linarith))
    have hM':δ'^(-σ) ≤ M/(7:ℝ)^m:=by rw [←haE];exact sticky_window_threshold hr hR hσ hσm
    have hAvg:=local_high_average_from_global hj'j hrδ hrR hL haE (Real.rpow_nonneg hδ.le (-b)) (Real.rpow_nonneg hδ.le (-b)) hConst'
      (hC0.trans (Real.rpow_le_rpow_of_nonpos (dyScale_pos j') hδ'η (by linarith))) hM' (H j' hJ')
      P μ hReg center cells F ν hF hν hMass hCenter hCells hCell hSpread
    have hP:=hReg.2.2 0 R 1 (hrδ.trans hrR) hR1
    rw [unit_closedPart_eq hBox] at hP
    have hPow:δ'^e ≤ δ^(η*e):=by rw [Real.rpow_mul hδ.le];exact Real.rpow_le_rpow (dyScale_pos j').le hδ'η he.le
    have hE:(1/R)^t*a^(-t)=K^t:=by
      have hInv:a⁻¹=K*R:=by unfold a windowScale K stickyWindowK;rw [inv_inv]
      rw [Real.rpow_neg ha.le,←Real.inv_rpow ha.le,hInv,Real.mul_rpow (show 0 ≤ K by linarith) hR.le]
      rw [one_div,Real.inv_rpow hR.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hR t)]
    calc
      _ ≤ (projectionCoverCount R P:ℝ)*a^(-t)*δ'^e:=hAvg
      _ ≤ δ^(-b)*(1/R)^t*a^(-t)*δ^(η*e):=
        mul_le_mul (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg ha.le _)) hPow (Real.rpow_nonneg (dyScale_pos j').le _) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (one_div_nonneg.mpr hR.le) _)) (Real.rpow_nonneg ha.le _))
      _=K^t*δ^(η*e-b):=by
        rw [show δ^(-b)*(1/R)^t*a^(-t)*δ^(η*e)=((1/R)^t*a^(-t))*(δ^(-b)*δ^(η*e)) by ring,hE,←Real.rpow_add hδ,show -b+η*e=η*e-b by ring]
  · have hJp:J0 ≤ p:=by
      by_cases hn:J0≤p
      · exact hn
      · exact False.elim (((dyScale_le _ _ (le_of_lt (lt_of_not_ge hn))).trans hRratio).not_lt (hJ j hj).2)
    have hReg':FiniteStickyRegular P μ r t (r^(-e)):=finite_regular_mono_constant hr (hC0.trans (Real.rpow_le_rpow_of_nonpos hr hRratio (by linarith)))
      (finite_regular_coarsen hrδ hReg)
    have hSp:WeightedIndexedLiteralSpread p cells F ν s (r^(-e)):=
      weightedIndexedSpread_mono_constant (hC0.trans (Real.rpow_le_rpow_of_nonpos hr hRratio (by linarith)))
        (weighted_indexed_coarsen cells F ν s _ hpj hSpread)
    have hAvg:=H p hJp P μ hBox hReg' center cells F ν hF hν hMass hCenter hCells
      (fun i hi θ hθ=> (hCell i hi θ hθ).trans hrδ) hSp
    have hM':r^(-σ) ≤ M:=sticky_window_threshold_large hr (lt_of_not_ge hq) hσ hσm
    have hSub:∀i∈F,highFiberSet P (center i) r R M⊆highFiberSet P (center i) r 1 (r^(-σ)):=by
      intro i hi x hx
      obtain ⟨hx,hxM⟩:=highFiberSet_mem.mp hx
      exact highFiberSet_mem.mpr ⟨hx,hM'.trans (hxM.trans (by exact_mod_cast fiberCount_mono_R (fun _ h=> h) (center i) x (P:=P) (Q:=P) (r:=r) hR1))⟩
    have hA:(∑i∈F,ν i*finiteMass (highFiberSet P (center i) r R M) μ) ≤ r^e:=
      (Finset.sum_le_sum fun i hi=> mul_le_mul_of_nonneg_left
        (finiteMass_mono (hSub i hi) (fun x hx=> hReg.1 x (highFiberSet_mem.mp hx).1)) (hν i hi)).trans hAvg
    calc
      _ ≤ r^e:=hA
      _ ≤ δ^(η*e):=by rw [Real.rpow_mul hδ.le];exact Real.rpow_le_rpow hr.le hRratio he.le
      _ ≤ δ^(η*e-b):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ K^t*δ^(η*e-b):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_rpow hK ht) (Real.rpow_nonneg hδ.le _)

end
end R339.CSWZ
