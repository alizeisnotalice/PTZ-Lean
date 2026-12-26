import R324.ActualMassHolder
namespace R324
open MeasureTheory Set Filter Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3100000

lemma real_conjExponent_id {r:ℝ}(hr:1<r):1/r+1/(r/(r-1))=1:=by field_simp [show r≠0 by linarith,show r-1≠0 by linarith] <;> ring
lemma ennreal_power_dual_absorb {L D:ℝ≥0∞}{r:ℝ}(hr:1<r)(hL:L≠⊤)
    (h:L≤D*L^(1/(r/(r-1)))):L≤D^r:=by
  by_cases h0:L=0
  · simp [h0]
  let s:=r/(r-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  have hl:0<L^(1/s):=ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hL
  have hlt:L^(1/s)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hL
  have he:L^(1/r)*L^(1/s)=L:=by
    rw [←ENNReal.rpow_add _ _ h0 hL,show 1/r+1/s=1 from real_conjExponent_id hr,ENNReal.rpow_one]
  have h':L^(1/r)*L^(1/s)≤D*L^(1/s):=he.le.trans h
  have h1:L^(1/r)≤D:=(ENNReal.mul_le_mul_right hl.ne' hlt).1 h'
  have h2:=ENNReal.rpow_le_rpow h1 (by linarith:0≤r)
  rwa [←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:r≠0),ENNReal.rpow_one] at h2

/-- Actual positive L^r duality with bounded integrable real test functions.
Only boundedness of F is needed; no L^r integrability is postulated. -/
theorem actual_positive_dual_moment {F:Plane→ℝ≥0∞}(hmF:Measurable F){B:ℝ≥0∞}
    (hB:B≠⊤)(hFb:∀x,F x≤B){r:ℝ}(hr:1<r)(D:ℝ≥0∞)
    (hTest:∀(h:Plane→ℝ),Measurable h→Integrable h volume→(∀x,0≤h x)→(∃M:ℝ,∀x,h x≤M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤D*(∫⁻x,ENNReal.ofReal ((h x)^(r/(r-1))))^(1/(r/(r-1)))):
    (∫⁻x,(F x)^r)≤D^r:=by
  let s:=r/(r-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  let U:=fun n:ℕ=>Metric.ball (0:Plane) (n+1:ℝ)
  let f:=fun x=>(F x).toReal
  have hf:Measurable f:=hmF.ennreal_toReal
  have hf0:∀x,0≤f x:=fun _=>ENNReal.toReal_nonneg
  have hfB:∀x,f x≤B.toReal:=fun x=>ENNReal.toReal_mono hB (hFb x)
  have hFin:∀x,F x≠⊤:=fun x=>ne_top_of_le_ne_top hB (hFb x)
  have hAux:∀n,(∫⁻x in U n,(F x)^r)≤D^r:=by
    intro n
    let h:Plane→ℝ:=(U n).indicator (fun x=>f x^(r-1))
    have hm:Measurable h:=(hf.pow_const (r-1)).indicator measurableSet_ball
    have hn:∀x,0≤h x:=fun x=>by
      by_cases hx:x∈U n
      · rw [show h x=f x^(r-1) from indicator_of_mem hx _];positivity
      · rw [show h x=0 from indicator_of_notMem hx _]
    have hM:∀x,h x≤B.toReal^(r-1):=by
      intro x
      by_cases hx:x∈U n
      · rw [show h x=f x^(r-1) from indicator_of_mem hx _];exact Real.rpow_le_rpow (hf0 x) (hfB x) (by linarith)
      · rw [show h x=0 from indicator_of_notMem hx _];positivity
    have hi:Integrable h volume:=by
      apply (integrable_indicator_iff measurableSet_ball).2
      letI : IsFiniteMeasure (volume.restrict (U n)):=⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
      apply (integrable_const (B.toReal^(r-1))).mono' (hf.pow_const (r-1)).aestronglyMeasurable
      exact Eventually.of_forall fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _)]
        exact Real.rpow_le_rpow (hf0 x) (hfB x) (by linarith)
    let L:=∫⁻x in U n,(F x)^r
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=B^r*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB) measure_ball_lt_top.ne
      · unfold L
        refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hFb x) (by linarith:0≤r))).trans_eq ?_
        rw [lintegral_const,Measure.restrict_apply_univ]
    have hE1:(∫⁻x,F x*ENNReal.ofReal (h x))=L:=by
      have he:∀x,F x*ENNReal.ofReal (h x)=(U n).indicator (fun x=>(F x)^r) x:=by
        intro x
        by_cases hx:x∈U n
        · rw [show h x=f x^(r-1) from indicator_of_mem hx _,indicator_of_mem hx,
            ←ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith),show ENNReal.ofReal (f x)=F x from ENNReal.ofReal_toReal (hFin x)]
          have heq:(F x)*(F x)^(r-1)=(F x)^r:=by
            calc
              _=(F x)^(1:ℝ)*(F x)^(r-1):=by rw [ENNReal.rpow_one]
              _=(F x)^(1+(r-1)):=(ENNReal.rpow_add_of_nonneg 1 (r-1) (by norm_num) (by linarith)).symm
              _=_:=by congr 1;ring
          simpa using heq
        · rw [show h x=0 from indicator_of_notMem hx _,indicator_of_notMem hx,ENNReal.ofReal_zero,mul_zero]
      simp_rw [he]
      exact lintegral_indicator measurableSet_ball _
    have hE2:(∫⁻x,ENNReal.ofReal ((h x)^s))=L:=by
      have he:∀x,ENNReal.ofReal ((h x)^s)=(U n).indicator (fun x=>(F x)^r) x:=by
        intro x
        by_cases hx:x∈U n
        · rw [show h x=f x^(r-1) from indicator_of_mem hx _,indicator_of_mem hx,←Real.rpow_mul (hf0 x),
            show (r-1)*s=r by unfold s;field_simp [show r-1≠0 by linarith],
            ←ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith),show ENNReal.ofReal (f x)=F x from ENNReal.ofReal_toReal (hFin x)]
        · rw [show h x=0 from indicator_of_notMem hx _,indicator_of_notMem hx,Real.zero_rpow hs.ne',ENNReal.ofReal_zero]
      simp_rw [he]
      exact lintegral_indicator measurableSet_ball _
    have hP:=hTest h hm hi hn ⟨_,hM⟩
    rw [hE1,show (r/(r-1))=s from rfl,hE2] at hP
    exact ennreal_power_dual_absorb hr hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let V:=fun n:ℕ=>(U n).indicator (fun x=>(F x)^r)
  have hmV:∀n,Measurable (V n):=fun n=>(hmF.pow_const r).indicator measurableSet_ball
  have hMv:Monotone V:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [V,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [V,indicator_of_notMem hx];exact bot_le
  have he:∀x,(F x)^r=⨆n,V n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:Plane))
      have hx:x∈U n:=by change dist x (0:Plane)<(n:ℝ)+1;linarith
      exact (show (F x)^r=V n x by unfold V;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>V k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [V,hx]
  simp_rw [he]
  rw [lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold V
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n
end
end R324
