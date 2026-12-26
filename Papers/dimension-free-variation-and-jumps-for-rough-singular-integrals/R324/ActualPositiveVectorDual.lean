import R324.ActualPositiveAnnulusVectorAboveTwo
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {I:Type*}[Fintype I]

lemma vectorPosSq_le_bound {f:I→Plane→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀i x,f i x≤B)(x:Plane):
    vectorPosSq f x≤(Fintype.card I:ℝ≥0∞)*B^2:=by
  unfold vectorPosSq
  exact (Finset.sum_le_sum (fun i _=>pow_le_pow_left' (hB i x) 2)).trans_eq (by simp [nsmul_eq_mul])
lemma vectorPosSq_coord_bound (f:I→Plane→ℝ≥0∞)(x:Plane)(i:I):
    f i x≤(vectorPosSq f x)^(1/2:ℝ):=by
  have h:(f i x)^2≤vectorPosSq f x:=Finset.single_le_sum (f:=fun j=>(f j x)^2) (fun _ _=>bot_le) (Finset.mem_univ i)
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one] at hh
  exact hh
lemma vectorPosSq_zero {f:I→Plane→ℝ≥0∞}{x:Plane}(h:vectorPosSq f x=0)(i:I):f i x=0:=by
  have hh:=vectorPosSq_coord_bound f x i
  rw [h,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] at hh
  exact le_antisymm hh bot_le
lemma ennreal_rpow_add_nonzero {a:ℝ≥0∞}(ha:a≠0)(ht:a≠⊤)(u v:ℝ):
    a^u*a^v=a^(u+v):=(ENNReal.rpow_add _ _ ha ht).symm

/-- Positive finite vector ℓ² duality on the actual Euclidean space,
using explicit bounded measurable norming tests on exhausting balls. -/
theorem actual_positive_vector_dual {f:I→Plane→ℝ≥0∞}(hmf:∀i,Measurable (f i))
    {B:ℝ≥0∞}(hBt:B≠⊤)(hB:∀i x,f i x≤B){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀(g:I→Plane→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤A)→
      (∫⁻x,∑i,f i x*g i x)≤D*(∫⁻x,(vectorPosSq g x)^(p/(p-1)/2))^(1/(p/(p-1)))):
    (∫⁻x,(vectorPosSq f x)^(p/2))≤D^p:=by
  let s:=p/(p-1)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let S:=vectorPosSq f
  let E:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*B^2
  have hEt:E≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hBt)
  have hSE:∀x,S x≤E:=vectorPosSq_le_bound hB
  have hmS:Measurable S:=vectorPosSq_measurable hmf
  have hSt:∀x,S x≠⊤:=fun x=>ne_top_of_le_ne_top hEt (hSE x)
  let U:=fun n:ℕ=>Metric.ball (0:Plane) (n+1:ℝ)
  have hAux:∀n,(∫⁻x in U n,(S x)^(p/2))≤D^p:=by
    intro n
    let g:I→Plane→ℝ≥0∞:=fun i x=>if x∈U n∧S x≠0 then f i x*(S x)^(p/2-1) else 0
    have hmG:∀i,Measurable (g i):=fun i=>
      Measurable.ite (MeasurableSet.inter measurableSet_ball (hmS (measurableSet_singleton (0:ℝ≥0∞)) |>.compl))
        ((hmf i).mul (hmS.pow_const (p/2-1))) measurable_const
    have hGb:∀i x,g i x≤E^((p-1)/2):=by
      intro i x
      unfold g
      split_ifs with hx
      · refine (mul_le_mul_right' (vectorPosSq_coord_bound f x i) _).trans ?_
        rw [ennreal_rpow_add_nonzero hx.2 (hSt x),show 1/2+(p/2-1)=(p-1)/2 by ring]
        exact ENNReal.rpow_le_rpow (hSE x) (by linarith)
      · exact bot_le
    let L:=∫⁻x in U n,(S x)^(p/2)
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=E^(p/2)*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEt) measure_ball_lt_top.ne
      · unfold L
        exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hSE x) (by positivity:p/2≥0))).trans_eq
          (by rw [lintegral_const,Measure.restrict_apply_univ])
    have hEq1:∀x,(∑i,f i x*g i x)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith)]
        · have he:∀i,f i x*g i x=(f i x)^2*(S x)^(p/2-1):=by
            intro i;unfold g;rw [if_pos ⟨hx,hz⟩];ring
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          calc
            _=(S x)^(1:ℝ)*(S x)^(p/2-1):=by rw [ENNReal.rpow_one]
            _=_:=by rw [ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
      · simp [g,hx]
    have hEq2:∀x,(vectorPosSq g x)^(s/2)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [vectorPosSq,g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith),
            ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
        · have he:∀i,(g i x)^2=(f i x)^2*(S x)^(p-2):=by
            intro i
            unfold g
            have hP:((S x)^(p/2-1))^2=(S x)^(p-2):=by
              rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
              congr 1
              norm_num
              ring
            rw [if_pos ⟨hx,hz⟩,mul_pow,hP]
          unfold vectorPosSq
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          have hPow:S x*(S x)^(p-2)=(S x)^(p-1):=by
            calc
              _=(S x)^(1:ℝ)*(S x)^(p-2):=by rw [ENNReal.rpow_one]
              _=_:=by rw [ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
          rw [hPow,←ENNReal.rpow_mul,show (p-1)*(s/2)=p/2 by unfold s;field_simp [show p-1≠0 by linarith] <;> ring]
      · simp [g,hx,vectorPosSq,ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
    have hP:=hTest g hmG ⟨E^((p-1)/2),ENNReal.rpow_ne_top_of_nonneg (by linarith) hEt,hGb⟩
    change (∫⁻x,∑i,f i x*g i x)≤D*(∫⁻x,(vectorPosSq g x)^(s/2))^(1/s) at hP
    simp_rw [hEq1,hEq2] at hP
    have hMe:MeasurableSet (U n):=measurableSet_ball
    simp_rw [lintegral_indicator hMe] at hP
    change L≤D*L^(1/s) at hP
    exact ennreal_power_dual_absorb hp hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let V:=fun n:ℕ=>(U n).indicator (fun x=>(S x)^(p/2))
  have hmV:∀n,Measurable (V n):=fun n=>(hmS.pow_const (p/2)).indicator measurableSet_ball
  have hMv:Monotone V:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [V,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [V,indicator_of_notMem hx];exact bot_le
  have he:∀x,(S x)^(p/2)=⨆n,V n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:Plane))
      have hx:x∈U n:=by change dist x (0:Plane)<(n:ℝ)+1;linarith
      exact (show (S x)^(p/2)=V n x by unfold V;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>V k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [V,hx]
  change (∫⁻x,(S x)^(p/2))≤_
  simp_rw [he,lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold V
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n
end
end R324
