import R324.ActualHeatPairAdjoint
import R324.ActualPositiveAnnulusVectorAllP
import R324.ActualFiniteMinkowski
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def heatSqC (p:ℝ):ℝ≥0∞:=2*2^(p/2)*heatAdaptiveLpC p
lemma heatSqC_finite {p:ℝ}(hp:1<p):heatSqC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) (heatAdaptiveLpC_ne_top p)

theorem actual_heatPair_synthesis_Lp (u v:ℝ≥0)(huv:u≤v)(hv:v≤4*u)(S:Finset ℤ)
    (g:ℤ→Plane→ℂ)(hg:∀j,BoundedData volume (g j)){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (‖∑j∈S,heatPairDifference u v j (g j) x‖^p))≤
      (heatSqC (p/(p-1)))^(p/(p/(p-1)))*(∫⁻x,(∑j∈S,ENNReal.ofReal (‖g j x‖^2))^(p/2)):=by
  let s:=p/(p-1)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let F:=fun x=>∑j∈S,heatPairDifference u v j (g j) x
  have hF:BoundedData volume F:=BoundedData.sum_plane S _ (fun j=>(hg j).heatPair u v j)
  let A:=fun x=>(∑j∈S,ENNReal.ofReal (‖g j x‖^2))^(1/2:ℝ)
  let D:ℝ≥0∞:=(∫⁻x,(A x)^p)^(1/p)*(heatSqC s)^(1/s)
  have hmA:Measurable A:=(Finset.measurable_sum _ (fun j _=>((hg j).1.norm.pow_const (2:ℕ)).ennreal_ofReal)).pow_const _
  have hD:∀h:Plane→ℂ,BoundedData volume h→ENNReal.ofReal ‖∫x,F x*conj (h x)‖≤
      D*(∫⁻x,ENNReal.ofReal (‖h x‖^s))^(1/s):=by
    intro h hh
    obtain ⟨hmh,hih,N,hN,hBh⟩:=hh
    let e:=fun j=>heatPairDifference u v j h
    have he:∀j,BoundedData volume (e j):=fun j=>(show BoundedData volume h from ⟨hmh,hih,N,hN,hBh⟩).heatPair _ _ _
    let B:=fun x=>(∑j∈S,ENNReal.ofReal (‖e j x‖^2))^(1/2:ℝ)
    have hmB:Measurable B:=(Finset.measurable_sum _ (fun j _=>((he j).1.norm.pow_const (2:ℕ)).ennreal_ofReal)).pow_const _
    have hI:∀j,Integrable (fun x=>heatPairDifference u v j (g j) x*conj (h x)):=by
      intro j
      simpa only [mul_comm,Function.comp_apply] using ((hg j).heatPair u v j).2.1.bdd_mul (Complex.continuous_conj.measurable.comp hmh).aestronglyMeasurable ⟨N,fun x=>by simpa using hBh x⟩
    have hI':∀j,Integrable (fun x=>g j x*conj (e j x)):=by
      intro j
      obtain ⟨hm,hi,M,hM,hBb⟩:=he j
      simpa only [mul_comm,Function.comp_apply] using (hg j).2.1.bdd_mul (Complex.continuous_conj.measurable.comp hm).aestronglyMeasurable ⟨M,fun x=>by simpa using hBb x⟩
    have hSwap:(∫x,F x*conj (h x))=∫x,∑j∈S,g j x*conj (e j x):=by
      unfold F
      simp_rw [Finset.sum_mul]
      rw [integral_finset_sum _ (fun j _=>hI j),integral_finset_sum _ (fun j _=>hI' j)]
      apply Finset.sum_congr rfl
      intro j hj
      exact actual_heatPair_pairing u v j (hg j) ⟨hmh,hih,N,hN,hBh⟩
    rw [hSwap,ofReal_norm_eq_enorm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hPt:∀x,‖∑j∈S,g j x*conj (e j x)‖ₑ≤A x*B x:=by
      intro x
      rw [←ofReal_norm_eq_enorm]
      refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      simp_rw [norm_mul,Complex.norm_conj,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _)]
      have hC:=vectorPosSq_cauchy (fun (j:↥S) x=>ENNReal.ofReal ‖g j.val x‖) (fun (j:↥S) x=>ENNReal.ofReal ‖e j.val x‖) x
      unfold vectorPosSq at hC
      simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)] at hC
      have h1:(∑j:↥S,ENNReal.ofReal ‖g j.val x‖*ENNReal.ofReal ‖e j.val x‖)=
          ∑j∈S,ENNReal.ofReal ‖g j x‖*ENNReal.ofReal ‖e j x‖:=Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal ‖g j x‖*ENNReal.ofReal ‖e j x‖)
      have h2:(∑j:↥S,ENNReal.ofReal (‖g j.val x‖^2))=∑j∈S,ENNReal.ofReal (‖g j x‖^2):=Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖g j x‖^2))
      have h3:(∑j:↥S,ENNReal.ofReal (‖e j.val x‖^2))=∑j∈S,ENNReal.ofReal (‖e j x‖^2):=Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖e j x‖^2))
      rw [h1,h2,h3] at hC
      exact hC
    refine (lintegral_mono hPt).trans ?_
    have hHold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hp) hmA.aemeasurable hmB.aemeasurable
    change (∫⁻x,A x*B x)≤(∫⁻x,(A x)^p)^(1/p)*(∫⁻x,(B x)^s)^(1/s) at hHold
    refine hHold.trans ?_
    have hSq:=actual_heatPairDifference_square_Lp u v huv hv S hmh hih hBh hs
    have hB' : (∫⁻x,(B x)^s)≤heatSqC s*(∫⁻x,ENNReal.ofReal (‖h x‖^s)):=by
      unfold B heatSqC
      simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*s=s/2 by ring]
      exact hSq
    refine (mul_le_mul_left' (ENNReal.rpow_le_rpow hB' (by positivity)) _).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D
    ring
  have hEst:=actual_complex_scalar_dual hF.1 hF.2.2.choose_spec.2 hp D hD
  refine hEst.trans_eq ?_
  unfold D A
  simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,mul_comm]
  congr 2
  ring
end
end R324
