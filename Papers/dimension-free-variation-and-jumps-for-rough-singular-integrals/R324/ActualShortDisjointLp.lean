import R324.ActualLlogLShortLp
import R324.ActualShortErrorVariation
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma actual_radial_interval_absolute {a:ℝ→ℂ}(ha:Measurable a){u v:ℝ}(hu:1≤u):
    ENNReal.ofReal ‖weightedRadialIntegral a u v‖≤∫⁻t in Ioc u v,ENNReal.ofReal ‖a t‖:=by
  unfold weightedRadialIntegral
  rw [ofReal_norm_eq_enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  rw [←ofReal_norm_eq_enorm,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [ht.1])]
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤1*‖a t‖:=mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hu.trans ht.1.le)) (norm_nonneg _)
    _=_:=one_mul _
lemma actual_radial_disjoint_abs_sum {a:ℝ→ℂ}(ha:Measurable a){I:Type*}(T:Finset I)(u v:I→ℝ)
    (hU:∀i∈T,1≤u i)(hV:∀i∈T,v i≤2)
    (hDis:Set.PairwiseDisjoint (↑T:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈T,ENNReal.ofReal ‖weightedRadialIntegral a (u i) (v i)‖≤∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal ‖a t‖:=by
  refine (Finset.sum_le_sum (fun i hi=>actual_radial_interval_absolute ha (hU i hi))).trans ?_
  rw [←lintegral_biUnion_finset hDis (fun _ _=>measurableSet_Ioc)]
  refine lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
  intro t ht
  obtain ⟨i,hi,hit⟩:=Set.mem_iUnion₂.mp ht
  exact ⟨(hU i hi).trans_lt hit.1,hit.2.trans (hV i hi)⟩
lemma ennreal_square_sum_le_square_total {I:Type*}(S:Finset I)(a:I→ℝ≥0∞):∑i∈S,(a i)^2≤(∑i∈S,a i)^2:=by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    refine (add_le_add_left ih _).trans ?_
    calc
      _≤a i^2+(∑j∈S,a j)^2+2*a i*(∑j∈S,a j):=le_self_add
      _=_:=by ring
theorem actual_short_physical_shell_abs_square {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    (j:ℤ)(x:Plane){I:Type*}(T:Finset I)(u v:I→ℝ)
    (hU:∀i∈T,(2:ℝ)^j≤u i)(hV:∀i∈T,v i≤(2:ℝ)^(j+1))(hUV:∀i∈T,u i≤v i)
    (hDis:Set.PairwiseDisjoint (↑T:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈T,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (u i) (v i) x‖^2)≤(shortAbsAmplitude K ((2:ℝ)^j) f x)^2:=by
  let R:ℝ:=(2:ℝ)^j
  have hR:0<R:=by unfold R;positivity
  have hR2:(2:ℝ)^(j+1)=2*R:=by unfold R;rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one];ring
  let U:=fun i=>u i/R
  let V:=fun i=>v i/R
  let a:ℝ→ℂ:=fun t=>circularConvolution K (R*t) f x
  have ha:Measurable a:=(circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)
  have hD:Set.PairwiseDisjoint (↑T:Set I) (fun i=>Set.Ioc (U i) (V i)):=by
    intro i hi k hk hik
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have h1:R*t∈Set.Ioc (u i) (v i):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht.2⟩
    have h2:R*t∈Set.Ioc (u k) (v k):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht'.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht'.2⟩
    exact Set.disjoint_left.mp (hDis hi hk hik) h1 h2
  have hh:=actual_radial_disjoint_abs_sum ha T U V
    (fun i hi=>(le_div_iff₀ hR).2 (by simpa using hU i hi))
    (fun i hi=>(div_le_iff₀ hR).2 ((hV i hi).trans_eq hR2)) hD
  have he:∀i∈T,weightedRadialIntegral a (U i) (V i)=euclideanPlaneAnnulus K f (u i) (v i) x:=by
    intro i hi
    unfold a euclideanPlaneAnnulus
    rw [weightedRadialIntegral_scale (fun r=>circularConvolution K r f x) hR (div_le_div_of_nonneg_right (hUV i hi) hR.le)]
    have hX:∀t:ℝ,R*(t/R)=t:=by intro t;field_simp
    simp [U,V,hX]
  have hS:∑i∈T,ENNReal.ofReal ‖euclideanPlaneAnnulus K f (u i) (v i) x‖≤shortAbsAmplitude K R f x:=by
    rw [←Finset.sum_congr rfl (fun i hi=>congrArg (fun z:ℂ=>ENNReal.ofReal ‖z‖) (he i hi))]
    exact hh
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  exact (ennreal_square_sum_le_square_total _ _).trans (pow_le_pow_left' hS 2)
lemma radialShortError_abs_one {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    {r:ℝ}(hr:0<r)(x:Plane):
    ENNReal.ofReal (‖radialShortError K f r x‖^2)≤(shortAbsAmplitude K ((2:ℝ)^(dyadicFloor r)) f x)^2:=by
  have hB:=dyadicFloor_bounds hr
  simpa [radialShortError] using actual_short_physical_shell_abs_square hmK hmf (dyadicFloor r) x ({()}:Finset Unit)
    (fun _=>(2:ℝ)^(dyadicFloor r)) (fun _=>r) (fun _ _=>le_rfl) (fun _ _=>hB.2.le)
    (fun _ _=>hB.1) (by intro i hi j hj hn;exact False.elim (hn (Subsingleton.elim _ _)))
end
end R324
