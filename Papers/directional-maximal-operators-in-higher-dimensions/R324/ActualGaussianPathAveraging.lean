import R324.ActualGaussianSuffixLaw
import R324.ActualJointJumpAverageL2
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}

def rootedHeatPath (s:ℕ→ℝ≥0)(f:Plane→ℝ)(k:ℕ)(p:(Fin (n+1)→Plane)×Plane):ℝ:=
  heatPath s f k (p.2+(∑i:Fin (n+1),p.1 i),p.1)
lemma rootedHeatPath_measurable (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(k:ℕ):
    Measurable (rootedHeatPath (n:=n) s f k):=by
  have hS:Measurable (fun z:Fin (n+1)→Plane=>∑i:Fin (n+1),z i):=Finset.univ.measurable_sum (fun i _=>measurable_pi_apply i)
  exact (heatPath_measurable s hmf k).comp ((measurable_snd.add (hS.comp measurable_fst)).prodMk measurable_fst)
lemma rootedHeatPath_eq (s:ℕ→ℝ≥0)(f:Plane→ℝ){k:ℕ}(hk:k ≤ n+1)(z:Fin (n+1)→Plane)(x:Plane):
    rootedHeatPath s f k (z,x)=heatReal (s k) f (x+suffixShift z k):=by
  unfold rootedHeatPath heatPath
  simp only [min_eq_left hk]
  rw [←prefix_add_suffix z k]
  congr 1
  abel

lemma actual_shifted_path_lintegral (s:ℕ→ℝ≥0)(F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞)(hmF:Measurable F):
    (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂(gaussianNoise n s).prod volume)=
      ∫⁻p,F p ∂gaussianPathMeasure n s:=by
  let G:(Fin (n+1)→Plane)×Plane→ℝ≥0∞:=fun p=>F (p.2+(∑i:Fin (n+1),p.1 i),p.1)
  have hS:Measurable (fun z:Fin (n+1)→Plane=>∑i:Fin (n+1),z i):=Finset.univ.measurable_sum (fun i _=>measurable_pi_apply i)
  have hmG:Measurable G:=hmF.comp ((measurable_snd.add (hS.comp measurable_fst)).prodMk measurable_fst)
  change (∫⁻p,G p ∂(gaussianNoise n s).prod volume)=_
  unfold gaussianPathMeasure
  rw [lintegral_prod _ hmG.aemeasurable,lintegral_prod_symm _ hmF.aemeasurable]
  apply lintegral_congr
  intro z
  change (∫⁻x:Plane,F (x+(∑i:Fin (n+1),z i),z))=(∫⁻x:Plane,F (x,z))
  exact lintegral_add_right_eq_self (μ:=volume) (fun x:Plane=>F (x,z)) _

lemma actual_terminal_path_energy (s:ℕ→ℝ≥0)(hEnd:s (n+1)=0)(f:Plane→ℝ)(hmf:Measurable f):
    (∫⁻p,ENNReal.ofReal ((heatPath (n:=n) s f (n+1) p)^2) ∂gaussianPathMeasure n s)=∫⁻x,ENNReal.ofReal ((f x)^2):=by
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>ENNReal.ofReal ((heatPath s f (n+1) p)^2)
  have hmF:Measurable F:=((heatPath_measurable s hmf _).pow_const 2).ennreal_ofReal
  have he:∀p:(Fin (n+1)→Plane)×Plane,F (p.2+(∑i:Fin (n+1),p.1 i),p.1)=ENNReal.ofReal ((f p.2)^2):=by
    intro p
    unfold F
    change ENNReal.ofReal ((rootedHeatPath s f (n+1) p)^2)=_
    rw [rootedHeatPath_eq s f le_rfl p.1 p.2,hEnd,heatReal_zero,suffixShift_full,add_zero]
  change (∫⁻p,F p ∂gaussianPathMeasure n s)=_
  rw [←actual_shifted_path_lintegral s F hmF]
  simp_rw [he]
  have hm:Measurable (fun p:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal (f p.2^2)):=((hmf.comp measurable_snd).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp

/-- The true heat sample after conditioning on the path root is the
double-time heat convolution. -/
theorem actual_rootedHeatPath_average (s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤M){k:ℕ}(hk:k ≤ n+1)(x:Plane):
    (∫z,rootedHeatPath (n:=n) s f k (z,x) ∂gaussianNoise n s)=heatReal (s k+s k) f x:=by
  simp_rw [rootedHeatPath_eq s f hk]
  have hm:Measurable (fun y:Plane=>heatReal (s k) f (x+y)):=(heatReal_measurable _ hmf).comp (measurable_const.add measurable_id)
  rw [←integral_map (suffixShift_measurable k).aemeasurable hm.aestronglyMeasurable,actual_gaussian_suffix_law s hs hk,hEnd,tsub_zero]
  rw [←planeGaussian_symmetric (s k)]
  rw [integral_map (show Measurable (fun y:Plane=>-y) by fun_prop).aemeasurable hm.aestronglyMeasurable]
  simp_rw [←sub_eq_add_neg]
  exact actual_heatReal_semigroup _ _ hmf hM x
end
end R324
