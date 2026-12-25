import R17.PotentialLp

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma derivative_coordinate_sum (g:X d→ℝ) (y v:X d):
    fderiv ℝ g y v=∑ i:Fin d,v i*fderiv ℝ g y (EuclideanSpace.single i 1) := by
  have he : (∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v := by
    ext j
    change EuclideanSpace.proj j (∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v j
    rw [map_sum]
    change (∑i:Fin d,(v i • EuclideanSpace.single i (1:ℝ)) j)=v j
    simp only [PiLp.smul_apply,EuclideanSpace.single_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · simp
  conv_lhs => rw [←he]
  simp [map_sum,map_smul,smul_eq_mul]

/-- Exact finite local derivative decomposition through the source
potential K. There is no integration of an unproved distributional
identity: the input derivative is the actual Frechet derivative of g,
the scalar component densities are integrable and bounded, and every
pairing is proved integrable. -/
theorem potential_pair_assembly {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (hnorm:∫ z,ψ z ∂volume=1)
    {U:Set (X d)} (hU:Convex ℝ U) (hUm:MeasurableSet U) (hψU:Function.support ψ⊆U)
    {B R:ℝ} (hB:0≤B) (hR:0<R) (hψS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤B) (hUR:U⊆closedBall 0 R)
    {J:Type*} [Fintype J] (β:Fin d→J→X d→ℝ)
    (hβm:∀i j,Measurable (β i j)) (hβS:∀i j,Function.support (β i j)⊆closedBall 0 R)
    (T:Fin d→J→ℝ) (hT:∀i j,0≤T i j) (hβb:∀i j y,|β i j y|≤T i j)
    (hdec:∀y∈U,∀i,fderiv ℝ g y (EuclideanSpace.single i 1)=∑j,β i j y)
    {x:X d} (hx:x∈U):
    g x-(∫z,ψ z*g z ∂volume)=∑i:Fin d,∑j,∫ y,potentialCoord ψ i x y*β i j y ∂volume := by
  rw [potential_representation hg hgc hψ hψc hnorm]
  have he : ∀y,fderiv ℝ g y (potentialKernel ψ x y)=
      ∑i:Fin d,∑j,potentialCoord ψ i x y*β i j y := by
    intro y
    by_cases hy:y∈U
    · rw [derivative_coordinate_sum]
      simp_rw [hdec y hy,potentialCoord,Finset.mul_sum]
    · rw [potentialKernel_support hU hψU hx hy,map_zero]
      simp [potentialCoord,potentialKernel_support hU hψU hx hy]
  simp_rw [he]
  have hI (i:Fin d) (j:J):Integrable (fun y=>potentialCoord ψ i x y*β i j y) volume:=
    potentialCoord_pair_integrable hψ.measurable (hβm i j) hB hR hψS hb (hβS i j)
      (hT i j) (hβb i j) (by simpa using hUR hx) i
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hI i j))]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_finset_sum _ (fun j _=>hI i j)

/-- Finite triangle assembly on the real receiver U (not merely at a
single point), using every actual signed scalar density pairing. The
cost may include the ordinary residual estimate and the proven
zero-mass square-root support saving, independently for each component. -/
theorem potential_Lp_assembly {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (hnorm:∫ z,ψ z ∂volume=1)
    {U:Set (X d)} (hU:Convex ℝ U) (hUm:MeasurableSet U) (hψU:Function.support ψ⊆U)
    {B R:ℝ} (hB:0≤B) (hR:0<R) (hψS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤B) (hUR:U⊆closedBall 0 R)
    {J:Type*} [Fintype J] (β:Fin d→J→X d→ℝ)
    (hβm:∀i j,Measurable (β i j)) (hβS:∀i j,Function.support (β i j)⊆closedBall 0 R)
    (T:Fin d→J→ℝ) (hT:∀i j,0≤T i j) (hβb:∀i j y,|β i j y|≤T i j)
    (hdec:∀y∈U,∀i,fderiv ℝ g y (EuclideanSpace.single i 1)=∑j,β i j y)
    (hd:1≤d) (cost:Fin d→J→ℝ≥0∞)
    (hcost:∀i j,realMomentNorm (volume.restrict (closedBall (0:X d) R)) (potentialExponent d)
      (fun x=>∫ y,potentialCoord ψ i x y*β i j y ∂volume)≤cost i j) :
    realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>g x-(∫ z,ψ z*g z ∂volume))
      ≤∑i:Fin d,∑j,cost i j := by
  let p:=potentialExponent d
  let ν:Measure (X d):=volume.restrict (closedBall 0 R)
  let μ:Measure (X d):=volume.restrict U
  let F:=fun (i:Fin d) (j:J) (x:X d)=>∫y,potentialCoord ψ i x y*β i j y ∂volume
  have hF:∀i j,Measurable (F i j):=fun i j=>realMomentNorm_pair_measurable hψ.measurable (hβm i j) i
  have hp:1≤p:=(potentialExponent_gt_one hd).le
  have H0:∀x∈U,g x-(∫ z,ψ z*g z ∂volume)=∑i:Fin d,∑j,F i j x :=
    fun x hx=>potential_pair_assembly hg hgc hψ hψc hnorm hU hUm hψU hB hR hψS hb hUR β hβm hβS T hT hβb hdec hx
  have Heq:realMomentNorm μ p (fun x=>g x-(∫ z,ψ z*g z ∂volume))=
      realMomentNorm μ p (fun x=>∑i:Fin d,∑j,F i j x):=by
    unfold realMomentNorm
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hUm] with x hx
    rw [H0 x hx]
  rw [Heq]
  have Hmono:realMomentNorm μ p (fun x=>∑i:Fin d,∑j,F i j x)≤
      realMomentNorm ν p (fun x=>∑i:Fin d,∑j,F i j x):=by
    unfold realMomentNorm
    exact ENNReal.rpow_le_rpow (lintegral_mono_set hUR) (by have H:=potentialExponent_gt_one hd;positivity)
  refine Hmono.trans ?_
  have hsum : ∀i:Fin d,AEStronglyMeasurable (fun x=>∑j,F i j x) ν:=fun i=>
    (Finset.measurable_sum _ (fun j _=>hF i j)).aestronglyMeasurable
  refine (realMomentNorm_sum_le ν hsum hp).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  refine (realMomentNorm_sum_le ν (fun j=>(hF i j).aestronglyMeasurable) hp).trans ?_
  exact Finset.sum_le_sum (fun j _=>hcost i j)

end
end R17
