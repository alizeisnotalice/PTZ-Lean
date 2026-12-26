import Directional.BorsukLabelObstruction
import Directional.ActualComplexityInduction
namespace Directional.Borsuk
open Set Finset Metric
open scoped BigOperators InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000
variable {d k:ℕ}

/-- Globally continuous regularized radial normalization. On the
cross-polytope boundary's subdivision vertices it is true unit normalization. -/
def radialUnit (d:ℕ)(x:EVec d):EVec d:=(max (d:ℝ)⁻¹ ‖x‖)⁻¹ • x
lemma radialUnit_continuous {d:ℕ}(hd:0<d):Continuous (radialUnit d):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  exact ((continuous_const.max continuous_norm).inv₀ (fun x=>
    ne_of_gt ((inv_pos.mpr hdR).trans_le (le_max_left _ _)))).smul continuous_id
lemma radialUnit_odd (d:ℕ)(x:EVec d):radialUnit d (-x)= -radialUnit d x:=by
  simp [radialUnit,norm_neg,smul_neg]
lemma radialUnit_norm {d:ℕ}(hd:0<d)(x:EVec d)(h:1≤(d:ℝ)*‖x‖):
    ‖radialUnit d x‖=1:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hLower:(d:ℝ)⁻¹≤‖x‖:=by rw [inv_eq_one_div,div_le_iff₀ hdR,mul_comm];exact h
  have hN:0<‖x‖:=(inv_pos.mpr hdR).trans_le hLower
  rw [radialUnit,max_eq_right hLower,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hN.ne']

lemma faceGeom_vertex_good {A:Type*}[DecidableEq A]{δ:ℝ}{x:A→EVec d}{s:Finset A}
    (h:FaceGeom x δ s){a:A}(ha:a∈s):‖x a‖≤1 ∧ 1≤(d:ℝ)*‖x a‖:=by
  obtain ⟨_,⟨v,hv,hx⟩,_⟩:=h
  refine ⟨(hx a ha).1,?_⟩
  have H:=abs_real_inner_le_norm v (x a)
  rw [(hx a ha).2,abs_one] at H
  exact H.trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

/-- Borsuk--Ulam proved from a finite antipodal chain tower, actual
barycentric mesh contraction, compactness and an odd signed indexing.
No Borsuk--Ulam, degree or Tucker premise is assumed. -/
theorem actual_oddSphereZero {d k:ℕ}(hk:k<d):OddSphereZero d k:=by
  classical
  intro F hF hOdd
  have hd:0<d:=by omega
  let e:EVec d:=EuclideanSpace.single (⟨0,hd⟩:Fin d) (1:ℝ)
  have he:‖e‖=1:=by simp [e,EuclideanSpace.norm_single]
  by_cases hk0:k=0
  · subst k
    refine ⟨e,he,?_⟩
    funext i
    exact Fin.elim0 i
  have hk1:0<k:=by omega
  by_contra hnone
  have nozero:∀ v:EVec d,‖v‖=1→F v≠0:=fun v hv hz=>hnone ⟨v,hv,hz⟩
  have hsphere:(Metric.sphere (0:EVec d) 1).Nonempty:=⟨e,by simpa [mem_sphere,dist_zero_right] using he⟩
  obtain ⟨u,hu,hMin⟩:=
    (isCompact_sphere (0:EVec d) 1).exists_isMinOn hsphere hF.norm.continuousOn
  have hU:‖u‖=1:=by simpa [mem_sphere,dist_zero_right] using hu
  let c:ℝ:=‖F u‖/2
  have hc:0<c:=half_pos (norm_pos_iff.mpr (nozero _ hU))
  have hScore:∀ v:EVec d,‖v‖=1→c<‖F v‖:=by
    intro v hv
    have hV:v∈Metric.sphere (0:EVec d) 1:=by simpa [mem_sphere,dist_zero_right] using hv
    have H:=hMin hV
    change ‖F u‖≤‖F v‖ at H
    dsimp [c];linarith [norm_pos_iff.mpr (nozero _ hU)]
  let G:EVec d→Fin k→ℝ:=F ∘ radialUnit d
  have hG:Continuous G:=hF.comp (radialUnit_continuous hd)
  have hGodd:∀v,G (-v)= -G v:=by
    intro v
    change F (radialUnit d (-v))= -F (radialUnit d v)
    rw [radialUnit_odd,hOdd]
  have hClose:= (isCompact_closedBall (0:EVec d) 1).uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨ε,hε,hClose'⟩:=Metric.uniformContinuousOn_iff.mp hClose c hc
  obtain ⟨δ,hδ,⟨M⟩⟩:=arbitrarily_fine_realized hk hε
  let f:M.A→Label k:=fun a=>scoreLabel hk1 c (G (M.x a))
  have hGood:∀ j≤k,∀ s∈(M.H j).support,∀ a∈s,(eligible c (G (M.x a))).Nonempty:=by
    intro j hj s hs a ha
    have H:=faceGeom_vertex_good (M.geom j hj s hs) ha
    exact eligible_nonempty hk1 hc _ (hScore _ (radialUnit_norm hd _ H.2))
  apply no_small_odd_labels M.e M.invol M.H M.tower f
  · intro j hj s hs a ha
    change scoreLabel hk1 c (G (M.x (M.e a)))=flip k (scoreLabel hk1 c (G (M.x a)))
    rw [M.anti,hGodd]
    exact scoreLabel_anti hk1 hc _ (hGood j hj s hs a ha)
  · intro j hj s hs b hb hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨a',ha',hf'⟩:=Finset.mem_image.mp hn
    have H:=M.geom j hj s hs
    have ha1: M.x a∈closedBall (0:EVec d) 1:=by simpa [mem_closedBall,dist_zero_right] using (faceGeom_vertex_good H ha).1
    have ha2: M.x a'∈closedBall (0:EVec d) 1:=by simpa [mem_closedBall,dist_zero_right] using (faceGeom_vertex_good H ha').1
    have hD:dist (M.x a) (M.x a')<ε:=by
      rw [dist_eq_norm]
      exact (H.2.2 _ ha _ ha').trans_lt hδ
    have hd':‖G (M.x a)-G (M.x a')‖<c:=by
      rw [←dist_eq_norm]
      exact hClose' _ ha1 _ ha2 hD
    exact scoreLabel_no_opposite hk1 hc _ _ (hGood j hj s hs a ha) (hGood j hj s hs a' ha') hd' hf'.symm

end
end Directional.Borsuk
