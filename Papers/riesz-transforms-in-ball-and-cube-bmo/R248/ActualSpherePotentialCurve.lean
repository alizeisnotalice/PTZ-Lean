import R248.ActualSpherePotentialLine
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereBallDerivative {d:ℕ} (f:UnitSphere d→ℝ) (x q:Space d):ℝ:=
  ∫ u:UnitSphere d,f u*(((d:ℝ)-1)*(‖u.1-x‖^2)^(-((d:ℝ)+1)/2)*
    ⟪q,u.1-x⟫_ℝ) ∂sphereProb d

lemma sphereBallDerivative_pole {d:ℕ} (ρ:ℝ) (v:UnitSphere d) (q:Space d) (f:UnitSphere d→ℝ):
    sphereBallDerivative f (ρ • v.1) q =
      ∫ u:UnitSphere d,f u*⟪q,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d :=by
  unfold sphereBallDerivative sphereDerivativeKernel
  simp_rw [sphere_D_eq_norm,real_inner_smul_right]

lemma sphereBallPotential_curve_point {d:ℕ} (u:UnitSphere d) {X:ℝ→Space d} {q:Space d}
    {r:ℝ} (hX:HasDerivAt X q r) (hr:‖X r‖<1):
    HasDerivAt (fun t:ℝ=>(‖u.1-X t‖^2)^(-((d:ℝ)-1)/2))
      (((d:ℝ)-1)*(‖u.1-X r‖^2)^(-((d:ℝ)+1)/2)*⟪q,u.1-X r⟫_ℝ) r :=by
  have hn:0<‖u.1-X r‖:=by
    have h:=norm_sub_norm_le u.1 (X r)
    rw [sphere_unit_norm u] at h
    linarith
  have h1:HasDerivAt (fun t:ℝ=>u.1-X t) (-q) r:=by
    simpa using (hasDerivAt_const r u.1).sub hX
  have H:=h1.norm_sq.rpow_const (p:=-((d:ℝ)-1)/2) (Or.inl (pow_ne_zero 2 hn.ne'))
  convert H using 1
  rw [show -((d:ℝ)-1)/2-1= -((d:ℝ)+1)/2 by ring,inner_neg_right,real_inner_comm q]
  ring

/-- Actual differentiation along any smooth curve inside an open ball. The
derivative is the true spatial kernel, with compact local domination. -/
theorem sphereBallPotential_curve_hasDeriv {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ} (hf:Continuous f)
    {a b z:ℝ} (ha:a<z) (hb:z<b) {X V:ℝ→Space d}
    (hX:ContinuousOn X (Icc a b)) (hV:ContinuousOn V (Icc a b))
    (hN:∀ t∈Icc a b,‖X t‖<1) (hD:∀ t∈Icc a b,HasDerivAt X (V t) t):
    HasDerivAt (fun t:ℝ=>sphereBallPotential f (X t)) (sphereBallDerivative f (X z) (V z)) z :=by
  let K:Set (ℝ×UnitSphere d):=Icc a b ×ˢ univ
  let F (t:ℝ) (u:UnitSphere d):ℝ:=f u*(‖u.1-X t‖^2)^(-((d:ℝ)-1)/2)
  let G (t:ℝ) (u:UnitSphere d):ℝ:=f u*(((d:ℝ)-1)*(‖u.1-X t‖^2)^(-((d:ℝ)+1)/2)*⟪V t,u.1-X t⟫_ℝ)
  have hXc:ContinuousOn (fun p:ℝ×UnitSphere d=>X p.1) K:=
    hX.comp continuous_fst.continuousOn (fun p hp=>hp.1)
  have hVc:ContinuousOn (fun p:ℝ×UnitSphere d=>V p.1) K:=
    hV.comp continuous_fst.continuousOn (fun p hp=>hp.1)
  have hDiff:ContinuousOn (fun p:ℝ×UnitSphere d=>p.2.1-X p.1) K :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.sub hXc
  have hSq:ContinuousOn (fun p:ℝ×UnitSphere d=>‖p.2.1-X p.1‖^2) K:=hDiff.norm.pow 2
  have hPos:∀ p∈K,0<‖p.2.1-X p.1‖^2:=by
    intro p hp
    have h:=norm_sub_norm_le p.2.1 (X p.1)
    rw [sphere_unit_norm p.2] at h
    have hh:=hN p.1 hp.1
    exact sq_pos_of_pos (by linarith)
  have hFc:ContinuousOn (Function.uncurry F) K:=
    (hf.comp continuous_snd).continuousOn.mul (hSq.rpow_const (fun p hp=>Or.inl (hPos p hp).ne'))
  have hGc:ContinuousOn (Function.uncurry G) K:=
    (hf.comp continuous_snd).continuousOn.mul ((continuous_const.continuousOn.mul
      (hSq.rpow_const (fun p hp=>Or.inl (hPos p hp).ne'))).mul (hVc.inner hDiff))
  have hdG:∀ t∈Icc a b,∀ u:UnitSphere d,HasDerivAt (fun r=>F r u) (G t u) t:=
    fun t ht u=>(sphereBallPotential_curve_point u (hD t ht) (hN t ht)).const_mul (f u)
  exact sphereParam_hasDeriv hd ha hb hFc hGc hdG

#print axioms sphereBallPotential_curve_hasDeriv
end
end R248.Actual
