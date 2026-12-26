import R324.ActualRadialTailGeometry
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma actual_radial_dyadic_telescoping {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane)(j:ℤ)(n:ℕ):
    ∑k∈Finset.Ico j (j+(n:ℤ)),dyadicAnnulusOperator K k f x=
      euclideanPlaneAnnulus K f ((2:ℝ)^j) ((2:ℝ)^(j+(n:ℤ))) x:=by
  induction n with
  | zero=>simp [euclideanPlaneAnnulus_self]
  | succ n ih=>
    push_cast
    have he:j+((n:ℤ)+1)=j+(n:ℤ)+1:=by ring
    rw [he,←Finset.insert_Ico_right_eq_Ico_add_one (show j≤j+(n:ℤ) by omega),Finset.sum_insert (by simp),ih,
      actual_dyadic_annulus_eq hmK hK hmf hM]
    rw [add_comm]
    exact actual_radial_annulus_add hmK hK hmf hM x (by positivity)
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (zpow_le_zpow_right₀ (by norm_num) (by omega))

lemma actual_annularTail_Ico_eq {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane){a b l:ℤ}(hal:a≤l)(hlb:l≤b):
    annularTail K (Finset.Ico a b) l f x=euclideanPlaneAnnulus K f ((2:ℝ)^l) ((2:ℝ)^b) x:=by
  have hE:(Finset.Ico a b).filter (fun j=>l≤j)=Finset.Ico l b:=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Ico]
    omega
  unfold annularTail dyadicAnnuliSum
  rw [hE]
  have hN:(l+((b-l).toNat:ℤ))=b:=by omega
  simpa only [hN] using actual_radial_dyadic_telescoping hmK hK hmf hM x l (b-l).toNat

lemma actual_radial_tail_jump_invariance {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hK:Integrable K circleProb)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (x:Plane){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (R B:ℝ)(hR:∀i,r i≤R)(hB:∀i,r i≤B)(lam:ℝ):
    finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam=
    finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) B x) lam:=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro T hT
  constructor <;> intro h
  · refine ⟨h.1,fun p hp=>?_⟩
    have hA:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hR p.2)
    have hD:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hB p.2)
    have he:euclideanPlaneAnnulus K f (r p.2) R x-euclideanPlaneAnnulus K f (r p.1) R x=
      euclideanPlaneAnnulus K f (r p.2) B x-euclideanPlaneAnnulus K f (r p.1) B x:=by rw [←hA,←hD];ring
    rw [←he]
    exact h.2 p hp
  · refine ⟨h.1,fun p hp=>?_⟩
    have hA:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hR p.2)
    have hD:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hB p.2)
    have he:euclideanPlaneAnnulus K f (r p.2) R x-euclideanPlaneAnnulus K f (r p.1) R x=
      euclideanPlaneAnnulus K f (r p.2) B x-euclideanPlaneAnnulus K f (r p.1) B x:=by rw [←hA,←hD];ring
    rw [he]
    exact h.2 p hp
end
end R324
