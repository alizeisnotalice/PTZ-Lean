import R324.ActualRadialAnnulus
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace
open scoped ENNReal NNReal Topology Classical Matrix
noncomputable section
variable {n:ℕ}

lemma ortho_det_abs {d:ℕ}(Q:O d):|Q.val.det|=1:=by
  have h:=congrArg Matrix.det Q.prop.1
  rw [Matrix.det_mul,Matrix.det_one] at h
  have hs:star Q.val=Q.valᵀ:=by ext i j;simp [Matrix.star_apply]
  rw [hs,Matrix.det_transpose] at h
  have H:=congrArg abs h
  rw [abs_mul,abs_one] at H
  nlinarith [abs_nonneg Q.val.det]

theorem ortho_volume_preserving {d:ℕ}(Q:O d):MeasurePreserving (fun x:Vec d=>Q.val *ᵥ x)
    (volume:Measure (Vec d)) volume:=by
  refine ⟨ortho_vec_fixed_measurable Q,?_⟩
  have hD:Q.val.det≠0:=by intro h;have H:=ortho_det_abs Q;rw [h,abs_zero] at H;norm_num at H
  have h:=Real.map_matrix_volume_pi_eq_smul_volume_pi hD
  change Measure.map (fun x:Vec d=>Q.val *ᵥ x) volume=volume
  change Measure.map (Matrix.toLin' Q.val) volume=_
  rw [h,abs_inv,ortho_det_abs,inv_one,ENNReal.ofReal_one,one_smul]

/-- Explicit splitting into the first two coordinates and remaining n
coordinates, via the existing measure-preserving finite product equivalence.
The index swap n+2 ↔ 2+n is a literal Fin equivalence. -/
def planeIndex (n:ℕ):Fin 2 ⊕ Fin n ≃ Fin (n+2):=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

def joinPlane (n:ℕ)(p:Vec 2×Vec n):Vec (n+2):=
  fun i=>Sum.elim p.1 p.2 ((planeIndex n).symm i)

lemma joinPlane_volume_preserving (n:ℕ):
    MeasurePreserving (joinPlane n) ((volume:Measure (Vec 2)).prod (volume:Measure (Vec n))) volume:=by
  have h1:=volume_measurePreserving_sumPiEquivProdPi_symm (fun _:Fin 2⊕Fin n=>ℝ)
  have h2:=volume_measurePreserving_piCongrLeft (fun _:Fin (n+2)=>ℝ) (planeIndex n)
  have h3:MeasurePreserving (fun p:Vec 2×Vec n=>Sum.elim p.1 p.2) ((volume:Measure (Vec 2)).prod (volume:Measure (Vec n))) (volume:Measure ((Fin 2⊕Fin n)→ℝ)):=h1
  have h4:MeasurePreserving (fun w:(Fin 2⊕Fin n)→ℝ=>fun i:Fin (n+2)=>w ((planeIndex n).symm i)) (volume:Measure ((Fin 2⊕Fin n)→ℝ)) (volume:Measure (Vec (n+2))):=by
    simpa [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft',Equiv.piCongrRight] using h2
  exact h4.comp h3

def frameChart (Q:O (n+2))(p:Vec 2×Vec n):Vec (n+2):=Q.val *ᵥ joinPlane n p

theorem frameChart_volume_preserving (Q:O (n+2)):
    MeasurePreserving (frameChart Q) ((volume:Measure (Vec 2)).prod (volume:Measure (Vec n))) volume:=
  (ortho_volume_preserving Q).comp (joinPlane_volume_preserving n)

lemma joinPlane_sub_smul (p q:Vec 2×Vec n)(r:ℝ):joinPlane n p-r • joinPlane n q=
    joinPlane n (p.1-r • q.1,p.2-r • q.2):=by
  funext i
  unfold joinPlane
  rcases h:(planeIndex n).symm i with j|j <;> simp [Pi.sub_apply,Pi.smul_apply,h]

lemma joinPlane_circleVec (z:Circle):joinPlane n (circleVec 0 z,0)=circleVec n z:=by
  funext i
  unfold joinPlane circleVec e0 e1 planeIndex
  have hi:((finSumFinEquiv:Fin 2⊕Fin n ≃ Fin (2+n)).trans (finCongr (Nat.add_comm 2 n))).symm i=
      (finSumFinEquiv:Fin 2⊕Fin n ≃ Fin (2+n)).symm ((finCongr (Nat.add_comm n 2)) i):=rfl
  rw [hi]
  obtain ⟨j,hj⟩:=((finSumFinEquiv:Fin 2⊕Fin n ≃ Fin (2+n)).surjective ((finCongr (Nat.add_comm n 2)) i))
  rw [←hj,Equiv.symm_apply_apply]
  have hval:(finSumFinEquiv j:Fin (2+n)).val=i.val:=congrArg Fin.val hj
  rcases j with j|j
  · fin_cases j
    · have he:i=0:=Fin.ext (by simpa using hval.symm)
      subst i
      simp
    · have he:i=1:=Fin.ext (by simpa using hval.symm)
      subst i
      simp [Fin.zero_ne_one]
  · have hjv:(2:ℕ) ≤ i.val:=by
      rw [←hval,finSumFinEquiv_apply_right]
      simp
    have h0:i≠0:=by intro h;subst i;norm_num at hjv
    have h1:i≠1:=by intro h;subst i;norm_num at hjv
    simp [Pi.single_apply,h0,h1]

lemma frameChart_radial (Q:O (n+2))(p:Vec 2×Vec n)(z:Circle)(r:ℝ):
    frameChart Q p-r • frameDir n Q z=frameChart Q (p.1-r • circleVec 0 z,p.2):=by
  unfold frameChart frameDir
  rw [←joinPlane_circleVec,←mulVec_smul,←mulVec_sub,joinPlane_sub_smul]
  simp

def sliceFunction (Q:O (n+2))(f:Vec (n+2)→ℂ)(y:Vec n):Vec 2→ℂ:=
  fun x=>f (frameChart Q (x,y))

lemma actual_slice_radialResponse (Q:O (n+2))(f:Vec (n+2)→ℂ)
    (x:Vec 2)(y:Vec n)(z:Circle)(ε R:ℝ):
    radialResponse f (frameChart Q (x,y)) ε R (frameDir n Q z)=
      radialResponse (sliceFunction Q f y) x ε R (circleVec 0 z):=by
  unfold radialResponse sliceFunction
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro r
  rw [frameChart_radial]

end
end R324
