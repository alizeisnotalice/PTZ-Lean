import R163.ActualPolynomialLevelReceiver
import R163.ActualProjectedIntersectionB2

/-! Sharp crossing count using the genuine low-degree hypersurface
projection, regular level perturbation, compact polynomial maxima, and
mixed-degree critical-point budget. This replaces the cited general
Barone--Basu passage by a direct proof of the exact needed label count. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def realTranslatePoly {n:ℕ} (v:RealCoords n) (q:MvPolynomial (Fin n) ℝ):MvPolynomial (Fin n) ℝ:=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i=>MvPolynomial.X i-MvPolynomial.C (v i)) q

theorem realTranslatePoly_eval {n:ℕ} (v x:RealCoords n) (q:MvPolynomial (Fin n) ℝ):
    MvPolynomial.eval x (realTranslatePoly v q)=MvPolynomial.eval (x-v) q:=by
  unfold realTranslatePoly
  rw [MvPolynomial.map_eval₂Hom]
  have hC:(MvPolynomial.eval x).comp MvPolynomial.C=RingHom.id ℝ:=by ext c;simp
  rw [hC]
  congr 1
  ext i <;> simp [MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X,Pi.sub_apply]

theorem realTranslatePoly_degree {n:ℕ} (v:RealCoords n) (P:MvPolynomial (Fin n) ℝ):
    (realTranslatePoly v P).totalDegree  ≤  P.totalDegree:=by
  unfold realTranslatePoly
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  apply totalDegree_finsetSum_le
  intro m hm
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  calc
    _  ≤  ∑ i:Fin n,m i:=by
      apply Finset.sum_le_sum
      intro i hi
      have hd:(MvPolynomial.X i-MvPolynomial.C (v i)).totalDegree  ≤  1:=(totalDegree_sub _ _).trans (by simp)
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) hd)
    _=m.sum (fun _ e=>e):=by symm;exact Finsupp.sum_fintype _ _ (fun _=>rfl)
    _  ≤  _:=le_totalDegree hm

def combinedCutPoly {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v:RealCoords n):MvPolynomial (Fin n) ℝ:=
  q*realTranslatePoly v q

theorem combinedCutPoly_complement {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v x:RealCoords n):
    x∈polynomialComplement (combinedCutPoly q v) ↔ x∈polynomialComplement q ∧ x-v∈polynomialComplement q:=by
  change MvPolynomial.eval x (combinedCutPoly q v)≠0↔
    MvPolynomial.eval x q≠0 ∧ MvPolynomial.eval (x-v) q≠0
  rw [combinedCutPoly,map_mul,realTranslatePoly_eval,mul_ne_zero_iff]

theorem combinedCutPoly_degree {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v:RealCoords n):
    (combinedCutPoly q v).totalDegree  ≤  2*q.totalDegree:=
  (totalDegree_mul _ _).trans (by have H:=realTranslatePoly_degree v q;omega)

theorem combined_cell_pair_eq {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v:RealCoords n)
    {x y:RealCoords n} (hx:x∈polynomialComplement (combinedCutPoly q v))
    (hy:y∈connectedComponentIn (polynomialComplement (combinedCutPoly q v)) x):
    realCellPair (polynomialComplement q) v x=realCellPair (polynomialComplement q) v y:=by
  have H:=cell_labels_of_component id continuous_id (U:=polynomialComplement q) v hx hy
    (fun z hz=>(combinedCutPoly_complement q v z).mp hz |>.1)
    (fun z hz=>(combinedCutPoly_complement q v z).mp hz |>.2)
  exact Prod.ext H.1 H.2

theorem finite_bound_of_finsets {α:Type*} (S:Set α) (M:ℕ)
    (h:∀ T:Finset α,(T:Set α)⊆S → T.card  ≤  M):S.Finite ∧ S.ncard  ≤  M:=by
  classical
  have hf:S.Finite:=by
    by_contra hn
    obtain ⟨T,hT,hTf,hcard⟩:=Set.Infinite.exists_subset_ncard_eq (show S.Infinite from hn) (M+1)
    have H:=h hTf.toFinset (fun a ha=>hT (hTf.mem_toFinset.mp ha))
    rw [←Set.ncard_eq_toFinset_card _ hTf,hcard] at H
    omega
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact h hf.toFinset (fun _ hx=>hf.mem_toFinset.mp hx)

theorem actual_all_cross_labels_bound {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v:RealCoords n):
    let S:=projectedCrossLabels univ (polynomialComplement q) v
    S.Finite ∧ S.ncard  ≤  (4*q.totalDegree+1)^n:=by
  classical
  let S:=projectedCrossLabels univ (polynomialComplement q) v
  let P:=combinedCutPoly q v
  obtain ⟨hf,hc⟩:=actual_complement_component_bound P
  apply finite_bound_of_finsets
  intro T hT
  have hw:∀ ℓ:T,∃ x:RealCoords n,x∈polynomialComplement P ∧ realCellPair (polynomialComplement q) v x=ℓ.val:=by
    intro ℓ
    obtain ⟨x,⟨⟨_,hx⟩,hxv⟩,he⟩:=hT ℓ.property
    exact ⟨x,(combinedCutPoly_complement q v x).mpr ⟨hx,hxv⟩,he⟩
  choose x hx hxℓ using hw
  let f: T → Set (RealCoords n):=fun ℓ=>connectedComponentIn (polynomialComplement P) (x ℓ)
  have hf':Function.Injective f:=by
    intro ℓ ℓ' he
    have hh:x ℓ'∈connectedComponentIn (polynomialComplement P) (x ℓ):=by
      change connectedComponentIn (polynomialComplement P) (x ℓ)=connectedComponentIn (polynomialComplement P) (x ℓ') at he
      rw [he]; exact mem_connectedComponentIn (hx ℓ')
    exact Subtype.ext ((hxℓ ℓ).symm.trans ((combined_cell_pair_eq q v (hx ℓ) hh).trans (hxℓ ℓ')))
  let K:=Finset.univ.image f
  have hK:(K:Set (Set (RealCoords n)))⊆componentsOf (polynomialComplement P):=by
    intro C hC
    obtain ⟨ℓ,_,rfl⟩:=Finset.mem_image.mp hC
    exact ⟨x ℓ,hx ℓ,rfl⟩
  have hD:=Set.ncard_le_ncard hK hf
  rw [Set.ncard_coe_Finset,Finset.card_image_of_injective _ hf',Finset.card_univ,Fintype.card_coe] at hD
  exact hD.trans (hc.trans (Nat.pow_le_pow_left (by have hh:P.totalDegree ≤ 2*q.totalDegree:=combinedCutPoly_degree q v;omega) _))

theorem actual_hypersurface_crossing_mixed_finite {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1  ≤  D) (hFD:F.totalDegree  ≤  D) (hq:q.totalDegree  ≤  D)
    (T:Finset (Set (RealCoords (n+1))×Set (RealCoords (n+1))))
    (hT:∀ ℓ∈T,ℓ∈projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v):
    T.card  ≤  (n+1)*(2*F.totalDegree)*(8*D)^n:=by
  classical
  by_cases hTN:T.Nonempty
  · let U:=polynomialComplement q
    let P:=combinedCutPoly q v
    have hchoose:∀ ℓ:T,∃ x:RealCoords (n+1),MvPolynomial.eval x F=0 ∧ 
        x∈polynomialComplement P ∧ realCellPair U v x=ℓ.val:=by
      intro ℓ
      obtain ⟨x,⟨⟨h1,h2⟩,h3⟩,he⟩:=hT ℓ.val ℓ.2
      exact ⟨x,h1,(combinedCutPoly_complement q v x).mpr ⟨h2,h3⟩,he⟩
    choose x hxF hxU hxℓ using hchoose
    haveI:Nonempty T:=⟨⟨hTN.choose,hTN.choose_spec⟩⟩
    have hE:0 < F.totalDegree:=by
      by_contra! hn
      have h0:F.totalDegree=0:=by omega
      have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have HH:=hxF ⟨hTN.choose,hTN.choose_spec⟩
      rw [he,MvPolynomial.eval_C] at HH
      exact hF (by rw [he,HH,map_zero])
    obtain ⟨H,Q,e,hH,hQ,hreg,hstat,hQpos,hQc,hy⟩:=actual_polynomial_level_receiver F P hF x hxU hxF
    let HC:=MvPolynomial.map Complex.ofRealHom H
    let QC:=MvPolynomial.map Complex.ofRealHom Q
    let S: Set (RealCoords (n+1)):={z|MvPolynomial.eval z H=e}
    have hS:IsClosed S:=isClosed_eq (MvPolynomial.continuous_eval H) continuous_const
    choose y hyC hyH hyQ using hy
    have hmax:∀ ℓ:T,∃ z∈connectedComponentIn (polynomialComplement P) (x ℓ),
        z∈S ∧ IsLocalMaxOn (fun z=>MvPolynomial.eval z Q) S z:=by
      intro ℓ
      obtain ⟨z,hz,hzS,hzQ,hmax⟩:=component_positive_local_max_on_closed (polynomialComplement P) S
        (polynomialComplement_open P) hS _ (MvPolynomial.continuous_eval Q) hQpos hQc (hyH ℓ) (hyQ ℓ)
      exact ⟨z,connectedComponentIn_eq (hyC ℓ) ▸ hz,hzS,hmax⟩
    choose z hzC hzS hzMax using hmax
    let Z:=complexStationarySet HC QC (e:ℂ)
    have hzZ:∀ ℓ,realEmbed (z ℓ)∈Z:=by
      intro ℓ
      have he: MvPolynomial.eval (realEmbed (z ℓ)) HC=(e:ℂ):=by
        rw [show HC=MvPolynomial.map Complex.ofRealHom H from rfl,actual_map_real_eval,show MvPolynomial.eval (z ℓ) H=e from hzS ℓ]
      have hregR:∃ i,MvPolynomial.eval (z ℓ) (pderiv i H)≠0:=by
        obtain ⟨i,hi⟩:=hreg (realEmbed (z ℓ)) he
        rw [actual_real_polynomial_deriv_eval] at hi
        exact ⟨i,fun h=>hi (by rw [h,Complex.ofReal_zero])⟩
      have hloc:IsLocalMaxOn (fun z=>MvPolynomial.eval z Q)
          {w|MvPolynomial.eval w H=MvPolynomial.eval (z ℓ) H} (z ℓ):=by
        rw [show MvPolynomial.eval (z ℓ) H=e from hzS ℓ]
        exact hzMax ℓ
      obtain ⟨t,ht⟩:=actual_poly_lagrange H Q (z ℓ) hregR hloc
      refine ⟨he,(t:ℂ),fun i=>?_⟩
      rw [actual_real_polynomial_deriv_eval,actual_real_polynomial_deriv_eval,ht i,Complex.ofReal_mul]
    have hzInj:Function.Injective (fun ℓ:T=>realEmbed (z ℓ)):=by
      intro i j hij
      have he:=realEmbed_injective hij
      have h1:=combined_cell_pair_eq q v (hxU i) (hzC i)
      have h2:=combined_cell_pair_eq q v (hxU j) (hzC j)
      exact Subtype.ext ((hxℓ i).symm.trans (h1.trans ((congrArg (realCellPair U v) he).trans (h2.symm.trans (hxℓ j)))))
    have hdegreeH:HC.totalDegree  ≤  2*F.totalDegree:=by rw [actual_map_real_poly_degree];exact hH.trans (max_le (by omega) le_rfl)
    have hdegreeQ:QC.totalDegree  ≤  4*D+2:=by
      rw [actual_map_real_poly_degree]
      have hp:P.totalDegree ≤ 2*q.totalDegree:=combinedCutPoly_degree q v
      omega
    have hcount:=actual_stationary_count HC QC (e:ℂ) hstat hreg
      (E:=2*F.totalDegree) (L:=8*D) (by omega) (by omega) hdegreeH (by omega)
    let K:=Finset.univ.image (fun ℓ:T=>realEmbed (z ℓ))
    have hK:(K:Set (ComplexCoords (n+1)))⊆Z:=by
      intro w hw
      obtain ⟨ℓ,_,rfl⟩:=Finset.mem_image.mp hw
      exact hzZ ℓ
    have hcard:=Set.ncard_le_ncard hK hstat
    rw [Set.ncard_coe_Finset,Finset.card_image_of_injective _ hzInj,Finset.card_univ,Fintype.card_coe] at hcard
    exact hcard.trans hcount
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTN,Finset.card_empty]
    exact Nat.zero_le _

theorem actual_hypersurface_crossing_mixed {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1  ≤  D) (hFD:F.totalDegree  ≤  D) (hq:q.totalDegree  ≤  D):
    let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
    S.Finite ∧ S.ncard  ≤  (n+1)*(2*F.totalDegree)*(8*D)^n:=by
  apply finite_bound_of_finsets
  intro T hT
  exact actual_hypersurface_crossing_mixed_finite F q hF v D hD hFD hq T (fun _ hx=>hT hx)

end
end R163.Actual
