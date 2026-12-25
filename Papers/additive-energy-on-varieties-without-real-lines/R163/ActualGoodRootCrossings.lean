import R163.ActualComplementComponents

import R163.ActualRootLabels
import R163.ActualRealLineFamily
import R163.ActualPairPartition

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem real_polynomial_roots_finite_bound (p:Polynomial ℝ) (hp:p≠0):
    ({t:ℝ|p.eval t=0}:Set ℝ).Finite ∧ ({t:ℝ|p.eval t=0}:Set ℝ).ncard≤p.natDegree := by
  classical
  have hset : {a:ℝ|p.eval a=0}=(p.roots.toFinset:Set ℝ) := by
    ext a; simp [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  rw [hset,Set.ncard_coe_Finset]
  exact ⟨Finset.finite_toSet _,(Multiset.toFinset_card_le _).trans (by
    have h:=Polynomial.card_roots hp
    rw [Polynomial.degree_eq_natDegree hp] at h
    exact WithBot.coe_le_coe.mp h)⟩

def realCellPair {n:ℕ} (U:Set (RealCoords n)) (v y:RealCoords n) :
    Set (RealCoords n)×Set (RealCoords n) :=
    (connectedComponentIn U y,connectedComponentIn U (y-v))

theorem realCellPair_locally_constant_at {n:ℕ} (U:Set (RealCoords n)) (hU:IsOpen U)
    (v y:RealCoords n) (hy:y∈U) (hyv:y-v∈U) :
    ∀ᶠ z in 𝓝 y,realCellPair U v z=realCellPair U v y := by
  have h1:IsOpen (connectedComponentIn U y):=hU.connectedComponentIn
  have h2:IsOpen (connectedComponentIn U (y-v)):=hU.connectedComponentIn
  have hc:Continuous (fun z:RealCoords n=>z-v):=continuous_id.sub continuous_const
  have h3 := h2.mem_nhds (mem_connectedComponentIn hyv)
  have h3' : ∀ᶠ z in 𝓝 y,z-v∈connectedComponentIn U (y-v):=hc.continuousAt.eventually h3
  filter_upwards [h1.mem_nhds (mem_connectedComponentIn hy),h3'] with z hz hzy
  exact Prod.ext (connectedComponentIn_eq hz).symm (connectedComponentIn_eq hzy).symm

/-- True real hypersurface crossing label count over a good polynomial base.
All labels are connected components of the full original cuts, not signs. -/
theorem good_base_root_label_bound {n:ℕ} (c:RealCoords (n+1)) (q:MvPolynomial (Fin (n+1)) ℝ)
    (v:RealCoords (n+1)) (R:MvPolynomial (Fin n) ℝ)
    (p:RealCoords n→Polynomial ℝ) (d:ℕ) (a:ℝ)
    (ha:a≠0) (hdeg:∀ z,(p z).natDegree=d) (hlead:∀ z,(p z).leadingCoeff=a)
    (hcoeff:∀ i,Continuous (fun z=>(p z).coeff i))
    (hcontinuous:Continuous (fun zt:RealCoords n×ℝ=>(p zt.1).eval zt.2))
    (hgood:∀ z∈polynomialComplement R,∀ t,(p z).eval t=0→
        (p z).derivative.eval t≠0 ∧
        realLineParam c z t∈polynomialComplement q ∧
        realLineParam c z t-v∈polynomialComplement q) :
    let S:={ℓ|∃ z∈polynomialComplement R,∃ t,(p z).eval t=0 ∧
      ℓ=realCellPair (polynomialComplement q) v (realLineParam c z t)}
    S.Finite ∧ S.ncard≤d*(2*R.totalDegree+1)^n := by
  classical
  let G:=polynomialComplement R
  let U:=polynomialComplement q
  let F:G×ℝ→ℝ:=fun w=>(p w.1.val).eval w.2
  let L:G×ℝ→Set (RealCoords (n+1))×Set (RealCoords (n+1)):=fun w=>realCellPair U v (realLineParam c w.1.val w.2)
  let evalPoint:G×ℝ→RealCoords (n+1):=fun w=>realLineParam c w.1.val w.2
  have hmap:Continuous (fun w:G×ℝ=>(w.1.val,w.2)):= (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hF:Continuous F:=hcontinuous.comp hmap
  have hne:∀ z,p z≠0:=by intro z hz;exact ha (by rw [←hlead z,hz,Polynomial.leadingCoeff_zero])
  have hfinite:∀ z:G,({t:ℝ|F (z,t)=0}:Set ℝ).Finite:=fun z=>(real_polynomial_roots_finite_bound (p z.val) (hne z.val)).1
  have hbound:∀ z:G,∃ R:ℝ,∀ᶠ w in 𝓝 z,∀ t,F (w,t)=0→t∈Icc (-R) R :=
    polynomial_family_roots_locally_bounded (fun w:G=>p w.val) d a ha (fun z=>hdeg z.val) (fun z=>hlead z.val)
      (fun i=>(hcoeff i).comp continuous_subtype_val)
  have hbracket:∀ z:G,∀ t,F (z,t)=0→∀ ε>0,∃ a b,
      t-ε<a ∧ a<b ∧ b<t+ε ∧ ((F (z,a)<0 ∧ 0<F (z,b))∨(F (z,b)<0 ∧ 0<F (z,a))):=by
    intro z t ht ε hε
    exact simple_root_bracket (p z.val) ht (hgood z.val z.2 t ht).1 hε
  have hlabel:∀ z:G,∀ t,F (z,t)=0→∀ᶠ w in 𝓝 (z,t),L w=L (z,t) := by
    intro z t ht
    have h:=hgood z.val z.2 t ht
    have H:=realCellPair_locally_constant_at U (polynomialComplement_open q) v _ h.2.1 h.2.2
    have hEval:Continuous evalPoint:=(realLineParam_continuous c).comp hmap
    have Hc:Tendsto evalPoint (𝓝 (z,t)) (𝓝 (realLineParam c z.val t)):=hEval.continuousAt
    exact Hc.eventually H
  have hLc:=generic_root_labels_locally_constant F hF L hfinite hbound hbracket hlabel
  let T:=componentsOf G
  have hT:T.Finite:=(actual_complement_component_bound R).1
  let I:=hT.toFinset
  have hchoose:∀ C:I,∃ z:G,connectedComponentIn G z.val=C.val := by
    intro C
    obtain ⟨z,hz,he⟩:=hT.mem_toFinset.mp C.2
    exact ⟨⟨z,hz⟩,he⟩
  choose z hz using hchoose
  let W:=⋃ C:I,rootLabels F L (z C)
  have hfinW:W.Finite:=Set.finite_iUnion (fun C=> (hfinite (z C)).image _)
  have hcardW : W.ncard≤I.card*d := by
    let P : I→Finset (Set (RealCoords (n+1))×Set (RealCoords (n+1))) := fun C=>((hfinite (z C)).image (fun t:ℝ=>L (z C,t))).toFinset
    have he : hfinW.toFinset=Finset.univ.biUnion P := by
      ext a
      simp only [Set.Finite.mem_toFinset,Finset.mem_biUnion,Finset.mem_univ,true_and,P,W,Set.mem_iUnion,rootLabels,Set.mem_setOf_eq,Set.mem_image]
    rw [Set.ncard_eq_toFinset_card _ hfinW,he]
    apply Finset.card_biUnion_le.trans
    calc _≤∑ C:I,d := Finset.sum_le_sum (fun C _=>by
          have h1 : (rootLabels F L (z C)).ncard≤({t:ℝ|F (z C,t)=0}:Set ℝ).ncard:=Set.ncard_image_le (hfinite (z C))
          rw [←Set.ncard_eq_toFinset_card _ ((hfinite (z C)).image (fun t:ℝ=>L (z C,t)))]
          exact h1.trans (by simpa [F,hdeg] using (real_polynomial_roots_finite_bound (p (z C).val) (hne (z C).val)).2))
      _=I.card*d:=by simp
  have hsub: {ℓ|∃ w∈G,∃ t,(p w).eval t=0 ∧ ℓ=realCellPair U v (realLineParam c w t)}⊆W := by
    rintro ℓ ⟨w,hw,t,ht,rfl⟩
    let w':G:=⟨w,hw⟩
    have hmem:connectedComponentIn G w∈I:=hT.mem_toFinset.mpr ⟨w,hw,rfl⟩
    let C:I:=⟨connectedComponentIn G w,hmem⟩
    have he:connectedComponentIn G (z C).val=connectedComponentIn G w:=hz C
    have hcomp:w'∈connectedComponent (z C) := by
      have H:w∈connectedComponentIn G (z C).val:=by rw [he];exact mem_connectedComponentIn hw
      rw [connectedComponentIn_eq_image (z C).2] at H
      obtain ⟨u,hu,hu'⟩:=H
      exact (Subtype.ext hu' : u=w') ▸ hu
    have H:=hLc.apply_eq_of_isPreconnected isPreconnected_connectedComponent (mem_connectedComponent : z C∈connectedComponent (z C)) hcomp
    apply mem_iUnion.mpr
    refine ⟨C,?_⟩
    rw [H]
    exact ⟨t,ht,rfl⟩
  exact ⟨hfinW.subset hsub,(ncard_le_ncard hsub hfinW).trans (by
    have hcard:I.card≤(2*R.totalDegree+1)^n:=by rw [←Set.ncard_eq_toFinset_card _ hT];exact (actual_complement_component_bound R).2
    exact hcardW.trans (by simpa only [mul_comm I.card d] using Nat.mul_le_mul_left d hcard))⟩

end
end R163.Actual
