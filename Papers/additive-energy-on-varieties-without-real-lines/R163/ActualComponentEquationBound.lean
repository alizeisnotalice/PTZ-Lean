import R163.ActualMonicProjectionGeometry

/-! Effective, coefficient-independent equations for every component of
a pure-dimensional bounded-degree complex algebraic set. Unlike the
exact Bezout budget, this deliberately retains a coarse tower exponent
depending only on the ambient dimension, enough for polynomial losses. -/
namespace R163.Actual
open Set Polynomial MvPolynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def PureSystemCover {n m r d:ℕ} (P:Fin m → CoordRing n) (W:Fin r→Set (ComplexCoords n)) : Prop :=
  systemZeros P=⋃ i,W i ∧ ∀ i,IsIrreducibleAlgebraic (W i) ∧ complexDimension (W i)=(d:WithBot ℕ∞)

theorem pure_system_nonzero {n m r d:ℕ} {P:Fin m → CoordRing n} {W:Fin r→Set (ComplexCoords n)}
    (h:PureSystemCover (d:=d) P W) (hd:d<n) : ∃ i,P i≠0 := by
  by_contra hn
  push_neg at hn
  choose Q hQ hval using fun i=>actual_irred_image_polynomial (h.2 i).1 (h.2 i).2 hd (LinearMap.id:ComplexCoords n→ₗ[ℂ]ComplexCoords n)
  let F:=∏ i:Fin r,Q i
  have hf:F≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>hQ i)
  apply hf
  apply complexPoly_eq_zero_of_real_eval
  intro x
  have hmem:realEmbed x∈systemZeros P:=by simp [systemZeros,hn]
  rw [h.1,mem_iUnion] at hmem
  obtain ⟨i,hi⟩:=hmem
  unfold F
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hval i _ hi)

theorem irred_nonempty_actual {n:ℕ} {V:Set (ComplexCoords n)} (hV:IsIrreducibleAlgebraic V) :
    V.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h] at hV
  exact hV.2.ne_top (by
    ext p
    simp [vanishingIdeal])

theorem member_equation_positive_degree {n m r d:ℕ} {P:Fin m → CoordRing n} {W:Fin r→Set (ComplexCoords n)}
    (h:PureSystemCover (d:=d) P W) (j:Fin r) {i:Fin m} (hi:P i≠0) : 0<(P i).totalDegree := by
  by_contra hn
  have h0:(P i).totalDegree=0:=by omega
  have hC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  obtain ⟨x,hx⟩:=irred_nonempty_actual (h.2 j).1
  have hxP:x∈systemZeros P := by rw [h.1];exact mem_iUnion.mpr ⟨j,hx⟩
  have H:=hxP i
  rw [hC,MvPolynomial.eval_C] at H
  apply hi
  rw [hC,H,map_zero]

theorem projected_pure_cover {n m r d:ℕ} {P:Fin m → CoordRing (n+1)}
    {W:Fin r→Set (ComplexCoords (n+1))} (h:PureSystemCover (d:=d) P W)
    (i:Fin m) (c:RealCoords (n+1)) (hc:∀ i,c i≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent (P i).totalDegree (P i))≠0)
    {m':ℕ} {Q:Fin m' → CoordRing n}
    (hproj:(hypersurfaceFiberLine c) '' systemZeros P=systemZeros Q) :
    PureSystemCover (d:=d) Q (fun j=>(hypersurfaceFiberLine c) '' W j) := by
  constructor
  · rw [←hproj,h.1,Set.image_iUnion]
  · intro j
    have hp : P i∈vanishingIdeal (W j) := by
      intro z hz
      have hzP:z∈systemZeros P := by rw [h.1];exact mem_iUnion.mpr ⟨j,hz⟩
      exact hzP i
    exact actual_monic_projection_image (h.2 j).1 (h.2 j).2 hp c hc htop

/-- True separating equation of each genuine irreducible component of a
pure-dimensional union, degree at most D^(2^n). No component equation
or degree bound is assumed. The cone polynomial preserves the target
exterior point throughout all successive eliminated coordinates. -/
theorem pure_component_separation (n d m r D:ℕ) (hd:d<n) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W)
    (j:Fin r) (x:ComplexCoords n) (hx:x∉W j) :
    ∃ F:CoordRing n,F.totalDegree≤D^(2^n) ∧ F∈vanishingIdeal (W j) ∧ MvPolynomial.eval x F≠0 := by
  induction n generalizing d m r D with
  | zero => omega
  | succ n ih =>
    obtain ⟨i,hi⟩:=pure_system_nonzero hW hd
    have hPi_pos:=member_equation_positive_degree hW j hi
    have hPd : P i∈vanishingIdeal (W j) := by
      intro z hz
      have hzP:z∈systemZeros P := by rw [hW.1];exact mem_iUnion.mpr ⟨j,hz⟩
      exact hzP i
    by_cases he:d=n
    · have hdim: ringKrullDim (CoordRing (n+1)⧸vanishingIdeal (W j))=(n:WithBot ℕ∞):=by
        change complexDimension (W j)=_
        rw [(hW.2 j).2,he]
      obtain ⟨f,hf,hfI⟩:=codim_one_prime_principal (hW.2 j).1.2 hdim
      have hfdeg:f.totalDegree≤D := by
        rw [hfI,Ideal.mem_span_singleton] at hPd
        obtain ⟨b,hb⟩:=hPd
        have hbn:b≠0:=fun h=>hi (by rw [hb,h,mul_zero])
        have H:=hP i
        rw [hb,totalDegree_mul_of_isDomain hf.ne_zero hbn] at H
        omega
      refine ⟨f,hfdeg.trans ?_,hfI.symm ▸ Ideal.subset_span (mem_singleton f),?_⟩
      · have hh:1≤(2:ℕ)^(n+1):=Nat.one_le_pow _ _ (by decide)
        simpa using Nat.pow_le_pow_right hD hh
      · intro hf0
        apply hx
        rw [(hW.2 j).1.1,hfI,zeroLocus_span]
        intro p hp
        rw [mem_singleton_iff.mp hp]
        exact hf0
    · have hdn:d+1<n+1 := by omega
      obtain ⟨c,hc,htop,hx'⟩:=actual_avoiding_monic_direction (hW.2 j).1 (hW.2 j).2 hdn hx hi
      obtain ⟨m',Q,hproj,hQ,hfiber⟩:=system_projection_direction D hP i hi hPi_pos c hc htop
      let W':Fin r→Set (ComplexCoords n):=fun l=>(hypersurfaceFiberLine c) '' W l
      have hW':PureSystemCover (d:=d) Q W' :=
        projected_pure_cover hW i c hc htop hproj
      obtain ⟨f,hf,hfI,hfx⟩:=ih d m' r (D^2) (by omega) (Nat.succ_le_of_lt (pow_pos (by omega :0<D) 2)) Q hQ W' hW' j _ hx'
      let F:=realLinearPullback (elimRows c) f
      refine ⟨F,(realLinearPullback_degree _ _).trans ?_,?_,?_⟩
      · rw [pow_succ (2:ℕ) n, Nat.mul_comm (2^n) 2]
        rw [←pow_mul] at hf
        exact hf
      · intro z hz
        rw [realLinearPullback_eval,elimRows_projection]
        exact hfI _ ⟨z,hz,rfl⟩
      · unfold F
        rw [realLinearPullback_eval,elimRows_projection]
        exact hfx

theorem pure_component_equations (n d m r D:ℕ) (hd:d<n) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W) (j:Fin r) :
    ∃ (m':ℕ) (Q:Fin m' → CoordRing n),W j=systemZeros Q ∧ ∀ i,(Q i).totalDegree≤D^(2^n) := by
  let S:={F:CoordRing n|F.totalDegree≤D^(2^n) ∧ F∈vanishingIdeal (W j)}
  obtain ⟨m',Q,hQ,hQeq⟩:=finite_equations_subfamily S
  refine ⟨m',Q,?_,fun i=>(hQ i).1⟩
  change W j={x|∀ i,MvPolynomial.eval x (Q i)=0}
  rw [←hQeq]
  ext x
  constructor
  · intro hx p hp
    exact hp.2 x hx
  · intro hx
    by_contra hn
    obtain ⟨F,hF,hFI,hFx⟩:=pure_component_separation n d m r D hd hD P hP W hW j x hn
    exact hFx (hx F ⟨hF,hFI⟩)

end
end R163.Actual
