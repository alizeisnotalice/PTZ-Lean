import R163.ActualPowerZeroBound

/-! A common actual real-linear finite normalization for a pure-dimensional
system, retaining controlled equations of an arbitrary sub-system. -/
namespace R163.Actual
open Set Ideal MvPolynomial RingHom
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

theorem actual_vanishingIdeal_univ (n:ℕ):vanishingIdeal (univ:Set (ComplexCoords n))=⊥ := by
  ext p
  constructor
  · intro hp
    rw [Ideal.mem_bot]
    apply complexPoly_eq_zero_of_real_eval
    intro x
    exact hp _ (mem_univ _)
  · intro hp
    rw [Ideal.mem_bot] at hp
    rw [hp]
    exact Ideal.zero_mem _

theorem actual_full_dim_univ {n:ℕ} {V:Set (ComplexCoords n)} (hV:IsAlgebraic V)
    (hd:complexDimension V=(n:WithBot ℕ∞)):V=univ := by
  have hU:IsIrreducibleAlgebraic (univ:Set (ComplexCoords n)):=by
    refine ⟨?_,?_⟩
    · change (univ:Set (ComplexCoords n))=zeroLocus (vanishingIdeal univ)
      rw [actual_vanishingIdeal_univ,MvPolynomial.zeroLocus_bot]
      rfl
    · rw [actual_vanishingIdeal_univ]
      exact Ideal.bot_prime
  have hdim:complexDimension (univ:Set (ComplexCoords n))=(n:WithBot ℕ∞):=by
    change ringKrullDim (CoordRing n ⧸ vanishingIdeal (univ:Set (ComplexCoords n)))=_
    rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
  by_cases he:V=univ
  · exact he
  · have hsub:V ⊂ univ := ⟨subset_univ _,fun h=>he (eq_univ_of_univ_subset h)⟩
    have h:=proper_dimension_drop hU hV hsub
    rw [hd,hdim] at h
    exfalso
    have h' : ((n+1:ℕ):WithBot ℕ∞)≤(n:WithBot ℕ∞):=by exact_mod_cast h
    have h'':n+1≤n:=by exact_mod_cast h'
    omega

theorem complexMatrixProjection_identity (n:ℕ):
    complexMatrixProjection (fun i j:Fin n=>if j=i then 1 else 0)=LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j:Fin n,Complex.ofReal (if j=i then 1 else 0)*x j)=x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji;simp [hji]
  · simp

theorem complexMatrixProjection_lift {n d:ℕ} (c:RealCoords (n+1)) (M:Fin d→RealCoords n):
    complexMatrixProjection (fun i=>elimLiftRow c (M i))=
      (complexMatrixProjection M).comp (hypersurfaceFiberLine c) := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j:Fin (n+1), (elimLiftRow c (M i) j:ℂ)*x j)=
      ∑ j:Fin n,(M i j:ℂ)*(x j.succ-(c j.succ:ℂ)/(c 0:ℂ)*x 0)
  rw [Fin.sum_univ_succ]
  simp only [elimLiftRow,Fin.cons_zero,Fin.cons_succ,Complex.ofReal_neg]
  push_cast
  simp only [mul_sub,Finset.sum_sub_distrib]
  have hh : (∑ j:Fin n, (M i j:ℂ)*(c j.succ:ℂ)/(c 0:ℂ))*x 0=
      ∑ j:Fin n, (M i j:ℂ)*((c j.succ:ℂ)/(c 0:ℂ)*x 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _;ring
  rw [neg_mul,hh]; ring

theorem actual_normalization_step_lift {n d:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:IsIrreducibleAlgebraic V) {F:CoordRing (n+1)} (hF:F∈vanishingIdeal V)
    (c:RealCoords (n+1)) (hc:∀ i,c i≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F)≠0)
    (M:Fin d→RealCoords n)
    (hM:∃ g:CoordRing d→ₐ[ℂ](CoordRing n⧸vanishingIdeal ((hypersurfaceFiberLine c) '' V)),
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i))) :
    ∃ g:CoordRing d→ₐ[ℂ](CoordRing (n+1)⧸vanishingIdeal V),
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (elimLiftRow c (M i))) := by
  let f:=linearElimStep (vanishingIdeal V) c (hc 0)
  have hf:f.IsIntegral:=linearElimStep_integral hF hc htop
  let J:=RingHom.ker f.toRingHom
  haveI:(vanishingIdeal V).IsPrime:=hV.2
  haveI : IsDomain (CoordRing (n+1) ⧸ vanishingIdeal V):=Ideal.Quotient.isDomain _
  haveI:J.IsPrime:=by
    unfold J
    rw [RingHom.ker_eq_comap_bot]
    haveI : (⊥:Ideal (CoordRing (n+1)⧸vanishingIdeal V)).IsPrime:=Ideal.bot_prime
    exact Ideal.comap_isPrime _ _
  have himage:(hypersurfaceFiberLine c) '' V=zeroLocus J := by
    rw [←elimRows_projection]
    exact integral_linear_image_eq_kernelZeroLocus hV.1 f _ (linearElimStep_rows V c (hc 0)) hf
  have hvI:vanishingIdeal ((hypersurfaceFiberLine c) '' V)=J := by
    rw [himage]
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  rw [hvI] at hM
  obtain ⟨g,hgi,hgint,hg⟩:=hM
  let φ:=Ideal.kerLiftAlg f
  have hφcomp:φ.comp (Ideal.Quotient.mkₐ ℂ J)=f := by ext; rfl
  have hφint:φ.IsIntegral:=by
    have H:(φ.comp (Ideal.Quotient.mkₐ ℂ J)).IsIntegral:=by rw [hφcomp];exact hf
    exact H.tower_top (Ideal.Quotient.mkₐ ℂ J).toRingHom φ.toRingHom
  refine ⟨φ.comp g,(Ideal.kerLiftAlg_injective f).comp hgi,hgint.trans g.toRingHom φ.toRingHom hφint,?_⟩
  intro i
  change φ (g (MvPolynomial.X i))=_
  have heq:=congrArg (fun q:CoordRing n⧸J=>φ q) (hg i)
  change φ (g (MvPolynomial.X i))=φ (Ideal.Quotient.mk J (realLinearForm (M i))) at heq
  rw [heq]
  change φ ((Ideal.Quotient.mkₐ ℂ J) (realLinearForm (M i)))=_
  have he:=congrArg (fun a:CoordRing n→ₐ[ℂ](CoordRing (n+1)⧸vanishingIdeal V)=>a (realLinearForm (M i))) hφcomp
  change φ ((Ideal.Quotient.mkₐ ℂ J) (realLinearForm (M i)))=f (realLinearForm (M i)) at he
  exact he.trans (linearElimStep_form _ c (hc 0) _)

/-- All components share the same actual finite real-linear projection,
while the additional closed sub-system is eliminated in the same coordinates. -/
theorem common_pure_normalization (n d m r D:ℕ) (hd:d≤n) (hr:0<r) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W)
    :
    ∃ (M:Fin d→RealCoords n),
      (∀ j,∃ g:CoordRing d→ₐ[ℂ](CoordRing n⧸vanishingIdeal (W j)),
        Function.Injective g ∧ g.IsIntegral ∧ ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i))) ∧
      (∀ y, (systemZeros P∩(complexMatrixProjection M)⁻¹' {y}).Finite ∧
        (systemZeros P∩(complexMatrixProjection M)⁻¹' {y}).ncard≤D^(2^n-1)) ∧
      (∀ (m':ℕ) (Q:Fin m' → CoordRing n), (∀ i,(Q i).totalDegree≤D)→systemZeros Q⊆systemZeros P→
      ∃ (s:ℕ) (R:Fin s → CoordRing d),
        (complexMatrixProjection M) '' systemZeros Q=systemZeros R ∧
        ∀ i,(R i).totalDegree≤D^(2^n)) := by
  induction n generalizing d m r D with
  | zero =>
    have hdz:d=0:=by omega
    subst d
    let M:Fin 0→RealCoords 0:=fun i=>Fin.elim0 i
    have hM:complexMatrixProjection M=LinearMap.id:=by
      apply LinearMap.ext;intro x;funext i;exact Fin.elim0 i
    refine ⟨M,?_,?_,?_⟩
    · intro j
      have hj : W j=univ:=actual_full_dim_univ (hW.2 j).1.1 (hW.2 j).2
      refine ⟨Ideal.Quotient.mkₐ ℂ _,?_,isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _),fun i=>Fin.elim0 i⟩
      exact ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (by rw [hj,actual_vanishingIdeal_univ])).1
    · intro y
      rw [hM]
      have hs:systemZeros P∩(LinearMap.id:ComplexCoords 0→ₗ[ℂ]ComplexCoords 0)⁻¹' {y}⊆{y}:=by intro z hz; exact hz.2
      exact ⟨(finite_singleton y).subset hs,by simpa using ncard_le_ncard hs (finite_singleton y)⟩
    · intro m' Q hQ hQP
      refine ⟨m',Q,?_,?_⟩
      · rw [hM];exact Set.image_id _
      · intro i;simpa using hQ i
  | succ n ih =>
    by_cases hdn:d=n+1
    · subst d
      let M:Fin (n+1)→RealCoords (n+1):=fun i j=>if j=i then 1 else 0
      have hM:complexMatrixProjection M=LinearMap.id:=complexMatrixProjection_identity _
      refine ⟨M,?_,?_,?_⟩
      · intro j
        have hj : W j=univ:=actual_full_dim_univ (hW.2 j).1.1 (hW.2 j).2
        refine ⟨Ideal.Quotient.mkₐ ℂ _,?_,isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _),?_⟩
        · exact ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (by rw [hj,actual_vanishingIdeal_univ])).1
        · intro i
          rw [show realLinearForm (M i)=MvPolynomial.X i from realLinearForm_basis i]
          rfl
      · intro y
        rw [hM]
        have hs:systemZeros P∩(LinearMap.id:ComplexCoords (n+1)→ₗ[ℂ]ComplexCoords (n+1))⁻¹' {y}⊆{y}:=by intro z hz; exact hz.2
        have hh : (systemZeros P∩(LinearMap.id:ComplexCoords (n+1)→ₗ[ℂ]ComplexCoords (n+1))⁻¹' {y}).ncard≤1 := by simpa using ncard_le_ncard hs (finite_singleton y)
        exact ⟨(finite_singleton y).subset hs,hh.trans (Nat.one_le_pow _ _ (by omega))⟩
      · intro m' Q hQ hQP
        refine ⟨m',Q,?_,?_⟩
        · rw [hM];exact Set.image_id _
        · intro i
          exact (hQ i).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hD (Nat.one_le_pow _ _ (by decide:0<2)))
    · have hlt:d<n+1:=by omega
      obtain ⟨i,hi⟩:=pure_system_nonzero hW hlt
      have hj:=member_equation_positive_degree hW ⟨0,hr⟩ hi
      obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hi
      obtain ⟨s,P',hPP',hP',hPfiber⟩:=system_projection_direction D hP i hi hj c hc htop
      let W':Fin r→Set (ComplexCoords n):=fun j=>(hypersurfaceFiberLine c) '' W j
      have hW':PureSystemCover (d:=d) P' W':=projected_pure_cover hW i c hc htop hPP'
      obtain ⟨M,hM,hMfiber,hMQ⟩:=ih d s r (D^2) (by omega) hr (Nat.one_le_pow _ _ (by omega)) P' hP' W' hW'
      let N:Fin d→RealCoords (n+1):=fun j=>elimLiftRow c (M j)
      have hN:complexMatrixProjection N=(complexMatrixProjection M).comp (hypersurfaceFiberLine c):=complexMatrixProjection_lift c M
      refine ⟨N,?_,?_,?_⟩
      · intro j
        have hF:P i∈vanishingIdeal (W j):=by
          intro x hx
          have hx':x∈systemZeros P:=by rw [hW.1];exact mem_iUnion.mpr ⟨j,hx⟩
          exact hx' i
        exact actual_normalization_step_lift (hW.2 j).1 hF c hc htop M (hM j)
      · intro y
        let S:=systemZeros P'∩(complexMatrixProjection M)⁻¹' {y}
        let T:=systemZeros P∩(complexMatrixProjection N)⁻¹' {y}
        have hs:S.Finite:=(hMfiber y).1
        have hT:T=(⋃ z∈S,systemZeros P∩(hypersurfaceFiberLine c)⁻¹' {z}):=by
          ext x
          change x∈systemZeros P ∧ complexMatrixProjection N x=y ↔_
          rw [hN]
          simp only [LinearMap.comp_apply,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
          constructor
          · rintro ⟨hx,hxy⟩
            refine ⟨_,⟨?_,hxy⟩,hx,rfl⟩
            rw [←hPP']; exact ⟨x,hx,rfl⟩
          · rintro ⟨z,hz,hx,rfl⟩
            exact ⟨hx,hz.2⟩
        have hTf:T.Finite:=by rw [hT]; exact hs.biUnion (fun z _=>(hPfiber z).1)
        have hIm:(hypersurfaceFiberLine c) '' T⊆S:=by
          rintro z ⟨x,hx,rfl⟩
          refine ⟨?_,?_⟩
          · rw [←hPP'];exact ⟨x,hx.1,rfl⟩
          · have H:=hx.2
            rw [hN] at H
            exact H
        have hbound:=ncard_le_mul_image_of_fibers T hTf (hypersurfaceFiberLine c) D (fun z=>
          (ncard_le_ncard (by intro x hx;exact ⟨hx.1.1,hx.2⟩) (hPfiber z).1).trans (hPfiber z).2)
        refine ⟨hTf,hbound.trans ?_⟩
        calc _≤S.ncard*D:=Nat.mul_le_mul_right _ (ncard_le_ncard hIm hs)
          _≤((D^2)^(2^n-1))*D:=Nat.mul_le_mul_right _ (hMfiber y).2
          _=D^(2^(n+1)-1):=by
            rw [←pow_mul,←pow_succ,show 2*(2^n-1)+1=2^(n+1)-1 by rw [pow_succ];have H:0<(2:ℕ)^n:=pow_pos (by decide) _;omega]
      · intro m' Q hQ hQP
        let Q0:Fin (m'+1) → CoordRing (n+1):=Fin.cons (P i) Q
        have hQ0:∀ j,(Q0 j).totalDegree≤D := by intro j;cases j using Fin.cases <;> simp [Q0,hP,hQ]
        have heQ:systemZeros Q0=systemZeros Q:=by
          ext x
          change (∀ j,MvPolynomial.eval x (Q0 j)=0)↔_
          rw [Fin.forall_fin_succ]
          simp only [Q0,Fin.cons_zero,Fin.cons_succ]
          exact ⟨fun h=>h.2,fun h=>⟨(hQP h) i,h⟩⟩
        obtain ⟨s',Q',hQQ',hQ',_⟩:=system_projection_direction D hQ0 0 hi hj c hc htop
        rw [heQ] at hQQ'
        have hQ'P':systemZeros Q'⊆systemZeros P':=by rw [←hQQ',←hPP'];exact image_mono hQP
        obtain ⟨t,R,hQR,hR⟩:=hMQ s' Q' hQ' hQ'P'
        refine ⟨t,R,?_,?_⟩
        · rw [hN]
          change (complexMatrixProjection M ∘ hypersurfaceFiberLine c) '' systemZeros Q=systemZeros R
          calc _ = (complexMatrixProjection M) '' ((hypersurfaceFiberLine c) '' systemZeros Q) := (Set.image_image _ _ _).symm
            _ = _ := by rw [hQQ',hQR]
        · intro i
          have hh:=hR i
          rw [←pow_mul] at hh
          simpa only [pow_succ,mul_comm] using hh

end
end R163.Actual
