import R163.ActualControlledProjection

namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem linearComponentPoly_degree {n d:ℕ} (L:ComplexCoords n →ₗ[ℂ] ComplexCoords d) (i:Fin d):
    (linearComponentPoly L i).totalDegree≤1 := by
  unfold linearComponentPoly
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

theorem equations_finite_section_degree {n m d D:ℕ} (P:Fin m → CoordRing n)
    (hD:1≤D) (hP:∀ i,(P i).totalDegree≤D) : AffineDegreeLE (systemZeros P) d (D^(2^n-1)) := by
  intro L y hfin
  let Q:Fin (m+d) → CoordRing n:=Fin.addCases P (fun i=>linearComponentPoly L i-MvPolynomial.C (y i))
  have hQ:∀ i,(Q i).totalDegree≤D := by
    intro i
    refine Fin.addCases (fun j=>by simpa [Q] using hP j) (fun j=>?_) i
    simp only [Q,Fin.addCases_right]
    exact (totalDegree_sub _ _).trans (by rw [totalDegree_C,max_eq_left (Nat.zero_le _)];exact (linearComponentPoly_degree L j).trans hD)
  have hT:systemZeros Q=systemZeros P∩L⁻¹' {y}:=by
    ext x
    change (∀ i,MvPolynomial.eval x (Q i)=0)↔_
    constructor
    · intro h
      refine ⟨fun i=>?_,?_⟩
      · simpa [Q] using h (Fin.castAdd d i)
      · funext i
        simpa only [Q,Fin.addCases_right,map_sub,MvPolynomial.eval_C,linearComponentPoly_eval,sub_eq_zero] using h (Fin.natAdd m i)
    · intro h i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simpa [Q] using h.1 j
      · simpa only [Q,Fin.addCases_right,map_sub,MvPolynomial.eval_C,linearComponentPoly_eval,sub_eq_zero] using congrFun h.2 j
  rw [←hT]
  exact actual_finite_system_bound n _ D hD Q hQ (hT.symm ▸ hfin)

theorem pure_system_component_count {n d m r D:ℕ} (hd:d≤n) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W)
    (hsep:∀ i j,i≠j→¬W i⊆W j) : r≤D^(2^n-1) := by
  classical
  by_cases hr:0<r
  · obtain ⟨M,hM,hfiber,_⟩:=common_pure_normalization n d m r D hd hr hD P hP W hW
    let L:=complexMatrixProjection M
    have honto:∀ j,L '' W j=univ:=by
      intro j
      obtain ⟨g,hgi,hgint,hg⟩:=hM j
      exact linearNormalization_surjective (hW.2 j).1.1 g M hg hgint hgi
    have havoid: ∀ p:Fin r×Fin r,∃ F:CoordRing d,F≠0 ∧
        (p.1≠p.2→∀ x∈W p.1∩W p.2,MvPolynomial.eval (L x) F=0) := by
      intro p
      by_cases h:p.1=p.2
      · exact ⟨1,one_ne_zero,fun h'=>False.elim (h' h)⟩
      · have hAlg:=inter_algebraic (hW.2 p.1).1.1 (hW.2 p.2).1.1
        have hlt:=proper_dimension_drop (hW.2 p.1).1 hAlg ⟨inter_subset_left,fun hsub=>hsep _ _ h (hsub.trans inter_subset_right)⟩
        rw [(hW.2 p.1).2] at hlt
        obtain ⟨F,hF,hFa⟩:=actual_image_polynomial_of_dim_lt hAlg (dim_lt_nat_of_add_one_le hlt) L
        exact ⟨F,hF,fun _=>hFa⟩
    choose F hF hFa using havoid
    let G:=∏ p:Fin r×Fin r,F p
    have hG:G≠0:=Finset.prod_ne_zero_iff.mpr (fun p _=>hF p)
    have hz:∃ y:RealCoords d,MvPolynomial.eval (realEmbed y) G≠0 := by
      by_contra! hn
      exact hG (complexPoly_eq_zero_of_real_eval _ hn)
    obtain ⟨y,hy⟩:=hz
    have hchoose:∀ j,∃ x∈W j,L x=realEmbed y:=by
      intro j
      have hx:realEmbed y∈L '' W j:=by rw [honto];exact mem_univ _
      exact hx
    choose x hx hxy using hchoose
    have hinj:Function.Injective x:=by
      intro i j heq
      by_contra hn
      have hh:=hFa (i,j) hn (x i) ⟨hx i,heq.symm ▸ hx j⟩
      rw [hxy] at hh
      apply hy
      unfold G
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i,j)) hh
    let T:=systemZeros P∩L⁻¹' {realEmbed y}
    have hTF:T.Finite:=(hfiber (realEmbed y)).1
    have hxs:∀ j,x j∈T := by
      intro j
      refine ⟨?_,hxy j⟩
      rw [hW.1]
      exact mem_iUnion.mpr ⟨j,hx j⟩
    have HH: (Finset.univ.image x : Finset (ComplexCoords n))⊆hTF.toFinset:=by
      intro z hz
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hz
      exact hTF.mem_toFinset.mpr (hxs j)
    have hh:=Finset.card_le_card HH
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,←Set.ncard_eq_toFinset_card _ hTF] at hh
    exact hh.trans (hfiber (realEmbed y)).2
  · have he:r=0:=by omega
    rw [he]
    exact Nat.zero_le _

theorem pure_system_total_degree {n d m r D:ℕ} (hd:d<n) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W)
    (hsep:∀ i j,i≠j→¬W i⊆W j) : VarietyBudget d (D^(4^n-1)) (systemZeros P) := by
  let b:=D^((2^n)*(2^n-1))
  have hb:1≤b:=Nat.one_le_pow _ _ (by omega)
  refine ⟨r,W,fun _=>d,fun _=>b,hW.1,?_,?_⟩
  · intro j
    refine ⟨le_rfl,(hW.2 j).1,(hW.2 j).2,hb,?_⟩
    obtain ⟨s,Q,hQ,hQdeg⟩:=pure_component_equations n d m r D hd hD P hP W hW j
    rw [hQ,show b=(D^(2^n))^(2^n-1) by dsimp [b]; rw [←pow_mul]]
    exact equations_finite_section_degree Q (Nat.one_le_pow _ _ (by omega)) hQdeg
  · have hcount:=pure_system_component_count hd.le hD P hP W hW hsep
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc r*b≤D^(2^n-1)*b:=Nat.mul_le_mul_right _ hcount
      _=D^(4^n-1):=by
        dsimp [b]
        rw [←pow_add]
        congr 1
        have h:0<(2:ℕ)^n:=pow_pos (by decide) _
        rw [show 4^n=(2:ℕ)^n*2^n by rw [←mul_pow];norm_num]
        rw [Nat.mul_sub_left_distrib, mul_one]
        have hle : (2:ℕ)^n≤2^n*2^n := by simpa using Nat.mul_le_mul_left (2^n) (show 1≤2^n by omega)
        omega

theorem actual_wall_coarse_budget {n k B D:ℕ} {V:Set (ComplexCoords n)}
    (hV:IrredBudget (k+1) B V) (hk:k<n) (hBD:B≤D)
    (g:CoordRing (k+1)→ₐ[ℂ](CoordRing n⧸vanishingIdeal V)) (M:Fin (k+1)→RealCoords n)
    (hgi:Function.Injective g) (hgin:g.IsIntegral)
    (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (q:MvPolynomial (Fin (k+1)) ℝ) (hq:q≠0) (hqD:q.totalDegree≤D) :
    VarietyBudget k (B*D^(4^n-1)) (actualWall V (complexMatrixProjection M) q) := by
  obtain ⟨s,P,hP,hPd⟩:=actual_lowDegreeEquationBridge n _ _ V hV
  let F:=realLinearPullback M (MvPolynomial.map Complex.ofRealHom q)
  let Q:Fin (s+1) → CoordRing n:=Fin.cons F P
  have hQ:∀ i,(Q i).totalDegree≤D := by
    intro i
    cases i using Fin.cases
    · exact (realLinearPullback_degree _ _).trans ((Finset.sup_mono (support_map_subset _ _)).trans hqD)
    · exact (hPd _).trans hBD
  have hT:systemZeros Q=actualWall V (complexMatrixProjection M) q := by
    ext x
    change (∀ i,MvPolynomial.eval x (Q i)=0)↔(x∈V ∧ MvPolynomial.eval (complexMatrixProjection M x) (MvPolynomial.map Complex.ofRealHom q)=0)
    rw [Fin.forall_fin_succ,hP]
    simp only [Q,Fin.cons_zero,Fin.cons_succ]
    unfold F
    rw [realLinearPullback_eval,and_comm]
    rfl
  obtain ⟨r,W,hW,hWI⟩:=actual_wall_pure_cover hV.1 g M hgi hgin hg q hq
  have hc:PureSystemCover (d:=k) Q W:=⟨hT.trans hW,fun i=>⟨(hWI i).1,(hWI i).2.1⟩⟩
  have hbudget:=pure_system_total_degree hk (hV.2.2.1.trans hBD) Q hQ W hc (fun i j h=> (hWI i).2.2 j h)
  rw [hT] at hbudget
  obtain ⟨r,part,d,b,hW,hpart,hsum⟩:=hbudget
  exact ⟨r,part,d,b,hW,hpart,hsum.trans (by simpa using Nat.mul_le_mul_right (D^(4^n-1)) hV.2.2.1)⟩

end
end R163.Actual
