import R163.ActualFullMain

/-! Real finite linear normalizations are dense in the real coefficient
space. This permits an independent genuine projective generic section
condition to be met, without assuming an affine degree budget. -/
namespace R163.Actual
open Set Ideal MvPolynomial RingHom Matrix
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem exists_real_linear_direction_in_open {n:ℕ} {p:CoordRing n} (hp:p≠0)
    (U:Set (RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ c∈U,(∀ i,c i≠0)∧MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0 := by
  classical
  let q := (∏ i:Fin n,MvPolynomial.X i)*homogeneousComponent p.totalDegree p
  have hq:q≠0:=mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>MvPolynomial.X_ne_zero i)) (topHomogeneous_ne_zero hp)
  obtain ⟨c,hcU,hc⟩ : ∃ c∈U,MvPolynomial.eval (realEmbed c) q≠0 := by
    by_contra! H
    exact hq (complexPoly_zero_of_real_open q U hU hne H)
  rw [show q=(∏ i:Fin n,MvPolynomial.X i)*homogeneousComponent p.totalDegree p from rfl,map_mul,map_prod] at hc
  simp only [MvPolynomial.eval_X] at hc
  refine ⟨c,hcU,?_,right_ne_zero_of_mul hc⟩
  intro i hi
  have hz : ∏ i:Fin n,realEmbed c i=0:=Finset.prod_eq_zero (Finset.mem_univ i) (by simp [realEmbed,hi])
  exact hc (by rw [hz,zero_mul])

theorem dense_nonsingular_minor {m n:ℕ} (e:Fin m→Fin n) (hei:Function.Injective e)
    (U:Set (Fin m→RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ M∈U,Matrix.det (fun i j:Fin m=>M i (e j))≠0 := by
  obtain ⟨M0,hM0⟩:=hne
  let A:Matrix (Fin m) (Fin m) ℝ:=fun i j=>M0 i (e j)
  let f (t:ℝ):Fin m→RealCoords n:=fun i j=>M0 i j+(if j=e i then t else 0)
  have hf:Continuous f:=by
    apply continuous_pi;intro i;apply continuous_pi;intro j
    by_cases hj:j=e i
    · simpa [f,hj] using (continuous_const.add continuous_id : Continuous (fun t:ℝ=>M0 i j+t))
    · simpa [f,hj] using (continuous_const : Continuous (fun _:ℝ=>M0 i j))
  have hpre:=hf.isOpen_preimage U hU
  have h0:(0:ℝ)∈f⁻¹'U:=by simpa [f] using hM0
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hpre 0 h0
  let P:=(-A).charpoly
  have hP:P≠0:=(Matrix.charpoly_monic _).ne_zero
  obtain ⟨t,ht,htP⟩:∃ t∈Ioo (-ε) ε,P.eval t≠0:=by
    by_contra! H
    have hi := Set.Ioo_infinite (show -ε<ε by linarith)
    exact hP (P.eq_zero_of_infinite_isRoot (hi.mono H))
  refine ⟨f t,hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt];exact ht),?_⟩
  rw [Matrix.eval_charpoly] at htP
  have he:(fun i j:Fin m=>f t i (e j):Matrix (Fin m) (Fin m) ℝ)=Matrix.scalar (Fin m) t-(-A):=by
    ext i j
    simp only [f,Matrix.sub_apply,Matrix.neg_apply,Matrix.scalar_apply,Matrix.diagonal_apply,A,sub_neg_eq_add]
    by_cases h:i=j
    · subst j;simp [add_comm]
    · have h':j≠i:=Ne.symm h
      simp [h,h',show e j≠e i from fun he=>h' (hei he)]
  rwa [he]

theorem real_minor_surjectivity {m n:ℕ} {e:Fin m→Fin n} (hei:Function.Injective e)
    (M:Fin m→RealCoords n)
    (hM:Matrix.det (fun i j:Fin m=>M i (e j))≠0):
    Function.Surjective (realMatrixProjection M) := by
  classical
  let A:Matrix (Fin m) (Fin m) ℝ:=fun i j=>M i (e j)
  have hA:IsUnit A:=(Matrix.isUnit_iff_isUnit_det A).mpr hM.isUnit
  have hi:Function.Injective A.mulVecLin:=Matrix.mulVec_injective_iff_isUnit.mpr hA
  have hs:Function.Surjective A.mulVecLin:=LinearMap.injective_iff_surjective.mp hi
  intro y
  obtain ⟨w,hw⟩:=hs y
  let x:RealCoords n:=fun j=>∑ k:Fin m,if e k=j then w k else 0
  refine ⟨x,?_⟩
  ext i
  change ∑ j:Fin n,M i j*x j=y i
  simp only [x,Finset.mul_sum]
  rw [Finset.sum_comm]
  have H : ∀ k:Fin m,(∑ j:Fin n,M i j*(if e k=j then w k else 0))=M i (e k)*w k:= by
    intro k
    rw [Finset.sum_eq_single (e k)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [H]
  exact congrFun hw i

theorem real_square_normalization {n:ℕ} (M:Fin n→RealCoords n)
    (hM:Matrix.det (M:Matrix (Fin n) (Fin n) ℝ)≠0):
    ∃ g:CoordRing n→ₐ[ℂ](CoordRing n⧸vanishingIdeal (univ:Set (ComplexCoords n))),
      Function.Injective g∧g.IsIntegral∧
      ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)) := by
  classical
  let A:Matrix (Fin n) (Fin n) ℂ:=fun i j=>(M i j:ℂ)
  have hA : A.det≠0:=by
    have H:Complex.ofRealHom.mapMatrix (M:Matrix (Fin n) (Fin n) ℝ)=A:=rfl
    rw [←H,←Complex.ofRealHom.map_det]
    exact fun h=>hM (Complex.ofReal_injective (by simpa using h))
  have hAi:Function.Injective A.mulVecLin:=Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr hA.isUnit)
  have hAs:Function.Surjective A.mulVecLin:=LinearMap.injective_iff_surjective.mp hAi
  let L:=complexMatrixProjection M
  have hL:L=A.mulVecLin:=rfl
  let E:=LinearEquiv.ofBijective L (hL.symm ▸ ⟨hAi,hAs⟩)
  let f:CoordRing n→ₐ[ℂ]CoordRing n:=MvPolynomial.aeval (linearComponentPoly L)
  have hfi:Function.Injective f:=by
    intro p q hpq
    apply MvPolynomial.funext
    intro z
    obtain ⟨x,hx⟩:=hAs z
    have H:=congrArg (MvPolynomial.eval x) hpq
    change MvPolynomial.eval x (complexLinearPullback L p)=MvPolynomial.eval x (complexLinearPullback L q) at H
    rw [complexLinearPullback_eval,complexLinearPullback_eval,hL,hx] at H
    exact H
  have hfs:Function.Surjective f:=by
    intro q
    refine ⟨complexLinearPullback E.symm.toLinearMap q,?_⟩
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (complexLinearPullback L (complexLinearPullback E.symm.toLinearMap q))=_
    rw [complexLinearPullback_eval,complexLinearPullback_eval]
    exact congrArg (fun y=>MvPolynomial.eval y q) (E.symm_apply_apply x)
  let I:=vanishingIdeal (univ:Set (ComplexCoords n))
  let g:CoordRing n→ₐ[ℂ](CoordRing n⧸I):=(Ideal.Quotient.mkₐ ℂ I).comp f
  have hi:Function.Injective (Ideal.Quotient.mkₐ ℂ I):=
    ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (actual_vanishingIdeal_univ n)).1
  refine ⟨g,hi.comp hfi,isIntegral_of_surjective _ ((Ideal.Quotient.mkₐ_surjective ℂ _).comp hfs),?_⟩
  intro i
  change Ideal.Quotient.mk I (complexLinearPullback L (MvPolynomial.X i))=Ideal.Quotient.mk I (realLinearForm (M i))
  congr 1
  apply MvPolynomial.funext
  intro x
  rw [complexLinearPullback_eval,MvPolynomial.eval_X,realLinearForm_eval]
  rfl

/-- Arbitrarily close real finite linear normalizations of the actual
irreducible algebraic set, in the coefficient topology. -/
theorem actual_normalization_dense (n k:ℕ) {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (U:Set (Fin k→RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty) :
    ∃ (M:Fin k→RealCoords n),M∈U∧
      ∃ g:CoordRing k→ₐ[ℂ](CoordRing n⧸vanishingIdeal V),
        Function.Injective g∧g.IsIntegral∧
        ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)) := by
  induction n generalizing k with
  | zero =>
    have hkn:=actual_irred_dimension_le_ambient hV hd
    have hk:k=0:=by omega
    subst k
    have hV0:V=univ:=actual_full_dim_univ hV.1 hd
    rw [hV0]
    obtain ⟨M,hM⟩:=hne
    refine ⟨M,hM,Ideal.Quotient.mkₐ ℂ _,?_,isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _),fun i=>Fin.elim0 i⟩
    exact ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (actual_vanishingIdeal_univ 0)).1
  | succ n ih =>
    have hkn:=actual_irred_dimension_le_ambient hV hd
    by_cases hk:k=n+1
    · subst k
      have hV0:V=univ:=actual_full_dim_univ hV.1 hd
      rw [hV0]
      obtain ⟨M,hM,hdet⟩:=dense_nonsingular_minor _root_.id Function.injective_id U hU hne
      exact ⟨M,hM,real_square_normalization M (by exact hdet)⟩
    · have hkle:k≤n:=by omega
      let e:Fin k→Fin n:=Fin.castLE hkle
      have hei:Function.Injective e:=Fin.castLE_injective hkle
      obtain ⟨M0,hM0,hdet⟩:=dense_nonsingular_minor (Fin.succ ∘ e) (fun i j h=>hei (Fin.ext (by have hh:=congrArg Fin.val h; simp only [Function.comp_apply,Fin.val_succ] at hh;omega))) U hU hne
      let T:Fin k→RealCoords n:=fun i j=>M0 i j.succ
      have hs:Function.Surjective (realMatrixProjection T):=real_minor_surjectivity hei T hdet
      obtain ⟨z,hz⟩:=hs (fun i=> -(M0 i 0))
      let c0:RealCoords (n+1):=Fin.cons 1 z
      let F (c:RealCoords (n+1)):Fin k→RealCoords (n+1):=fun i=>elimLiftRow c (T i)
      have hF0:F c0=M0:=by
        funext i j
        cases j using Fin.cases with
        | zero =>
          simp only [F,elimLiftRow,Fin.cons_zero,c0,Fin.cons_succ,div_one]
          exact neg_eq_iff_eq_neg.mpr (congrFun hz i)
        | succ j => rfl
      have hc0:c0 0≠0:=by simp [c0]
      have hcont:ContinuousAt F c0:=by
        apply continuousAt_pi.mpr; intro i
        apply continuousAt_pi.mpr; intro j
        cases j using Fin.cases with
        | zero =>
          simp only [F,elimLiftRow,Fin.cons_zero]
          simp_rw [←Finset.sum_div]
          exact (((continuous_finset_sum _ (fun l _ => continuous_const.mul (continuous_apply l.succ))).continuousAt).div (continuous_apply 0).continuousAt hc0).neg
        | succ j => exact continuousAt_const
      have hpre:F⁻¹'U∈𝓝 c0:=hcont (hU.mem_nhds (by rwa [hF0]))
      obtain ⟨W,hWsub,hWopen,hcW⟩:=mem_nhds_iff.mp hpre
      have hIn:(vanishingIdeal V)≠⊥:=by
        intro he
        have hVu:V=univ:=by rw [hV.1,he,MvPolynomial.zeroLocus_bot];rfl
        have hdim:complexDimension V=((n+1:ℕ):WithBot ℕ∞):=by
          rw [hVu]
          change ringKrullDim (CoordRing (n+1)⧸vanishingIdeal (univ:Set (ComplexCoords (n+1))))=_
          rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
        rw [hd] at hdim
        exact hk (by exact_mod_cast hdim)
      obtain ⟨p,hp,hp0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hIn
      obtain ⟨c,hcW',hc,htop⟩:=exists_real_linear_direction_in_open hp0 W hWopen ⟨c0,hcW⟩
      have hFc:F c∈U:=hWsub hcW'
      let W' := (hypersurfaceFiberLine c) '' V
      have hW':IsIrreducibleAlgebraic W'∧complexDimension W'=(k:WithBot ℕ∞):=
        actual_monic_projection_image hV hd hp c hc htop
      let G (M:Fin k→RealCoords n):Fin k→RealCoords (n+1):=fun i=>elimLiftRow c (M i)
      have hG:Continuous G:=by
        apply continuous_pi;intro i;apply continuous_pi;intro j
        cases j using Fin.cases with
        | zero =>
          simp only [G,elimLiftRow,Fin.cons_zero]
          exact (continuous_finset_sum _ (fun l _ => ((((continuous_apply l).comp (continuous_apply i)).mul continuous_const).div_const _))).neg
        | succ j => exact (continuous_apply j).comp (continuous_apply i)
      obtain ⟨M,hMU,g,hgi,hgin,hg⟩:=ih k hW'.1 hW'.2 (G⁻¹'U) (hG.isOpen_preimage _ hU) ⟨T,hFc⟩
      exact ⟨G M,hMU,actual_normalization_step_lift hV hp c hc htop M ⟨g,hgi,hgin,hg⟩⟩


end
end R163.Actual
