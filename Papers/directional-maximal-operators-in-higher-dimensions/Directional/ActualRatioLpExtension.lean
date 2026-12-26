import Directional.ActualRatioVector
namespace Directional
open MeasureTheory Set Filter R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

/-- Actual all-data square multiplier. The codomain is the Lebesgue
Lp space of finite Euclidean (ℓ²) vectors. The operator is the unique
bounded extension of the true Fourier multiplier vector on Schwartz
functions, not a new abstract multiplier postulated by an assumption. -/
theorem actual_ratio_square_Lp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    {p:ℝ}(hp:1<p) [Fact (1≤ENNReal.ofReal p)]:
    ∃ T:Lp ℂ (ENNReal.ofReal p) (volume:Measure (DSpace n)) →L[ℂ]
          Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)),
      (∀ f:SchwartzMap (DSpace n) ℂ,T (f.toLp (ENNReal.ofReal p) volume)=
        (ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)) ∧
      (∀ f,‖T f‖≤ratioVectorC Γ p*‖f‖) :=by
  let e:=ENNReal.ofReal p
  let X:=Lp ℂ e (volume:Measure (DSpace n))
  let Y:=Lp (EuclideanSpace ℂ J) e (volume:Measure (DSpace n))
  let A:SchwartzMap (DSpace n) ℂ→ₗ[ℂ]X:=(SchwartzMap.toLpCLM ℂ ℂ e volume).toLinearMap
  have hA:Function.Injective A:=SchwartzMap.injective_toLp e volume
  let P:=LinearMap.range A
  let U:SchwartzMap (DSpace n) ℂ≃ₗ[ℂ]P:=LinearEquiv.ofInjective A hA
  let T₀:P→ₗ[ℂ]Y:=(ratioVectorSchwartzLinear Γ J hp).comp U.symm.toLinearMap
  have hNorm:∀u:P,‖T₀ u‖≤ratioVectorC Γ p*‖u‖:=by
    intro u
    have H:=ratioVector_norm_bound Γ J (U.symm u) hp
    have hU:((U.symm u).toLp e volume:X)=u.val:=by
      have H0:=congrArg Subtype.val (U.apply_symm_apply u)
      exact H0
    rw [hU] at H
    exact H
  let T₁:P→L[ℂ]Y:=T₀.mkContinuous (ratioVectorC Γ p) hNorm
  let i:P→L[ℂ]X:=P.subtypeL
  have hi:DenseRange i:=by
    have H:DenseRange A:=actual_schwartz_dense_Lp (n+1) e ENNReal.ofReal_ne_top
    have he:Set.range i=Set.range A:=by
      ext f
      constructor
      · rintro ⟨u,rfl⟩
        exact u.property
      · rintro ⟨g,rfl⟩
        exact ⟨⟨A g,⟨g,rfl⟩⟩,rfl⟩
    change Dense (Set.range i)
    rwa [he]
  have hInd:IsUniformInducing i:=isUniformInducing_val (P:Set X)
  let T:X→L[ℂ]Y:=T₁.extend i hi hInd
  have hT:∀u:P,T (i u)=T₁ u:=fun u=>ContinuousLinearMap.extend_eq T₁ i hi hInd u
  refine ⟨T,?_ ,?_⟩
  · intro f
    have he:i (U f)=f.toLp e volume:=rfl
    rw [←he,hT]
    change ratioVectorSchwartzLinear Γ J hp (U.symm (U f))=_
    rw [U.symm_apply_apply]
    rfl
  · intro f
    refine hi.induction_on (p:=fun x:X=>‖T x‖≤ratioVectorC Γ p*‖x‖) f ?_ ?_
    · exact isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
    · intro u
      rw [hT]
      exact hNorm u

/-- A single finite constant depending only on dimension and p works
for every subset of coordinate pairs and every finite set of
multiplier indices, on the entire actual Lp space. -/
theorem actual_ratio_square_allLp_uniform (n:ℕ){p:ℝ}(hp:1<p)
    [Fact (1≤ENNReal.ofReal p)]:
    ∃ C:ℝ,0<C ∧ ∀(Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ)),
      ∃ T:Lp ℂ (ENNReal.ofReal p) (volume:Measure (DSpace n)) →L[ℂ]
          Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)),
        (∀ f:SchwartzMap (DSpace n) ℂ,T (f.toLp (ENNReal.ofReal p) volume)=
          (ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)) ∧
        ∀ f,‖T f‖≤C*‖f‖:=by
  classical
  let C:ℝ:=1+∑ Γ:Finset (CoordinatePair (n+1)),ratioVectorC Γ p
  have hC:0<C:=by
    dsimp [C]
    have H:0≤∑ Γ:Finset (CoordinatePair (n+1)),ratioVectorC Γ p:=
      Finset.sum_nonneg fun _ _=>ratioVectorC_nonneg _ _
    linarith
  refine ⟨C,hC,?_⟩
  intro Γ J
  obtain ⟨T,hT,hNorm⟩:=actual_ratio_square_Lp Γ J hp
  refine ⟨T,hT,fun f=>(hNorm f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have H:ratioVectorC Γ p≤∑ Γ':Finset (CoordinatePair (n+1)),ratioVectorC Γ' p:=
    Finset.single_le_sum (f:=fun Γ':Finset (CoordinatePair (n+1))=>ratioVectorC Γ' p) (fun _ _=>ratioVectorC_nonneg _ _) (Finset.mem_univ Γ)
  dsimp [C];linarith
end
end Directional
