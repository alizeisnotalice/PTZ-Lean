import Directional.ActualRatioLpExtension
namespace Directional
open MeasureTheory Set Filter R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ} {p:ℝ} [Fact (1≤ENNReal.ofReal p)]
abbrev RatioLpInput (n:ℕ)(p:ℝ):=Lp ℂ (ENNReal.ofReal p) (volume:Measure (DSpace n))

def actualRatioVectorOp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p):
    RatioLpInput n p →L[ℂ] Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)):=
  Classical.choose (actual_ratio_square_Lp Γ J hp)
lemma actualRatioVectorOp_schwartz (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p)
    (f:SchwartzMap (DSpace n) ℂ):
    actualRatioVectorOp Γ J hp (f.toLp (ENNReal.ofReal p) volume)=
      (ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f):=
  (Classical.choose_spec (actual_ratio_square_Lp Γ J hp)).1 f
lemma actualRatioVectorOp_norm (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p)
    (f:RatioLpInput n p):‖actualRatioVectorOp Γ J hp f‖≤ratioVectorC Γ p*‖f‖:=
  (Classical.choose_spec (actual_ratio_square_Lp Γ J hp)).2 f

def actualRatioCoordinateOp (Γ:Finset (CoordinatePair (n+1)))(j:Γ→ℤ)(hp:1<p):
    RatioLpInput n p →L[ℂ] RatioLpInput n p :=
  (ContinuousLinearMap.compLpL (ENNReal.ofReal p) (volume:Measure (DSpace n))
    (EuclideanSpace.proj (𝕜:=ℂ) (⟨j,Finset.mem_singleton_self j⟩:({j}:Finset (Γ→ℤ))))).comp
      (actualRatioVectorOp Γ {j} hp)

lemma ratioVector_coordinate_on_schwartz (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (hp:1<p)(j:J)(f:SchwartzMap (DSpace n) ℂ):
    (EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume
      (actualRatioVectorOp Γ J hp (f.toLp (ENNReal.ofReal p) volume))
      =ᵐ[(volume:Measure (DSpace n))] ratioAct Γ j.val f:=by
  rw [actualRatioVectorOp_schwartz]
  filter_upwards [(EuclideanSpace.proj (𝕜:=ℂ) j).coeFn_compLpL
      ((ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)),
    (ratioVector_memLp Γ J f hp).coeFn_toLp] with x h1 h2
  rw [h1,h2]
  rfl

/-- The finite family really consists of the same scalar Fourier
multipliers for each enlarged or reduced index set: agreement follows
from their exact dense-domain values, and continuity of real Banach
space operators. -/
theorem actual_ratio_coordinate_compat (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (hp:1<p)(j:J)(f:RatioLpInput n p):
    (EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume
      (actualRatioVectorOp Γ J hp f)=actualRatioCoordinateOp Γ j.val hp f:=by
  let A:RatioLpInput n p→L[ℂ]RatioLpInput n p:=
    ((EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume).comp (actualRatioVectorOp Γ J hp)
  let B:=actualRatioCoordinateOp Γ j.val hp
  have hDense: DenseRange (fun g:SchwartzMap (DSpace n) ℂ=>g.toLp (ENNReal.ofReal p) volume):=
    actual_schwartz_dense_Lp (n+1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  change A f=B f
  refine hDense.induction_on (p:=fun u:RatioLpInput n p=>A u=B u) f
    (isClosed_eq A.continuous B.continuous) ?_
  intro g
  apply Lp.ext
  exact (ratioVector_coordinate_on_schwartz Γ J hp j g).trans
    (ratioVector_coordinate_on_schwartz Γ {j.val} hp ⟨j.val,Finset.mem_singleton_self _⟩ g).symm

lemma actual_ratio_square_norm_formula (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (hp:1<p)(f:RatioLpInput n p):
    ‖actualRatioVectorOp Γ J hp f‖=
      ((∫⁻ x,(∑j:J,‖actualRatioCoordinateOp Γ j.val hp f x‖ₑ^2)^(p/2))^(1/p)).toReal:=by
  have hp0:0<p:=by linarith
  let v:=actualRatioVectorOp Γ J hp f
  rw [Lp.norm_def,eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0)
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp0.le]
  congr 2
  apply lintegral_congr_ae
  have hAE:∀ᵐ x∂(volume:Measure (DSpace n)),∀j:J,(v x) j=actualRatioCoordinateOp Γ j.val hp f x:=by
    rw [ae_all_iff]
    intro j
    have H:=(EuclideanSpace.proj (𝕜:=ℂ) j).coeFn_compLpL v
    rw [show v=actualRatioVectorOp Γ J hp f from rfl,actual_ratio_coordinate_compat Γ J hp j f] at H
    exact H.symm
  filter_upwards [hAE] with x hx
  have H:‖v x‖ₑ^2=∑j:J,‖actualRatioCoordinateOp Γ j.val hp f x‖ₑ^2:=by
    simp_rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [PiLp.norm_sq_eq_of_L2,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro j hj;rw [hx j]
  change ‖v x‖ₑ^p=_
  rw [←H,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

/-- Literal finite-square inequality, with genuine scalar Lp Fourier
multipliers, their common index-independent definition, and a
dimension/exponent-only constant. -/
theorem actual_literal_ratio_square_allLp (n:ℕ){p:ℝ}(hp:1<p)
    [Fact (1≤ENNReal.ofReal p)]:
    ∃ C:ℝ,0<C ∧∀(Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(f:RatioLpInput n p),
      ((∫⁻ x,(∑j:J,‖actualRatioCoordinateOp Γ j.val hp f x‖ₑ^2)^(p/2))^(1/p)).toReal≤C*‖f‖:=by
  classical
  let C:ℝ:=1+∑ Γ:Finset (CoordinatePair (n+1)),ratioVectorC Γ p
  have hC:0<C:=by
    dsimp [C]
    have H:0≤∑ Γ:Finset (CoordinatePair (n+1)),ratioVectorC Γ p:=
      Finset.sum_nonneg fun _ _=>ratioVectorC_nonneg _ _
    linarith
  refine ⟨C,hC,?_⟩
  intro Γ J f
  rw [←actual_ratio_square_norm_formula Γ J hp f]
  apply (actualRatioVectorOp_norm Γ J hp f).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have H:ratioVectorC Γ p≤∑ Γ':Finset (CoordinatePair (n+1)),ratioVectorC Γ' p:=
    Finset.single_le_sum (f:=fun Γ':Finset (CoordinatePair (n+1))=>ratioVectorC Γ' p)
      (fun _ _=>ratioVectorC_nonneg _ _) (Finset.mem_univ Γ)
  dsimp [C];linarith
end
end Directional
