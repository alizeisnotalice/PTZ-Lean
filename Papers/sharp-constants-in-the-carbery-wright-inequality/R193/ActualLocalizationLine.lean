import R193.ActualLocalizationPerturb

/-! A genuine localization maximizer is supported on one affine line
(or one point). No dimension assumption on the original compact convex body. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 2000000

namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

theorem stateMean_integral (Λ : State K) (i : Fin n) :
    ∫ x : K, x.val i ∂law Λ=stateMean Λ i :=
  law_integral Λ (coordinateMap i)

def affineProbe (a m : RealCoords n) (x : RealCoords n) : ℝ :=
  ∑ i : Fin n, a i*(x i-m i)

theorem affineProbe_continuous (a m : RealCoords n) : Continuous (affineProbe a m) := by
  unfold affineProbe
  apply continuous_finset_sum
  intro i hi
  exact continuous_const.mul ((continuous_apply i).sub continuous_const)

theorem affineProbe_affine (a m : RealCoords n) : IsActualAffine (affineProbe a m) := by
  intro x y s
  unfold affineProbe
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change a i*((1-s)*x i+s*y i-m i)=(1-s)*(a i*(x i-m i))+s*(a i*(y i-m i))
  ring

def receiverCovector (Λ : State K) (E : Set (RealCoords n)) : RealCoords n :=
  fun i=>(∫ x in (Subtype.val ⁻¹' E), (x:K).val i ∂law Λ) -
      (ambientLaw Λ).real E * stateMean Λ i

theorem affineProbe_integral (Λ : State K) (a : RealCoords n) :
    ∫ x : K, affineProbe a (stateMean Λ) x.val ∂law Λ=0 := by
  unfold affineProbe
  rw [integral_finset_sum Finset.univ]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [integral_const_mul,integral_sub (continuous_subtype_integrable Λ (continuous_apply i))
      (integrable_const _),stateMean_integral,integral_const,measureReal_univ_eq_one,smul_eq_mul]
    ring
  · intro i hi
    exact continuous_subtype_integrable Λ
      (continuous_const.mul ((continuous_apply i).sub continuous_const))

theorem affineProbe_receiver_integral (Λ : State K) (a : RealCoords n)
    {E : Set (RealCoords n)} (hE : MeasurableSet E) :
    ∫ x in (Subtype.val ⁻¹' E), affineProbe a (stateMean Λ) (x:K).val ∂law Λ
      = ∑ i : Fin n, a i*receiverCovector Λ E i := by
  unfold affineProbe receiverCovector
  rw [integral_finset_sum Finset.univ]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul,integral_sub
      (continuous_subtype_integrable Λ (continuous_apply i)).integrableOn
      (integrable_const _),integral_const,smul_eq_mul,measureReal_restrict_apply_univ,
      ambientLaw_real Λ hE]
  · intro i hi
    exact (continuous_subtype_integrable Λ
      (continuous_const.mul ((continuous_apply i).sub continuous_const))).integrableOn

set_option maxHeartbeats 3000000 in
theorem extremizer_probe_zero (Λ : State K) (hΛ : LogConcaveMeasure (ambientLaw Λ))
    (hK : IsCompact K) (hKc : Convex ℝ K)
    {F E : Set (RealCoords n)} (hF : MeasurableSet F) (hE : MeasurableSet E)
    {q : ℝ} (hq : q≤(ambientLaw Λ).real E)
    (hMax : ∀ Λ' : State K, LogConcaveMeasure (ambientLaw Λ') → q≤(ambientLaw Λ').real E →
        (ambientLaw Λ').real F≤(ambientLaw Λ).real F)
    (hMaxEnergy : ∀ Λ' : State K, LogConcaveMeasure (ambientLaw Λ') → q≤(ambientLaw Λ').real E →
        (ambientLaw Λ').real F=(ambientLaw Λ).real F → meanEnergy Λ'≤meanEnergy Λ)
    (a : RealCoords n) (ha : ∑ i : Fin n, a i*receiverCovector Λ E i=0) :
    ∀ᵐ x : K ∂law Λ, affineProbe a (stateMean Λ) x.val=0 := by
  let g := affineProbe a (stateMean Λ)
  have hg : Continuous g := affineProbe_continuous _ _
  have hAff : IsActualAffine g := affineProbe_affine _ _
  have hm : ∫ x : K, g x.val ∂law Λ=0 := affineProbe_integral Λ a
  have hEmean : ∫ x in (Subtype.val ⁻¹' E), g (x:K).val ∂law Λ=0 :=
    (affineProbe_receiver_integral Λ a hE).trans ha
  let G : C(K,ℝ) := ⟨fun x=>g x.val,hg.comp continuous_subtype_val⟩
  let t : ℝ := (1+‖G‖)⁻¹
  have ht : 0<t := inv_pos.mpr (by positivity)
  let h : RealCoords n→ℝ := fun x=>t*g x
  have hh : Continuous h := continuous_const.mul hg
  have hAffh : IsActualAffine h := by
    intro x y s
    unfold h
    rw [hAff x y s]
    ring
  have hbound : ∀ x∈K, |h x|≤1 := by
    intro x hx
    have hc := G.norm_coe_le_norm ⟨x,hx⟩
    change |g x|≤‖G‖ at hc
    rw [show h x=t*g x from rfl,abs_mul,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_left hc ht.le).trans
    unfold t
    rw [inv_mul_le_iff₀ (by positivity : 0<1+‖G‖)]
    linarith
  have hhmean : ∫ x : K, h x.val ∂law Λ=0 := by
    change ∫ x : K, t*g x.val ∂law Λ=0
    rw [integral_const_mul,hm,mul_zero]
  have hhEmean : ∫ x in (Subtype.val ⁻¹' E), h (x:K).val ∂law Λ=0 := by
    change ∫ x in (Subtype.val ⁻¹' E), t*g (x:K).val ∂law Λ=0
    rw [integral_const_mul,hEmean,mul_zero]
  have hcov := extremizer_no_affine_covariance Λ hΛ hK hKc hF hE hq hMax hMaxEnergy
    hh hAffh hbound hhmean hhEmean
  have hcovg : ∀ i : Fin n, ∫ x : K, g x.val*x.val i ∂law Λ=0 := by
    intro i
    have H := hcov i
    change ∫ x : K, (t*g x.val)*x.val i ∂law Λ=0 at H
    simp_rw [mul_assoc] at H
    rw [integral_const_mul] at H
    exact (mul_eq_zero.mp H).resolve_left ht.ne'
  have hsquare : ∫ x : K, (g x.val)^2 ∂law Λ=0 := by
    have he : (fun x : K=>(g x.val)^2)=
        (fun x : K=>∑ i : Fin n, a i*(g x.val*x.val i-stateMean Λ i*g x.val)) := by
      funext x
      calc
        (g x.val)^2 = g x.val * (∑ i : Fin n, a i*(x.val i-stateMean Λ i)) := by
          change (g x.val)^2=g x.val*g x.val
          ring
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    rw [he,integral_finset_sum Finset.univ]
    · apply Finset.sum_eq_zero
      intro i hi
      rw [integral_const_mul,integral_sub
        (continuous_subtype_integrable Λ (hg.mul (continuous_apply i)))
        (continuous_subtype_integrable Λ (continuous_const.mul hg)),
        hcovg,integral_const_mul,hm]
      ring
    · intro i hi
      exact continuous_subtype_integrable Λ
        (continuous_const.mul ((hg.mul (continuous_apply i)).sub (continuous_const.mul hg)))
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x : K=>sq_nonneg (g x.val))
    (continuous_subtype_integrable Λ (hg.pow 2))).mp hsquare
  filter_upwards [h0] with x hx
  change (g x.val)^2=0 at hx
  change g x.val=0
  nlinarith

set_option maxHeartbeats 4000000 in
/-- The true two-objective extremizer is a.e. contained in the affine span
of its mean and source/receiver covariance. The span may be zero-dimensional. -/
theorem extremizer_supported_line (Λ : State K) (hΛ : LogConcaveMeasure (ambientLaw Λ))
    (hK : IsCompact K) (hKc : Convex ℝ K)
    {F E : Set (RealCoords n)} (hF : MeasurableSet F) (hE : MeasurableSet E)
    {q : ℝ} (hq : q≤(ambientLaw Λ).real E)
    (hMax : ∀ Λ' : State K, LogConcaveMeasure (ambientLaw Λ') → q≤(ambientLaw Λ').real E →
        (ambientLaw Λ').real F≤(ambientLaw Λ).real F)
    (hMaxEnergy : ∀ Λ' : State K, LogConcaveMeasure (ambientLaw Λ') → q≤(ambientLaw Λ').real E →
        (ambientLaw Λ').real F=(ambientLaw Λ).real F → meanEnergy Λ'≤meanEnergy Λ) :
    ∀ᵐ x : K ∂law Λ, ∃ t : ℝ, x.val=stateMean Λ+t•receiverCovector Λ E := by
  let v := receiverCovector Λ E
  let m := stateMean Λ
  have H := extremizer_probe_zero Λ hΛ hK hKc hF hE hq hMax hMaxEnergy
  classical
  by_cases hv : v=0
  · have Hcoord : ∀ j : Fin n, ∀ᵐ x : K ∂law Λ, x.val j=m j := by
      intro j
      let a : RealCoords n := fun i=>if i=j then 1 else 0
      have ha : ∑ i : Fin n, a i*v i=0 := by simp [hv]
      have h := H a ha
      filter_upwards [h] with x hx
      change affineProbe a m x.val=0 at hx
      unfold affineProbe a at hx
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hx
      linarith
    filter_upwards [ae_all_iff.mpr Hcoord] with x hx
    refine ⟨0,?_⟩
    funext i
    simpa only [zero_smul,add_zero] using hx i
  · obtain ⟨k,hk⟩ : ∃ k : Fin n, v k≠0 := by
      by_contra! h
      exact hv (funext h)
    have Hcoord : ∀ j : Fin n, ∀ᵐ x : K ∂law Λ,
        v k*(x.val j-m j)=v j*(x.val k-m k) := by
      intro j
      let a : RealCoords n := fun i=>(if i=j then v k else 0)-(if i=k then v j else 0)
      have ha : ∑ i : Fin n, a i*v i=0 := by
        unfold a
        simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        ring
      have h := H a ha
      filter_upwards [h] with x hx
      change affineProbe a m x.val=0 at hx
      unfold affineProbe a at hx
      simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hx
      linarith
    filter_upwards [ae_all_iff.mpr Hcoord] with x hx
    refine ⟨(x.val k-m k)/v k,?_⟩
    funext j
    change x.val j=m j+(x.val k-m k)/v k*v j
    field_simp
    linarith [hx j]

set_option maxHeartbeats 2000000 in
/-- Genuine compact log-concave localization to a line or point, preserving
both closed-set mass lower bounds. This does not assert log-affine density of
the resulting law, nor the positive-concavity needle theorem for volume. -/
theorem actual_compact_logConcave_line_localization (hK : IsCompact K) (hKc : Convex ℝ K)
    {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E)
    (Λ0 : State K) (hΛ0 : LogConcaveMeasure (ambientLaw Λ0)) :
    ∃ (Λ : State K) (m v : RealCoords n), LogConcaveMeasure (ambientLaw Λ) ∧
      (ambientLaw Λ0).real F≤(ambientLaw Λ).real F ∧
      (ambientLaw Λ0).real E≤(ambientLaw Λ).real E ∧
      (∀ᵐ x : K ∂law Λ, ∃ t : ℝ, x.val=m+t•v) := by
  obtain ⟨Λ,hΛ,hq,hMax,hMaxEnergy⟩ :=
    actual_localization_maximizer hF hE ((ambientLaw Λ0).real E) Λ0 hΛ0 le_rfl
  exact ⟨Λ,stateMean Λ,receiverCovector Λ E,hΛ,hMax Λ0 hΛ0 le_rfl,hq,
    extremizer_supported_line Λ hΛ hK hKc hF.measurableSet hE.measurableSet hq hMax hMaxEnergy⟩

end CompactProbability
end
end R193.Actual
