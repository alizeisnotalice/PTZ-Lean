import R493.SharpAnalytic
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

structure BoundedFunction (d : ℕ) where
  fn : DVec d→ℂ
  meas : Measurable fn
  C : ℝ
  bd : ∀ x,‖fn x‖ ≤ C

lemma boundedMul_memLp {d : ℕ} (g : BoundedFunction d) (f : ActualL2 d) :
    MemLp (fun x=>g.fn x*f x) 2 volume :=
  (Lp.memLp f).of_le_mul
    (g.meas.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (g.bd x) (norm_nonneg _))

def boundedMul {d : ℕ} (g : BoundedFunction d) (f : ActualL2 d) : ActualL2 d :=
  (boundedMul_memLp g f).toLp _

lemma boundedMul_ae {d : ℕ} (g : BoundedFunction d) (f : ActualL2 d) :
    (boundedMul g f : DVec d→ℂ)=ᵐ[volume] fun x=>g.fn x*f x := MemLp.coeFn_toLp _

def schwartzBounded {d : ℕ} (g : 𝓢(DVec d,ℂ)) : BoundedFunction d where
  fn := g
  meas := g.continuous.measurable
  C := SchwartzMap.seminorm ℝ 0 0 g
  bd x := by simpa using SchwartzMap.le_seminorm ℝ 0 0 g x

lemma schwartzConj_memLp {d : ℕ} (g : 𝓢(DVec d,ℂ)) :
    MemLp (fun x=>star (g x)) 2 volume :=
  (g.memLp (p:=2) (μ:=volume)).of_le_mul (c:=1)
    (g.continuous.star.measurable.aestronglyMeasurable) (Eventually.of_forall fun x=>by simp)

def schwartzConjL2 {d : ℕ} (g : 𝓢(DVec d,ℂ)) : ActualL2 d :=
  (schwartzConj_memLp g).toLp _

lemma schwartzConjL2_ae {d : ℕ} (g : 𝓢(DVec d,ℂ)) :
    (schwartzConjL2 g : DVec d→ℂ)=ᵐ[volume] fun x=>star (g x) := MemLp.coeFn_toLp _

lemma l2_bilinear_as_inner {d : ℕ} (f : ActualL2 d) (g : 𝓢(DVec d,ℂ)) :
    (∫ x,f x*g x)=inner ℂ (schwartzConjL2 g) f := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply]
  apply integral_congr_ae
  filter_upwards [schwartzConjL2_ae g] with x hx
  rw [hx]
  change f x*g x=f x*star (star (g x))
  rw [star_star]

/-- True mixed Fourier bilinear identity, all L² and any Schwartz test. -/
theorem actualFourierL2_bilinear {d : ℕ} (f : ActualL2 d) (g : 𝓢(DVec d,ℂ)) :
    (∫ ξ,actualFourierL2 d f ξ*g ξ)=∫ x,f x*𝓕 (⇑g) x := by
  let G := SchwartzMap.fourierTransformCLM ℂ g
  have heq : (∫ x,f x*𝓕 (⇑g) x)=∫ x,f x*G x := rfl
  rw [heq,l2_bilinear_as_inner,l2_bilinear_as_inner]
  refine (actualSchwartz_dense (n:=d)).induction_on
    (p:=fun f=>inner ℂ (schwartzConjL2 g) (actualFourierL2 d f)=inner ℂ (schwartzConjL2 G) f) f ?_ ?_
  · exact isClosed_eq (continuous_const.inner ((actualFourierL2 d).continuous)) (continuous_const.inner continuous_id)
  · intro F
    rw [←l2_bilinear_as_inner,←l2_bilinear_as_inner]
    change (∫ x,actualFourierL2 d (schwartzEmbed d F) x*g x)=∫ x,schwartzEmbed d F x*G x
    rw [actualFourierL2_on_schwartz]
    let HF := SchwartzMap.fourierTransformCLM ℂ F
    have hleft : (∫ x,schwartzEmbed d HF x*g x)=∫ x,𝓕 (⇑F) x*g x := by
      apply integral_congr_ae
      filter_upwards [HF.coeFn_toLp 2 volume] with x hx
      change schwartzEmbed d HF x=HF x at hx
      rw [hx]
      rfl
    have hright : (∫ x,schwartzEmbed d F x*G x)=∫ x,F x*𝓕 (⇑g) x := by
      apply integral_congr_ae
      filter_upwards [F.coeFn_toLp 2 volume] with x hx
      change schwartzEmbed d F x=F x at hx
      rw [hx]
      rfl
    rw [hleft,hright]
    exact actual_fourier_bilinear F.integrable g.integrable

lemma schwartz_temperate {d : ℕ} (g : 𝓢(DVec d,ℂ)) : (g:DVec d→ℂ).HasTemperateGrowth := by
  refine ⟨g.smooth',fun n=>⟨0,SchwartzMap.seminorm ℝ 0 n g,fun x=>?_⟩⟩
  simpa using SchwartzMap.le_seminorm ℝ 0 n g x

def schwartzMul {d : ℕ} (f g : 𝓢(DVec d,ℂ)) : 𝓢(DVec d,ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (schwartz_temperate g) f

lemma schwartzMul_apply {d : ℕ} (f g : 𝓢(DVec d,ℂ)) (x : DVec d) :
    schwartzMul f g x=f x*g x := rfl

lemma expPhase_norm {d : ℕ} (x ξ : DVec d) :
    ‖Complex.exp ((2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)‖=1 := by
  rw [Complex.norm_exp]
  simp

lemma fourier_modulate {d : ℕ} (g : 𝓢(DVec d,ℂ)) (ξ ζ : DVec d) :
    𝓕 (fun x=>Complex.exp ((2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)*g x) ζ=
      𝓕 (⇑g) (ζ-ξ) := by
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  congr 1
  funext x
  simp only [smul_eq_mul,←mul_assoc,←Complex.exp_add,inner_sub_right]
  congr 2
  push_cast
  ring

/-- Ordinary inverse of the actual Schwartz product, by true Fourier Fubini. -/
lemma inverse_product_fourier {d : ℕ} (φ G : 𝓢(DVec d,ℂ)) (ξ : DVec d) :
    𝓕⁻ (fun x=>φ x*𝓕 (⇑G) x) ξ=
      ∫ ζ,G ζ*𝓕 (⇑φ) (ζ-ξ) := by
  let h (x : DVec d) := Complex.exp ((2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)*φ x
  have hI : Integrable h := by
    apply φ.integrable.norm.mono' (by unfold h; fun_prop)
    filter_upwards with x
    change ‖Complex.exp ((2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)*φ x‖ ≤ ‖φ x‖
    rw [norm_mul,expPhase_norm,one_mul]
  have H := actual_fourier_bilinear G.integrable hI
  rw [Real.fourierIntegralInv_eq']
  have hleft : (fun x : DVec d=>Complex.exp ((2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I) •
        (φ x*𝓕 (⇑G) x))=(fun x=>𝓕 (⇑G) x*h x) := by
    funext x
    simp only [h,smul_eq_mul]
    ring
  -- Fourier inverse uses the same positive exponential.
  rw [hleft,H]
  congr 1
  funext ζ
  rw [fourier_modulate φ ξ ζ]

def thickSupport {d : ℕ} (S : Set (DVec d)) (r : ℝ) : Set (DVec d) :=
  {ξ|S.Nonempty ∧ Metric.infDist ξ S≤r}

/-- True multiplication in physical space broadens an arbitrary a.e.
frequency support by only the Schwartz kernel's bandlimit. -/
theorem frequencyLocalization {d : ℕ} {S : Set (DVec d)} (r : ℝ)
    (φ : 𝓢(DVec d,ℂ)) (hφ : ∀ ξ, r < ‖ξ‖→𝓕 (⇑φ) ξ=0)
    (f : ActualL2 d) (hf : FreqSupport f S) :
    FreqSupport (boundedMul (schwartzBounded φ) f) (thickSupport S r) := by
  let V := (thickSupport S r)ᶜ
  have hV : IsOpen V := by
    by_cases hn : S.Nonempty
    · have hEq : V={x|r < Metric.infDist x S} := by ext x; simp [V,thickSupport,hn]
      rw [hEq]
      exact isOpen_lt continuous_const (Metric.continuous_infDist_pt S)
    · have heq : V=Set.univ := by ext x; simp [V,thickSupport,hn]
      rw [heq]
      exact isOpen_univ
  apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp (actualFourierL2 d (boundedMul (schwartzBounded φ) f))).locallyIntegrable (by norm_num)).locallyIntegrableOn V)
  intro g hD hC hS
  let G := fupCompactSchwartz (fun x=>(g x:ℂ)) (Complex.ofRealCLM.contDiff.comp hD)
    (HasCompactSupport.of_support_subset_isCompact hC.isCompact (by
      intro x hx
      apply subset_closure
      intro hh
      exact hx (by simp [hh])))
  let HG := schwartzMul φ (SchwartzMap.fourierTransformCLM ℂ G)
  let H := (SchwartzMap.fourierTransformCLE ℂ).symm HG
  have hG : ∀ x, G x=(g x:ℂ) := fun _=>rfl
  have hF : SchwartzMap.fourierTransformCLE ℂ H=HG :=
    (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply HG
  have hHG : ∀ x,𝓕 (⇑H) x=φ x*𝓕 (⇑G) x := by
    intro x
    change (SchwartzMap.fourierTransformCLE ℂ H) x=_
    rw [hF]
    rfl
  have hLeft : (∫ x,g x • actualFourierL2 d (boundedMul (schwartzBounded φ) f) x)=
      ∫ x,actualFourierL2 d (boundedMul (schwartzBounded φ) f) x*G x := by
    congr 1
    funext x
    rw [Complex.real_smul,hG,mul_comm]
  rw [hLeft,actualFourierL2_bilinear]
  have hRight : (∫ x,boundedMul (schwartzBounded φ) f x*𝓕 (⇑G) x)=
      ∫ x,f x*𝓕 (⇑H) x := by
    apply integral_congr_ae
    filter_upwards [boundedMul_ae (schwartzBounded φ) f] with x hx
    rw [hx,hHG]
    change φ x*f x*𝓕 (⇑G) x=f x*(φ x*𝓕 (⇑G) x)
    ring
  rw [hRight,←actualFourierL2_bilinear]
  apply integral_eq_zero_of_ae
  filter_upwards [hf] with ξ hξ
  by_cases hSξ : ξ ∈ S
  · have hHzero : H ξ=0 := by
      change ((SchwartzMap.fourierTransformCLE ℂ).symm HG:DVec d→ℂ) ξ=0
      rw [SchwartzMap.fourierTransformCLE_symm_apply]
      change 𝓕⁻ (fun x=>φ x*𝓕 (⇑G) x) ξ=0
      rw [inverse_product_fourier]
      apply integral_eq_zero_of_ae
      filter_upwards with ζ
      by_cases hg0 : g ζ=0
      · simp [hG,hg0]
      · have hζ : ζ ∈ V := hS (subset_closure (show ζ ∈ Function.support g from hg0))
        have hfar : r < Metric.infDist ζ S := by
          apply lt_of_not_ge
          intro hh
          exact hζ ⟨⟨ξ,hSξ⟩,hh⟩
        have hb : r < ‖ζ-ξ‖ := hfar.trans_le (by
          simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hSξ)
        rw [hφ _ hb,mul_zero]
        rfl
    rw [hHzero,mul_zero]
    rfl
  · rw [hξ hSξ,zero_mul]
    rfl

end
end R493
