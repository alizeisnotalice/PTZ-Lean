import R144.ActualEmbedding
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! Existence of a probability measure attaining the compact kernel energy
minimum: construct a bounded positive linear functional from an arbitrary
closed-hull vector via Hahn--Banach, then use actual Riesz--Markov--Kakutani.
This avoids any unproved weak-compactness premise. -/
namespace R144.Actual
open MeasureTheory Set Complex Filter
open scoped BigOperators InnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
local instance druryRealAttain : InnerProductSpace ℝ (DruryHilbert H) :=
  InnerProductSpace.rclikeToReal ℂ _

/-- Constant plus a genuine continuous real kernel scalar evaluation. -/
def affineKernelMap (E : Set (Ball H)) : (ℝ × DruryHilbert H) →ₗ[ℝ] C(E,ℝ) where
  toFun z := ⟨fun x=>z.1+⟪z.2,kernelVector x.val⟫_ℝ,
    continuous_const.add (continuous_const.inner (kernelVector_continuous.comp continuous_subtype_val))⟩
  map_add' x y := by
    ext a
    change x.1+y.1+⟪x.2+y.2,kernelVector a.val⟫_ℝ =
      x.1+⟪x.2,kernelVector a.val⟫_ℝ+(y.1+⟪y.2,kernelVector a.val⟫_ℝ)
    rw [inner_add_left]
    ring
  map_smul' r z := by
    ext a
    change r*z.1+⟪r • z.2,kernelVector a.val⟫_ℝ=r*(z.1+⟪z.2,kernelVector a.val⟫_ℝ)
    rw [real_inner_smul_left]
    ring

def affineKernelEval (p : DruryHilbert H) : (ℝ × DruryHilbert H) →ₗ[ℝ] ℝ where
  toFun z := z.1+⟪z.2,p⟫_ℝ
  map_add' x y := by
    change x.1+y.1+⟪x.2+y.2,p⟫_ℝ=x.1+⟪x.2,p⟫_ℝ+(y.1+⟪y.2,p⟫_ℝ)
    rw [inner_add_left]; ring
  map_smul' r z := by
    change r*z.1+⟪r • z.2,p⟫_ℝ=r*(z.1+⟪z.2,p⟫_ℝ)
    rw [real_inner_smul_left]; ring

/-- The functional prescribed by p in the closed convex hull is bounded
by the true uniform norm on the continuous scalar evaluation functions. -/
lemma affineKernelEval_bound {E : Set (Ball H)} [CompactSpace E]
    {p : DruryHilbert H} (hp : p∈closedKernelHull E) (z : ℝ × DruryHilbert H) :
    ‖affineKernelEval p z‖≤‖affineKernelMap E z‖ := by
  let M := ‖affineKernelMap E z‖
  let S : Set (DruryHilbert H) := {q | |z.1+⟪z.2,q⟫_ℝ|≤M}
  have hSclosed : IsClosed S := isClosed_le (continuous_const.add (continuous_const.inner continuous_id)).abs continuous_const
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change |z.1+⟪z.2,x⟫_ℝ|≤M at hx
    change |z.1+⟪z.2,y⟫_ℝ|≤M at hy
    change |z.1+⟪z.2,a • x+b • y⟫_ℝ|≤M
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have hh : z.1+(a*⟪z.2,x⟫_ℝ+b*⟪z.2,y⟫_ℝ) =
      a*(z.1+⟪z.2,x⟫_ℝ)+b*(z.1+⟪z.2,y⟫_ℝ) := by
      have h1 : (a+b)*z.1=z.1 := by rw [hab,one_mul]
      nlinarith
    rw [hh]
    apply abs_le.mpr
    have hM : (a+b)*M=M := by rw [hab,one_mul]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx'.1 ha,mul_le_mul_of_nonneg_left hy'.1 hb,
      mul_le_mul_of_nonneg_left hx'.2 ha,mul_le_mul_of_nonneg_left hy'.2 hb]
  have hbase : kernelVector '' E⊆S := by
    rintro q ⟨x,hx,rfl⟩
    exact (affineKernelMap E z).norm_coe_le_norm ⟨x,hx⟩
  exact closure_minimal (convexHull_min hbase hSconv) hSclosed hp

/-- Hahn--Banach produces a positive functional on actual continuous
functions on the compact subspace, with the prescribed scalar evaluations
and total mass one. -/
theorem exists_kernel_positive_functional {E : Set (Ball H)} [CompactSpace E]
    {p : DruryHilbert H} (hp : p∈closedKernelHull E) :
    ∃ Λ : C(E,ℝ) →L[ℝ] ℝ, (∀ z,Λ (affineKernelMap E z)=affineKernelEval p z) ∧
      (∀ f : C(E,ℝ),(∀ x,0≤f x) → 0≤Λ f) ∧ ‖Λ‖≤1 := by
  classical
  let T := affineKernelMap E
  let L := affineKernelEval p
  let g : ↥(LinearMap.range T) → ℝ × DruryHilbert H := fun q=>Classical.choose q.prop
  have hright : ∀ q : ↥(LinearMap.range T),T (g q)=q.val := fun q=>Classical.choose_spec q.prop
  have hker : ∀ z, T z=0 → L z=0 := by
    intro z hz
    have hb := affineKernelEval_bound hp z
    change ‖L z‖≤‖T z‖ at hb
    rw [hz,norm_zero] at hb
    exact norm_le_zero_iff.mp hb
  have hcompat : ∀ x y,T x=T y → L x=L y := by
    intro x y hxy
    have h := hker (x-y) (by rw [map_sub,hxy,sub_self])
    exact sub_eq_zero.mp (by rwa [map_sub] at h)
  let Lr : ↥(LinearMap.range T) →ₗ[ℝ] ℝ :=
    { toFun := fun x=>L (g x)
      map_add' := fun x y=>by
        rw [←map_add]
        exact hcompat _ _ (by rw [hright,map_add,hright,hright]; rfl)
      map_smul' := fun r x=>by
        rw [←map_smul]
        exact hcompat _ _ (by rw [hright,map_smul,hright]; rfl) }
  have hbound : ∀ q : ↥(LinearMap.range T), ‖Lr q‖≤1*‖q‖ := by
    intro q
    have hh := affineKernelEval_bound hp (g q)
    change ‖Lr q‖≤‖T (g q)‖ at hh
    rw [hright] at hh
    simpa using hh
  let Lc : ↥(LinearMap.range T) →L[ℝ]ℝ := Lr.mkContinuous 1 hbound
  obtain ⟨Λ,hΛ,hnorm⟩ := Real.exists_extension_norm_eq (LinearMap.range T) Lc
  have hnorm1 : ‖Λ‖≤1 := hnorm ▸ LinearMap.mkContinuous_norm_le Lr zero_le_one hbound
  have hmatch : ∀ z, Λ (T z)=L z := by
    intro z
    have hx : T (g (T.rangeRestrict z))=T z := hright _
    have hzero : L (g (T.rangeRestrict z))=L z := hcompat _ _ hx
    exact (hΛ (T.rangeRestrict z)).trans hzero
  have hconst : ∀ a : ℝ,Λ (ContinuousMap.const E a)=a := by
    intro a
    have hh := hmatch (a,0)
    convert hh using 1
    · congr 1
      ext x
      simp [T,affineKernelMap]
    · simp [L,affineKernelEval]
  refine ⟨Λ,hmatch,?_,hnorm1⟩
  intro f hf
  let k := ContinuousMap.const E ‖f‖-f
  have hk : ‖k‖≤‖f‖ := by
    apply (ContinuousMap.norm_le k (norm_nonneg f)).mpr
    intro x
    change ‖‖f‖-f x‖≤‖f‖
    have hx : f x≤‖f‖ := (le_abs_self _).trans (f.norm_coe_le_norm x)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith [hf x]
  have hL := (le_abs_self (Λ k)).trans ((Λ.le_opNorm k).trans
    (mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)))
  rw [one_mul] at hL
  dsimp only [k] at hL
  rw [map_sub,hconst] at hL
  linarith

/-- Actual barycenter representation of every vector in the closed convex
hull of a compact kernel image, by Hahn--Banach and Riesz--Markov. -/
theorem exists_probability_barycenter {E : Set (Ball H)} (hE : IsCompact E)
    {p : DruryHilbert H} (hp : p∈closedKernelHull E) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ barycenter E ν=p := by
  classical
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  obtain ⟨Λ,hmatch,hpos,hnorm⟩ := exists_kernel_positive_functional hp
  let Φ : CompactlySupportedContinuousMap E ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun u => Λ u.toContinuousMap
      map_add' := fun u v=>Λ.map_add _ _
      map_smul' := fun r u=>Λ.map_smul _ _ }
  have hΦ : ∀ u,0≤u → 0≤Φ u := fun u hu=>hpos u.toContinuousMap (fun x=>hu x)
  let ν : Measure E := RealRMK.rieszMeasure hΦ
  have hconst : Λ (ContinuousMap.const E (1:ℝ))=1 := by
    have hh := hmatch (1,0)
    convert hh using 1
    · congr 1
      ext x
      simp [affineKernelMap]
    · simp [affineKernelEval]
  let u1 : CompactlySupportedContinuousMap E ℝ :=
    ⟨ContinuousMap.const E 1,HasCompactSupport.of_compactSpace _⟩
  have hu1 : Φ u1=1 := hconst
  have hν1 : ν univ≤1 := by
    have hh := RealRMK.rieszMeasure_le_of_eq_one hΦ (f:=u1) (fun _=>zero_le_one)
      (K:=univ) isCompact_univ (fun _ _=>rfl)
    rw [hu1,ENNReal.ofReal_one] at hh
    exact hh
  haveI : IsFiniteMeasure ν := ⟨hν1.trans_lt ENNReal.one_lt_top⟩
  have hνreal : ν.real univ=1 := by
    have hh := RealRMK.integral_rieszMeasure hΦ u1
    change (∫ x : E,(1:ℝ) ∂ν)=Φ u1 at hh
    rwa [integral_const,hu1,smul_eq_mul,mul_one] at hh
  haveI : IsProbabilityMeasure ν := ⟨by
    have hh := congrArg ENNReal.ofReal hνreal
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top ν _),ENNReal.ofReal_one] at hh⟩
  have hinner : ∀ v : DruryHilbert H,⟪v,barycenter E ν⟫_ℝ=⟪v,p⟫_ℝ := by
    intro v
    let u : CompactlySupportedContinuousMap E ℝ :=
      ⟨affineKernelMap E (0,v),HasCompactSupport.of_compactSpace _⟩
    have hu := RealRMK.integral_rieszMeasure hΦ u
    have hh := hmatch (0,v)
    change (∫ x : E,0+⟪v,kernelVector x.val⟫_ℝ ∂ν)=Λ (affineKernelMap E (0,v)) at hu
    rw [hh] at hu
    change (∫ x : E,0+⟪v,kernelVector x.val⟫_ℝ ∂ν)=0+⟪v,p⟫_ℝ at hu
    simpa only [zero_add,integral_inner (𝕜:=ℝ) (kernel_integrable_compact hE ν),barycenter] using hu
  refine ⟨ν,inferInstance,?_⟩
  have heq : ⟪barycenter E ν-p,barycenter E ν-p⟫_ℝ=0 := by
    rw [inner_sub_right,hinner,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp heq)

/-- The true compact probability energy minimum exists, so the capacity
defined through a minimum in R144 is literally the infimum capacity
used in the actual main theorem, with no remaining weak-compactness
hypothesis. -/
theorem actual_probability_minimum {E : Set (Ball H)} (hE : IsCompact E) (hne : E.Nonempty) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      IsLeast (energySet E) (probEnergy E ν) ∧
      probabilityCapacity E=(probEnergy E ν)⁻¹ := by
  obtain ⟨p,hp,hmin,hpU,he,hcap⟩ := exists_hull_projection hne
  obtain ⟨ν,hν,hbar⟩ := exists_probability_barycenter hE hp
  letI := hν
  have henergy : probEnergy E ν=‖p‖^2 := by
    rw [actual_probability_energy hE ν,hbar]
  refine ⟨ν,hν,⟨⟨ν,hν,rfl⟩,?_⟩,?_⟩
  · rintro b ⟨τ,hτ,rfl⟩
    letI := hτ
    rw [henergy,actual_probability_energy hE τ]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ (barycenter_mem_closedHull hE τ)) _
  · rw [actual_capacity_eq_hull hE,hcap,henergy]

end
end R144.Actual
