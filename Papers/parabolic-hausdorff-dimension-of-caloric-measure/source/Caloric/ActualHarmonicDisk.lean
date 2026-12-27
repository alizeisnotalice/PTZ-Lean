import Caloric.ActualHarmonicExit
import Caloric.ActualWienerOrthogonal
import Caloric.ActualUpperTheorem
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod

/-! The genuine unit disk exit law at the center is supported on the
unit circle and invariant under every rotation. An average over even
one nontrivial arc then shows that every set of dimension <1 has zero
measure: for each point on the circle its rotations into that set have
Lebesgue-null angle/arc-coordinate preimage. This proves equality in
dimension without presupposing the Poisson kernel or Haar uniqueness.
Source-only candidate until kernel replay. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory ProbabilityTheory Metric Filter Complex

def unitBallExit (n : ℕ) : Measure (Spatial n) :=
  harmonicMeasure (ball 0 1) 0

theorem harmonic_ball_exit_on_sphere {n : ℕ} {p : SpatialPath n}
    (hp : p 0=0) (hτ : harmonicExitTime (ball (0:Spatial n) 1) 0 p≠∞) :
    harmonicExitPoint (ball (0:Spatial n) 1) 0 p ∈ sphere 0 1 := by
  let Ω := harmonicCylinder (ball (0:Spatial n) 1)
  have hΩ : IsOpen Ω := harmonicCylinder_open isOpen_ball
  have hz : harmonicPole (0:Spatial n)∈Ω := by
    change (0:Spatial n)∈ball 0 1
    simp
  have hFr := exitPoint_mem_frontier (c:=.forward) hΩ hz hp hτ
  have hC : IsClosed (Prod.fst ⁻¹' closedBall (0:Spatial n) 1 : Set (SpaceTime n)) :=
    isClosed_closedBall.preimage continuous_fst
  have hsub : Ω ⊆ Prod.fst ⁻¹' closedBall (0:Spatial n) 1 := by
    intro z hz
    exact ball_subset_closedBall hz
  have hcl := closure_minimal hsub hC
  rw [frontier,hΩ.interior_eq] at hFr
  have hIn : harmonicExitPoint (ball (0:Spatial n) 1) 0 p∈closedBall 0 1 :=
    hcl hFr.1
  have hOut := harmonic_exit_outside (D:=ball (0:Spatial n) 1) isOpen_ball hτ
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hIn)
    (le_of_not_gt (fun h=>hOut (mem_ball.mpr h))))

theorem unitBallExit_full_sphere (n : ℕ) :
    unitBallExit n (sphere 0 1)ᶜ=0 := by
  rw [unitBallExit,harmonicMeasure_apply isOpen_ball _ isClosed_sphere.measurableSet.compl]
  apply measure_mono_null (t:={p : SpatialPath n | p 0≠0})
  · intro p hp
    by_contra! hp0
    have hp0' : p 0=0 := by simpa using hp0
    exact hp.1 (harmonic_ball_exit_on_sphere hp0' hp.2)
  · exact ae_iff.mp (wiener_zero_ae (wienerLaw_actual n))

theorem harmonic_ball_orthogonal_time {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (p : SpatialPath n) :
    harmonicExitTime (ball (0:Spatial n) 1) 0 (orthogonalPath U p)=
      harmonicExitTime (ball (0:Spatial n) 1) 0 p := by
  have he : hitTimes .forward (harmonicCylinder (ball (0:Spatial n) 1))
      (harmonicPole 0) (orthogonalPath U p)=
      hitTimes .forward (harmonicCylinder (ball (0:Spatial n) 1))
        (harmonicPole 0) p := by
    ext t
    change ((0:Spatial n)+√(2:ℝ) • U (p t)∉ball 0 1) ↔
      ((0:Spatial n)+√(2:ℝ) • p t∉ball 0 1)
    simp [mem_ball,dist_zero_right,norm_smul,U.norm_map]
  unfold harmonicExitTime exitTime
  rw [he]

theorem harmonic_ball_orthogonal_point {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (p : SpatialPath n) :
    harmonicExitPoint (ball (0:Spatial n) 1) 0 (orthogonalPath U p)=
      U (harmonicExitPoint (ball (0:Spatial n) 1) 0 p) := by
  rw [harmonicExitPoint_formula,harmonicExitPoint_formula,
    harmonic_ball_orthogonal_time,orthogonalPath_apply,zero_add,zero_add,map_smul]

/-- Actual stochastic exit law inherits the genuine path symmetry. -/
theorem unitBallExit_orthogonal {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n) :
    Measure.map U (unitBallExit n)=unitBallExit n := by
  ext E hE
  rw [Measure.map_apply U.continuous.measurable hE,unitBallExit,
    harmonicMeasure_apply isOpen_ball _ (hE.preimage U.continuous.measurable),
    harmonicMeasure_apply isOpen_ball _ hE]
  let F : Set (SpatialPath n) :=
    harmonicExitPoint (ball (0:Spatial n) 1) 0 ⁻¹' E ∩
      {p | harmonicExitTime (ball (0:Spatial n) 1) 0 p≠∞}
  have hF : MeasurableSet F := by
    refine (hE.preimage (harmonicExitPoint_measurable isOpen_ball _)).inter ?_
    exact (harmonicExitTime_measurable isOpen_ball _ (measurableSet_singleton ∞)).compl
  have he : harmonicExitPoint (ball (0:Spatial n) 1) 0 ⁻¹' (U ⁻¹' E) ∩
      {p | harmonicExitTime (ball (0:Spatial n) 1) 0 p≠∞}
      = orthogonalPath U ⁻¹' F := by
    ext p
    simp only [F,mem_inter_iff,mem_preimage,mem_setOf_eq,
      harmonic_ball_orthogonal_time,harmonic_ball_orthogonal_point]
  rw [he,←Measure.map_apply (orthogonalPath_measurable U) hF,wienerMeasure_orthogonal]

def diskCoordinate : Spatial 2≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

def diskExitComplex : Measure ℂ :=
  Measure.map diskCoordinate (unitBallExit 2)

instance : IsFiniteMeasure diskExitComplex := by
  unfold diskExitComplex unitBallExit harmonicMeasure
  infer_instance

theorem diskExitComplex_ne_zero : diskExitComplex≠0 := by
  intro hz
  have h := congrArg (fun μ : Measure ℂ=>Measure.map diskCoordinate.symm μ) hz
  simp only [diskExitComplex,Measure.map_zero,
    Measure.map_map diskCoordinate.symm.continuous.measurable diskCoordinate.continuous.measurable,
    Function.comp_def,LinearIsometryEquiv.symm_apply_apply,Measure.map_id] at h
  change Measure.map id (unitBallExit 2)=0 at h
  rw [Measure.map_id] at h
  exact harmonicMeasure_ball_nonzero (n:=2) (by norm_num) h

theorem diskExitComplex_full_sphere : diskExitComplex (sphere 0 1)ᶜ=0 := by
  rw [diskExitComplex,Measure.map_apply diskCoordinate.continuous.measurable
    isClosed_sphere.measurableSet.compl]
  have he : diskCoordinate ⁻¹' (sphere 0 1)ᶜ=(sphere 0 1)ᶜ := by
    ext x
    simp [mem_sphere,dist_zero_right,diskCoordinate.norm_map]
  rw [he,unitBallExit_full_sphere]

theorem diskExitComplex_rotation (a : Circle) :
    Measure.map (rotation a) diskExitComplex=diskExitComplex := by
  let U : Spatial 2≃ₗᵢ[ℝ] Spatial 2 :=
    (diskCoordinate.trans (rotation a)).trans diskCoordinate.symm
  change Measure.map (rotation a) (Measure.map diskCoordinate (unitBallExit 2))=
    Measure.map diskCoordinate (unitBallExit 2)
  calc
    _=Measure.map ((rotation a)∘diskCoordinate) (unitBallExit 2) :=
      Measure.map_map (rotation a).continuous.measurable diskCoordinate.continuous.measurable
    _=Measure.map (diskCoordinate∘U) (unitBallExit 2) := by
      congr 1
      funext x
      simp [U]
    _=Measure.map diskCoordinate (Measure.map U (unitBallExit 2)) :=
      (Measure.map_map diskCoordinate.continuous.measurable U.continuous.measurable).symm
    _=_ := by rw [unitBallExit_orthogonal U]

/-- A nontrivial upper arc parameterized by its actual real coordinate. -/
def diskShortArc (t : ℝ) : ℂ := (t:ℂ)+(√(1-t^2):ℂ)*Complex.I

theorem diskShortArc_continuous : Continuous diskShortArc := by
  unfold diskShortArc
  fun_prop

theorem diskShortArc_norm {t : ℝ} (ht : t∈Icc (-(1/2:ℝ)) (1/2)) :
    ‖diskShortArc t‖=1 := by
  have hprod : 0≤(t+1/2)*(1/2-t):=mul_nonneg
    (by linarith [ht.1]) (by linarith [ht.2])
  have hsq : 0≤1-t^2 := by nlinarith
  have he : ‖diskShortArc t‖^2=1 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [diskShortArc,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,zero_sub,sub_zero,zero_add,add_zero,mul_one]
    nlinarith [Real.sq_sqrt hsq]
  nlinarith [norm_nonneg (diskShortArc t)]

/-- For every nonzero point, the arc parameters whose rotations land
in a dimension-<1 set form a Lebesgue-null set. Use the differentiable
real-coordinate inverse on the arc (no differentiability of a branch
of argument is needed). -/
theorem diskShortArc_preimage_null {E : Set ℂ} (hDim : dimH E<1)
    {z : ℂ} (hz : z≠0) :
    (volume : Measure ℝ) {t | diskShortArc t*z∈E}=0 := by
  let g : ℂ→ℝ := fun w=>(z⁻¹*w).re
  have hg : Differentiable ℝ g := by
    unfold g
    fun_prop
  have hDim' : dimH (g '' E)<1 := (hg.differentiableOn.dimH_image_le).trans_lt hDim
  have hNull : (volume : Measure ℝ) (g '' E)=0 := by
    apply measure_zero_of_dimH_lt (d:=1) ?_ hDim'
    simpa only [NNReal.coe_one,MeasureTheory.hausdorffMeasure_real]
      using (Measure.AbsolutelyContinuous.rfl : (volume : Measure ℝ) ≪ volume)
  apply measure_mono_null _ hNull
  intro t ht
  refine ⟨diskShortArc t*z,ht,?_⟩
  unfold g
  have he : z⁻¹*(diskShortArc t*z)=diskShortArc t := by field_simp [hz] <;> ring
  rw [he]
  simp [diskShortArc]

theorem diskExitComplex_dim_lt_one_null {E : Set ℂ} (hE : MeasurableSet E)
    (hDim : dimH E<1) : diskExitComplex E=0 := by
  let A := Icc (-(1/2:ℝ)) (1/2)
  let L : Measure ℝ := (volume : Measure ℝ).restrict A
  have hA : MeasurableSet A := measurableSet_Icc
  have hL : L univ=1 := by
    rw [show L univ=(volume : Measure ℝ) A by simp [L],Real.volume_Icc]
    norm_num [A]
  let S : Set (ℝ × ℂ) := {w | diskShortArc w.1*w.2∈E}
  have hS : MeasurableSet S := hE.preimage
    ((diskShortArc_continuous.measurable.comp measurable_fst).mul measurable_snd)
  have hν : (L.prod diskExitComplex) S=diskExitComplex E := by
    rw [Measure.prod_apply hS]
    have hconst : (fun t=>diskExitComplex (Prod.mk t ⁻¹' S))=ᵐ[L] (fun _=>diskExitComplex E) := by
      filter_upwards [ae_restrict_mem hA] with t ht
      let a : Circle := ⟨diskShortArc t,mem_sphere_zero_iff_norm.2 (diskShortArc_norm ht)⟩
      change diskExitComplex ((rotation a) ⁻¹' E)=diskExitComplex E
      rw [←Measure.map_apply (rotation a).continuous.measurable hE,diskExitComplex_rotation]
    rw [lintegral_congr_ae hconst,lintegral_const,hL,mul_one]
  have hzero : (L.prod diskExitComplex) S=0 := by
    rw [Measure.prod_apply_symm hS]
    have hsphere : ∀ᵐ z ∂diskExitComplex,z∈sphere (0:ℂ) 1 :=
      ae_iff.mpr diskExitComplex_full_sphere
    have h0 : (fun z=>L ((fun t=> (t,z)) ⁻¹' S))=ᵐ[diskExitComplex] (fun _=>0) := by
      filter_upwards [hsphere] with z hz
      have hz' : z≠0 := by
        intro heq
        simp [heq] at hz
      apply le_antisymm ?_ zero_le
      exact (Measure.restrict_le_self (s:=A) (μ:=volume) _).trans
        (le_of_eq (diskShortArc_preimage_null hDim hz'))
    rw [lintegral_congr_ae h0,lintegral_zero]
  exact hν.symm.trans hzero

theorem diskExitComplex_upper_dim_le : upperMeasureDim diskExitComplex≤1 := by
  apply (upperMeasureDim_le_carrier _ isClosed_sphere.measurableSet
    diskExitComplex_full_sphere).trans
  let F (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)
  have hF : Differentiable ℝ F := by
    unfold F
    exact ((show Differentiable ℂ Complex.exp from Complex.differentiable_exp).restrictScalars ℝ).comp
      (Complex.differentiable_ofReal.mul_const Complex.I)
  have hsubset : sphere (0:ℂ) 1⊆range F := by
    intro z hz
    let a : Circle := ⟨z,hz⟩
    obtain ⟨t,ht⟩ := Circle.exp_surjective a
    exact ⟨t,congrArg (fun a : Circle=>(a:ℂ)) ht⟩
  apply (dimH_mono hsubset).trans
  simpa using hF.dimH_range_le

theorem diskExitComplex_dim_one : upperMeasureDim diskExitComplex=1 := by
  apply le_antisymm diskExitComplex_upper_dim_le
  apply (le_upperMeasureDim_iff _ _).mpr
  intro E hE hFull
  by_contra! hd
  have hNull := diskExitComplex_dim_lt_one_null hE hd
  have hU : diskExitComplex univ=0 := by
    rw [←union_compl_self E,measure_union disjoint_compl_right hE.compl,hNull,hFull,zero_add]
  exact diskExitComplex_ne_zero (Measure.measure_univ_eq_zero.mp hU)

theorem unitDisk_harmonic_upper_dim_one :
    upperMeasureDim (harmonicMeasure (ball (0:Spatial 2) 1) 0)=1 := by
  have h := diskExitComplex_dim_one
  change upperMeasureDim (Measure.map diskCoordinate.toHomeomorph
    (harmonicMeasure (ball (0:Spatial 2) 1) 0))=1 at h
  rw [upperMeasureDim_map_isometric_homeomorph diskCoordinate.toHomeomorph diskCoordinate.isometry] at h
  exact h

theorem harmonicDimension_two_ge_one : 1≤harmonicDimension 2 := by
  rw [←unitDisk_harmonic_upper_dim_one]
  apply le_sSup
  exact ⟨ball (0:Spatial 2) 1,0,by simp,isOpen_ball,
    harmonicMeasure_ball_nonzero (by norm_num),rfl⟩

#print axioms unitBallExit_orthogonal
#print axioms diskExitComplex_dim_lt_one_null
#print axioms unitDisk_harmonic_upper_dim_one
#print axioms harmonicDimension_two_ge_one

end Caloric.Actual
