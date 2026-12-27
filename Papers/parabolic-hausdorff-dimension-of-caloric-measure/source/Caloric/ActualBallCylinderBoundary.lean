import Caloric.ActualRegularBoundaryLimit
import Caloric.ActualEssentialBoundary
import Caloric.ActualSourceSpatialImmediate
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Actual open Euclidean spatial ball × open time interval.
Its genuine backward first-exit law is regular at the bottom and
the entire lateral wall, including both corners. The remaining top
interior is exactly singular in the BG classification; no normal
projection Gaussian law is assumed (Wiener sign symmetry suffices).
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1600000

def actualBallCylinder {n:ℕ}(x:Spatial n)(r a b:ℝ):Set (SpaceTime n):=
  paraMake '' (ball x r×ˢIoo a b)

def actualBallCylinderParabolicBoundary {n:ℕ}(x:Spatial n)(r a b:ℝ):Set (SpaceTime n):=
  paraMake '' ((closedBall x r×ˢ{a})∪(sphere x r×ˢIcc a b))

def actualBallCylinderTopInterior {n:ℕ}(x:Spatial n)(r b:ℝ):Set (SpaceTime n):=
  paraMake '' (ball x r×ˢ{b})

theorem actualBallCylinder_mem {n:ℕ}(x:Spatial n)(r a b:ℝ)(z:SpaceTime n):
    z∈actualBallCylinder x r a b↔z.1∈ball x r∧timeValue z.2∈Ioo a b:=by
  unfold actualBallCylinder
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  · intro hz
    exact ⟨paraValue z,hz,paraMake_value z⟩

theorem actualBallCylinder_open {n:ℕ}(x:Spatial n)(r a b:ℝ):
    IsOpen (actualBallCylinder x r a b):=
  (paraHomeomorph n).isOpenMap _ (isOpen_ball.prod isOpen_Ioo)

theorem actualBallCylinder_parabolic_mem {n:ℕ}(x:Spatial n)(r a b:ℝ)(z:SpaceTime n):
    z∈actualBallCylinderParabolicBoundary x r a b↔
      (z.1∈closedBall x r∧timeValue z.2=a)∨(z.1∈sphere x r∧timeValue z.2∈Icc a b):=by
  unfold actualBallCylinderParabolicBoundary
  constructor
  · rintro ⟨⟨w,t⟩,h,rfl⟩
    exact h
  · intro h
    exact ⟨paraValue z,h,paraMake_value z⟩

theorem actualBallCylinder_top_mem {n:ℕ}(x:Spatial n)(r b:ℝ)(z:SpaceTime n):
    z∈actualBallCylinderTopInterior x r b↔z.1∈ball x r∧timeValue z.2=b:=by
  unfold actualBallCylinderTopInterior
  constructor
  · rintro ⟨w,hw,rfl⟩;exact hw
  · intro h;exact ⟨paraValue z,h,paraMake_value z⟩

theorem actualBallCylinder_closure {n:ℕ}(x:Spatial n){r a b:ℝ}(hr:0<r)(hab:a<b):
    closure (actualBallCylinder x r a b)=paraMake '' (closedBall x r×ˢIcc a b):=by
  change closure ((paraHomeomorph n) '' (ball x r×ˢIoo a b))=(paraHomeomorph n) '' (closedBall x r×ˢIcc a b)
  rw [←(paraHomeomorph n).image_closure,closure_prod_eq,closure_ball x hr.ne',closure_Ioo hab.ne]

theorem actualBallCylinder_frontier_partition {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b):
    frontier (actualBallCylinder x r a b)=
      actualBallCylinderParabolicBoundary x r a b∪actualBallCylinderTopInterior x r b:=by
  rw [(actualBallCylinder_open x r a b).frontier_eq,actualBallCylinder_closure x hr hab]
  ext z
  rw [mem_diff,mem_union,actualBallCylinder_mem,actualBallCylinder_parabolic_mem,actualBallCylinder_top_mem]
  have he:z∈paraMake '' (closedBall x r×ˢIcc a b)↔
      z.1∈closedBall x r∧timeValue z.2∈Icc a b:=by
    constructor
    · rintro ⟨w,hw,rfl⟩;exact hw
    · intro h;exact ⟨paraValue z,h,paraMake_value z⟩
  rw [he]
  simp only [mem_closedBall,mem_ball,mem_sphere,mem_Icc,mem_Ioo]
  constructor
  · rintro ⟨⟨hd,ha,hb⟩,hout⟩
    by_cases hEq:dist z.1 x=r
    · exact Or.inl (Or.inr ⟨hEq,ha,hb⟩)
    · have hL:dist z.1 x<r:=lt_of_le_of_ne hd hEq
      by_cases hA:timeValue z.2=a
      · exact Or.inl (Or.inl ⟨hd,hA⟩)
      · have hB:timeValue z.2=b:=by
          by_contra hB
          exact hout ⟨hL,lt_of_le_of_ne ha (fun he=>hA he.symm),lt_of_le_of_ne hb hB⟩
        exact Or.inr ⟨hL,hB⟩
  · rintro ((⟨hd,rfl⟩|⟨hd,ha,hb⟩)|⟨hd,hb⟩)
    · exact ⟨⟨hd,le_rfl,hab.le⟩,by rintro ⟨_,ha,_⟩;exact lt_irrefl _ ha⟩
    · exact ⟨⟨hd.le,ha,hb⟩,by rintro ⟨h,_,_⟩;exact h.ne hd⟩
    · exact ⟨⟨hd.le,by linarith,by linarith⟩,by rintro ⟨_,_,h⟩;linarith⟩

/-- For any starting point on a spatial sphere, at least one of the
path and its negative is outside the open spatial ball at EACH lag.
Triangle inequality and exact symmetry replace any projected law. -/
theorem actual_ball_lateral_outside_half {n:ℕ}(x:Spatial n){r:ℝ}(z:Spatial n)
    (hz:‖z-x‖=r)(s:ℝ≥0):
    (1/2:ℝ≥0∞)≤wienerMeasure n {p|r≤‖physicalPos z s p-x‖}:=by
  let S:Set (SpatialPath n):={p|r≤‖physicalPos z s p-x‖}
  let negPath:SpatialPath n→SpatialPath n:=fun p=>-p
  have hS:MeasurableSet S:=measurableSet_le measurable_const
    (((physicalPos_variable_measurable z measurable_const).sub measurable_const).norm)
  have hNeg:wienerMeasure n (negPath ⁻¹'S)=wienerMeasure n S:=by
    rw [←Measure.map_apply spatialPath_neg_measurable hS]
    exact congrArg (fun μ:Measure (SpatialPath n)=>μ S) (actual_wiener_neg (wienerLaw_actual n))
  have he:S∪negPath ⁻¹' S=univ:=by
    ext p
    simp only [mem_union,mem_univ,iff_true,mem_preimage]
    by_contra! h
    have h1:‖z+√(2:ℝ) •p s-x‖<r:=lt_of_not_ge h.1
    have h2:‖z-√(2:ℝ) •p s-x‖<r:=by
      have h2':‖physicalPos z s (-p)-x‖<r:=lt_of_not_ge h.2
      simpa [physicalPos,ContinuousMap.neg_apply,smul_neg,sub_eq_add_neg] using h2'
    have ht:=norm_add_le (z+√(2:ℝ) •p s-x) (z-√(2:ℝ) •p s-x)
    have he':(z+√(2:ℝ) •p s-x)+(z-√(2:ℝ) •p s-x)=(2:ℝ) • (z-x):=by
      rw [two_smul]
      abel
    rw [he',norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ)),hz] at ht
    linarith
  have hU:=measure_union_le (μ:=wienerMeasure n) S (negPath ⁻¹'S)
  rw [he,measure_univ,hNeg] at hU
  have hHalf:(1:ℝ≥0∞)/2=(2:ℝ≥0∞)⁻¹:=by simp
  rw [hHalf]
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num)).mp
  rw [ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num),two_mul]
  exact hU

theorem actualBallCylinder_lateral_immediate {n:ℕ}(x:Spatial n)(r a b:ℝ)
    (c:Clock)(z:SpaceTime n)(hz:z.1∈sphere x r):
    wienerMeasure n (actualImmediateReturn c (actualBallCylinder x r a b) z)=1:=by
  have hzR:‖z.1-x‖=r:=by simpa [mem_sphere,dist_eq_norm] using hz
  have hΩ:=actualBallCylinder_open x r a b
  have hC:(actualBallCylinder x r a b)ᶜ.Nonempty:=by
    refine ⟨z,?_⟩
    intro h
    have hd:dist z.1 x<r:=((actualBallCylinder_mem x r a b z).1 h).1
    rw [dist_eq_norm,hzR] at hd
    exact lt_irrefl _ hd
  apply actualImmediateReturn_of_small_hits (c:=c) hΩ hC z (q:=1/2) (by norm_num)
  intro s hs
  apply (actual_ball_lateral_outside_half x z.1 hzR s).trans
  apply measure_mono
  intro p hp
  refine ⟨s,hs,le_rfl,?_⟩
  intro h
  have hh:=((actualBallCylinder_mem x r a b _).1 h).1
  have hd:‖physicalPos z.1 s p-x‖<r:=by
    simpa [physicalPos,trajectory,dist_eq_norm] using hh
  exact (not_lt_of_ge hp) hd

theorem actualBallCylinder_bottom_immediate {n:ℕ}(x:Spatial n)(r a b:ℝ)
    (z:SpaceTime n)(hz:timeValue z.2=a):
    wienerMeasure n (actualImmediateReturn .backward (actualBallCylinder x r a b) z)=1:=by
  have he:actualImmediateReturn .backward (actualBallCylinder x r a b) z=univ:=by
    ext p
    constructor
    · intro _;exact mem_univ _
    · intro _ s hs
      refine ⟨s,hs,le_rfl,?_⟩
      intro h
      have ht:=((actualBallCylinder_mem x r a b _).1 h).2.1
      change a<timeValue z.2-(s:ℝ) at ht
      linarith [show 0<(s:ℝ) from hs]
  rw [he,measure_univ]

theorem actualBallCylinder_parabolic_immediate {n:ℕ}(x:Spatial n)(r a b:ℝ)
    (z:SpaceTime n)(hz:z∈actualBallCylinderParabolicBoundary x r a b):
    wienerMeasure n (actualImmediateReturn .backward (actualBallCylinder x r a b) z)=1:=by
  rcases (actualBallCylinder_parabolic_mem x r a b z).1 hz with h|h
  · exact actualBallCylinder_bottom_immediate x r a b z h.2
  · exact actualBallCylinder_lateral_immediate x r a b .backward z h.1

theorem actualBallCylinder_parabolic_test {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b)(z:SpaceTime n)(hz:z∈actualBallCylinderParabolicBoundary x r a b)
    (zj:ℕ→SpaceTime n)(hInside:∀j,zj j∈actualBallCylinder x r a b)
    (hConv:Tendsto zj atTop (𝓝 z))(φ:SpaceTime n→ᵇℝ):
    Tendsto (fun j=>∫w,φ w∂caloricMeasure (wienerMeasure n) .backward
      (actualBallCylinder x r a b) (zj j)) atTop (𝓝 (φ z)):=by
  have hΩ:=actualBallCylinder_open x r a b
  have hF:z∈frontier (actualBallCylinder x r a b):=by
    rw [actualBallCylinder_frontier_partition x hr hab]
    exact Or.inl hz
  exact actual_regular_boundary_test hΩ ⟨z,(hΩ.frontier_eq.symm ▸ hF).2⟩ hab
    (fun w hw=>((actualBallCylinder_mem x r a b w).1 hw).2)
    z (actualBallCylinder_parabolic_immediate x r a b z hz) zj hInside hConv φ

theorem actualBallCylinder_top_singular {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b)(z:SpaceTime n)(hz:z∈actualBallCylinderTopInterior x r b):
    z∈bgSingularBoundary (actualBallCylinder x r a b):=by
  let Ω:=actualBallCylinder x r a b
  obtain ⟨hX,hT⟩:=(actualBallCylinder_top_mem x r b z).1 hz
  have hF:z∈frontier Ω:=by unfold Ω;rw [actualBallCylinder_frontier_partition x hr hab];exact Or.inr hz
  have hD:dist z.1 x<r:=hX
  let δ:=min ((r-dist z.1 x)/2) (√(b-a)/2)
  have hδ:0<δ:=lt_min (by linarith) (half_pos (sqrt_pos.2 (by linarith)))
  have hN:z∉bgNormalBoundary Ω:=by
    intro h
    obtain ⟨w,hw,hPast,hDist⟩:=h.2 δ hδ
    have hMetric:dist w z<δ:=hDist
    rw [parabolic_dist,max_lt_iff] at hMetric
    have hSpatial:w.1∈ball x r:=by
      change dist w.1 x<r
      have hSmall:dist w.1 z.1<δ:=by rw [dist_eq_norm];exact hMetric.1
      have hTriangle:=dist_triangle w.1 z.1 x
      have hδ' : δ≤(r-dist z.1 x)/2:=min_le_left _ _
      linarith
    have hTime:timeValue w.2∈Ioo a b:=by
      have hTdiff:=abs_lt.mp ((sqrt_abs_lt_iff hδ).1 hMetric.2)
      have hδ' :δ≤√(b-a)/2:=min_le_right _ _
      have hs:=Real.sq_sqrt (by linarith:0≤b-a)
      have hSq:δ^2≤(√(b-a)/2)^2:=pow_le_pow_left₀ hδ.le hδ' 2
      constructor
      · nlinarith [hTdiff.1]
      · linarith
    exact hw ((actualBallCylinder_mem x r a b w).2 ⟨hSpatial,hTime⟩)
  have hS:z∉bgSemiSingularBoundary Ω:=by
    intro h
    obtain ⟨w,hw,hFuture,_⟩:=h.2 1 (by norm_num)
    have hTW:=((actualBallCylinder_mem x r a b w).1 hw).2.2
    linarith
  exact ⟨hF,fun h=>h.elim hN hS⟩

theorem actualBallCylinder_parabolic_normal {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b)(z:SpaceTime n)(hz:z∈actualBallCylinderParabolicBoundary x r a b):
    z∈bgNormalBoundary (actualBallCylinder x r a b):=by
  have hΩ:=actualBallCylinder_open x r a b
  have hF:z∈frontier (actualBallCylinder x r a b):=by
    rw [actualBallCylinder_frontier_partition x hr hab];exact Or.inl hz
  exact actual_immediate_normal_boundary hΩ ⟨z,(hΩ.frontier_eq.symm ▸ hF).2⟩ hF
    (actualBallCylinder_parabolic_immediate x r a b z hz)

theorem actualBallCylinder_essential_eq {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b):
    bgEssentialBoundary (actualBallCylinder x r a b)=actualBallCylinderParabolicBoundary x r a b:=by
  ext z
  constructor
  · intro hz
    have hF:z∈frontier (actualBallCylinder x r a b):=by
      rcases hz with h|h
      · exact h.1
      · exact h.1.1
    rw [actualBallCylinder_frontier_partition x hr hab] at hF
    exact hF.elim id (fun h=>False.elim ((actualBallCylinder_top_singular x hr hab z h).2 hz))
  · intro hz
    exact Or.inl (actualBallCylinder_parabolic_normal x hr hab z hz)

theorem actualBallCylinder_exit_parabolic_support {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b){z:SpaceTime n}(hz:z∈actualBallCylinder x r a b):
    caloricMeasure (wienerMeasure n) .backward (actualBallCylinder x r a b) z
      (actualBallCylinderParabolicBoundary x r a b)ᶜ=0:=by
  rw [←actualBallCylinder_essential_eq x hr hab]
  exact actual_caloric_essential_support (actualBallCylinder_open x r a b) hz


end Caloric.Actual
