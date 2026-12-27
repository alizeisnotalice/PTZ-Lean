import Caloric.ActualHalfspaceDensity
import Caloric.ActualAllPoleStaticRay
import Caloric.ActualTransverseDimCover
import Caloric.ActualAmbientDimension
import Caloric.ActualSourceGaugeDimension
import Caloric.ActualUpperTheorem

/-! The literal half-space benchmark has dimension n+1 in the
parabolic metric, including spatial dimension one.  Its positive
time density gives an r² Frostman estimate in the normal plane;
the true transverse coordinates add n-1.  For the opposite
inequality the actual exit law is carried by the real hyperplane,
with its inherited parabolic metric, not an ambient proxy.
Source-only until elaboration. -/

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1500000

theorem actual_halfspace_time_ball {b:ℝ}(hb:0<b)(c:Clock)(z:SpaceTime 1)
    {r:ℝ}(hr:0<r):
    caloricMeasure (wienerMeasure 1) c (rayDomain 0 b) (rayPole 1) (ball z r)≤
      ENNReal.ofReal ((8/b^2)*r^2):=by
  let ν:=caloricMeasure (wienerMeasure 1) c (rayDomain 0 b) (rayPole 1)
  let t:=halfspaceElapsed z
  let I:=Ioo (t-r^2) (t+r^2)
  have hSub:ball z r⊆halfspaceElapsed ⁻¹' I:=by
    intro w hw
    change dist w z<r at hw
    rw [parabolic_dist,max_lt_iff] at hw
    have hSq:|timeValue w.2-timeValue z.2|<r^2:=by
      have h := (sq_lt_sq₀ (sqrt_nonneg _) hr.le).mpr hw.2
      rwa [sq_sqrt (abs_nonneg _)] at h
    have hAbs:|halfspaceElapsed w-t|<r^2:=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_lt hSq
    change halfspaceElapsed w∈I
    exact ⟨by linarith [(abs_lt.mp hAbs).1],by linarith [(abs_lt.mp hAbs).2]⟩
  calc
    _≤ν (halfspaceElapsed ⁻¹' I):=measure_mono hSub
    _=rayHitTimeLaw (wienerMeasure 1) 0 b I:=by
      rw [←Measure.map_apply halfspaceElapsed_measurable measurableSet_Ioo,
        actual_halfspace_elapsed_marginal]
    _=(volume:Measure ℝ).withDensity (fun t=>ENNReal.ofReal (rayDensity b t)) I:=by
      rw [actual_ray_hitting_density (wienerLaw_actual 1) _ hb]
    _≤ENNReal.ofReal (4/b^2)*volume I:=by
      rw [withDensity_apply _ measurableSet_Ioo]
      calc
        _≤∫⁻ _ : ℝ,ENNReal.ofReal (4/b^2)∂(volume.restrict I):=
          lintegral_mono fun t=>ENNReal.ofReal_le_ofReal (rayDensity_uniform_bound hb t)
        _=_:=by rw [lintegral_const,Measure.restrict_apply_univ]
    _=_:=by
      rw [Real.volume_Ioo,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem actual_halfspace_caloric_gauge {n:ℕ}(i:Fin (n+1)){b:ℝ}(hb:0<b)(c:Clock):
    caloricMeasure (wienerMeasure (n+1)) c (rayDomain i b) (rayPole (n+1))≪
      sourceGaugeHausdorff ((n:ℝ)+2) 0:=by
  let Ω:=rayDomain (0:Fin 1) b
  let z:=rayPole (n+1)
  let ν:=caloricMeasure (wienerMeasure 1) c Ω (rayPole 1)
  have hz:actualCoordinateProject i z∈Ω:=by
    rw [actualCoordinateProject_rayPole]
    exact rayPole_mem _ hb
  have hLift:=actualCoordinateHeatLift_eq_caloric i c (rayDomain_open (0:Fin 1) b) hz
  rw [actualCoordinateProject_rayPole,actualCoordinate_rayDomain] at hLift
  change actualCoordinateHeatLift i z ν=
    caloricMeasure (wienerMeasure (n+1)) c (rayDomain i b) (rayPole (n+1)) at hLift
  rw [←hLift]
  apply (actualCoordinateHeatLift_ac i z ν).trans
  have H := actualCoordinateLift_gauge_ac i ν (s:=2) (A:=0)
    (C:=8/b^2) (δ:=1) (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (fun x r hr _=>by
      simpa [sourceGaugeReal,Real.rpow_two] using actual_halfspace_time_ball hb c x hr)
  simpa only [show (2:ℝ)+(n:ℝ)=(n:ℝ)+2 from add_comm _ _] using H

def halfspaceBoundaryMap {n:ℕ}(i:Fin (n+1))(b:ℝ)(z:SpaceTime n):SpaceTime (n+1):=
  actualCoordinateMerge i ((renewalScalarPoint b,z.2),z.1)

theorem halfspaceBoundaryMap_range {n:ℕ}(i:Fin (n+1))(b:ℝ):
    range (halfspaceBoundaryMap i b)={z:SpaceTime (n+1)|z.1 i=b}:=by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    change Fin.insertNth (α:=fun _=>ℝ) i ((renewalScalarPoint b) 0) (fun j=>w.1 j) i=b
    rw [Fin.insertNth_apply_same,renewalScalarPoint_coordinate]
  · intro hz
    refine ⟨(actualCoordinateDrop i z.1,z.2),?_⟩
    unfold halfspaceBoundaryMap
    have hproj:actualCoordinateProject i z=(renewalScalarPoint b,z.2):=by
      unfold actualCoordinateProject
      rw [show z.1 i=b from hz]
    rw [←hproj,actualCoordinateMerge_split]

theorem halfspaceBoundaryMap_lipschitz {n:ℕ}(i:Fin (n+1))(b:ℝ):
    LipschitzWith 2 (halfspaceBoundaryMap i b):=by
  let j:SpaceTime n→SpaceTime 1×Spatial n:=fun z=>((renewalScalarPoint b,z.2),z.1)
  have hJ:Isometry j:=by
    apply Isometry.of_dist_eq
    intro z w
    rw [Prod.dist_eq,parabolic_dist,parabolic_dist]
    simp [j,dist_eq_norm,max_comm]
  change LipschitzWith (2:ℝ≥0) (actualCoordinateMerge i ∘ j)
  simpa only [mul_one] using (actualCoordinateMerge_lipschitz i).comp hJ.lipschitzWith

theorem actual_para_zero_dim_le:dimH (univ:Set (SpaceTime 0))≤2:=by
  let f:ℝ→SpaceTime 0:=fun t=>(0,timeMake t)
  have hR:range f=univ:=by
    ext z
    simp only [mem_range,mem_univ,iff_true]
    exact ⟨timeValue z.2,Prod.ext (Subsingleton.elim _ _) (timeMake_value _)⟩
  have hF:HolderWith 1 (1/2) f:=by
    intro x y
    rw [edist_dist,edist_dist,parabolic_dist]
    simp only [f,timeValue_make,sub_self,norm_zero,max_eq_right (sqrt_nonneg _),
      ENNReal.coe_one,one_mul]
    rw [Real.dist_eq,Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    norm_num
  have h := hF.dimH_range_le (by norm_num)
  rw [hR,Real.dimH_univ] at h
  convert h using 1
  norm_num

theorem halfspaceBoundary_dim_le {n:ℕ}(i:Fin (n+1))(b:ℝ):
    dimH {z:SpaceTime (n+1)|z.1 i=b}≤((n+2:ℕ):ℝ≥0∞):=by
  rw [←halfspaceBoundaryMap_range i b]
  apply ((halfspaceBoundaryMap_lipschitz i b).dimH_range_le).trans
  by_cases hn:0<n
  · exact actual_para_ambient_dim_le hn
  · have he:n=0:=by omega
    subst n
    simpa using actual_para_zero_dim_le

theorem actual_halfspace_caloric_mass_one {n:ℕ}(i:Fin (n+1)){b:ℝ}(hb:0<b)(c:Clock):
    caloricMeasure (wienerMeasure (n+1)) c (rayDomain i b) (rayPole (n+1)) univ=1:=by
  have h:=congrArg (fun μ:Measure ℝ=>μ univ)
    (actual_halfspace_elapsed_marginal (wienerMeasure (n+1)) i b c)
  rw [Measure.map_apply halfspaceElapsed_measurable MeasurableSet.univ,preimage_univ,
    actual_ray_hit_mass_one (wienerLaw_actual (n+1)) i hb] at h
  exact h

theorem actual_halfspace_dimension {n:ℕ}(i:Fin (n+1)){b:ℝ}(hb:0<b)(c:Clock):
    let μ:=caloricMeasure (wienerMeasure (n+1)) c (rayDomain i b) (rayPole (n+1))
    lowerMeasureDim μ=((n+2:ℕ):ℝ≥0∞)∧upperMeasureDim μ=((n+2:ℕ):ℝ≥0∞):=by
  intro μ
  let E: Set (SpaceTime (n+1)):={z|z.1 i=b}
  have hE:MeasurableSet E:=(isClosed_eq
    ((PiLp.continuous_apply 2 (fun _:Fin (n+1)=>ℝ) i).comp continuous_fst)
    continuous_const).measurableSet
  have hSupp:μ Eᶜ=0:=by
    rw [caloricMeasure_apply _ (rayDomain_open i b) _ hE.compl]
    apply measure_mono_null (t:={p:SpatialPath (n+1)|p 0≠0})
    · intro p hp
      intro h0
      exact hp.1 (ray_frontier_coordinate i b (exitPoint_mem_frontier
        (rayDomain_open i b) (rayPole_mem i hb) h0 hp.2))
    · exact ae_iff.mp (wiener_zero_ae (wienerLaw_actual (n+1)))
  have hUpper:upperMeasureDim μ≤((n+2:ℕ):ℝ≥0∞):=
    (upperMeasureDim_le_carrier μ hE hSupp).trans (halfspaceBoundary_dim_le i b)
  have hLower:((n+2:ℕ):ℝ≥0∞)≤lowerMeasureDim μ:=by
    have H:=actualSourceGauge_lower_dimension μ (s:=((n+2:ℕ):ℝ≥0)) (A:=0) (by norm_num)
      (by push_cast;exact actual_halfspace_caloric_gauge i hb c)
    exact_mod_cast H
  have hn:μ≠0:=by
    intro h
    have hm:=actual_halfspace_caloric_mass_one i hb c
    change μ univ=1 at hm
    simp [h] at hm
  have hMid:=lowerDim_le_upperDim hn
  exact ⟨le_antisymm (hMid.trans hUpper) hLower,le_antisymm hUpper (hLower.trans hMid)⟩

theorem actual_halfspace_dimension_at_pole {n:ℕ}(i:Fin (n+1)){b:ℝ}(hb:0<b)
    (c:Clock)(z:SpaceTime (n+1)):
    upperMeasureDim (caloricMeasure (wienerMeasure (n+1)) c
      (rayDomain i (z.1 i+b)) z)=((n+2:ℕ):ℝ≥0∞):=by
  let Ω:=rayDomain i (z.1 i+b)
  let W:=wienerMeasure (n+1)
  have hDomain:actualElapsedDomain c z Ω=rayDomain i b:=by
    ext w
    change z.1 i+w.1 i<z.1 i+b ↔ w.1 i<b
    exact add_lt_add_iff_left _
  have hOrigin:originST (n+1)=rayPole (n+1):=rfl
  have hμ:elapsedExitMeasure W c Ω z=caloricMeasure W .forward (rayDomain i b) (rayPole (n+1)):=by
    rw [elapsedExitMeasure_origin,hDomain,hOrigin]
  have hMap:elapsedExitMeasure W c Ω z=
      Measure.map (elapsedCoordinateHomeomorph c z) (caloricMeasure W c Ω z):=
    elapsedExitMeasure_eq_map W c (rayDomain_open _ _) z
  calc
    _=upperMeasureDim (Measure.map (elapsedCoordinateHomeomorph c z) (caloricMeasure W c Ω z)):=
      (upperMeasureDim_map_isometric_homeomorph _ (elapsedCoordinate_isometry c z) _).symm
    _=_:=by rw [←hMap,hμ];exact (actual_halfspace_dimension i hb .forward).2

end Caloric.Actual
