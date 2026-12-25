import R248.ActualCubeAffine
import R248.ActualCubeTransverse

namespace R248.Actual
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def euclideanCubeProb (d:ℕ):Measure (Space d):=
  ENNReal.ofReal ((regionVolume (geometricRegion .cube (0:Space d) 1))⁻¹) • volume.restrict (geometricRegion .cube (0:Space d) 1)

theorem actual_cube_preserving (d:ℕ):MeasurePreserving (heatCoordEquiv d) (euclideanCubeProb d) (cubeProb d):=by
  let E:=heatCoordEquiv d
  have he:E⁻¹' unitCube d=geometricRegion .cube (0:Space d) 1:=by
    ext x
    change (∀ i:Fin d,(E x) i∈intervalI) ↔∀ i:Fin d,|x i- (0:Space d) i|≤1
    simp only [PiLp.zero_apply,sub_zero,abs_le]
    rfl
  have H:MeasurePreserving E (volume.restrict (geometricRegion .cube (0:Space d) 1)) (volume.restrict (unitCube d)):=by
    rw [←he]
    exact (heatCoord_preserving d).restrict_preimage_emb E.measurableEmbedding (unitCube d)
  refine ⟨E.measurable,?_⟩
  unfold euclideanCubeProb
  rw [Measure.map_smul,cubeRegion_volume_real (0:Space d) zero_lt_one,cubeProb_eq_restrict,H.map_eq]
  norm_num
  rw [←inv_pow]
  norm_num

def cubePoint (n:ℕ):ℝ×R245.HeatSpace n≃ᵐ Space (n+1):=
  (splitCoord (0:Fin (n+1))).symm.trans (heatCoordEquiv (n+1)).symm

theorem cubePoint_preserving (n:ℕ):
    MeasurePreserving (cubePoint n) (intervalProb.prod (cubeProb n)) (euclideanCubeProb (n+1)):=
  (actual_cube_preserving (n+1)).symm.comp (cubeProb_split (0:Fin (n+1))).symm

theorem cubePoint_first {n:ℕ} (t:ℝ) (v:R245.HeatSpace n):
    cubePoint n (t,v) 0=t:=by
  change (splitCoord (0:Fin (n+1))).symm (t,v) 0=t
  exact splitCoord_symm_same _ _ _

theorem cubePoint_other {n:ℕ} (t:ℝ) (v:R245.HeatSpace n) (j:Fin n):
    cubePoint n (t,v) ((0:Fin (n+1)).succAbove j)=v j:=by
  change (splitCoord (0:Fin (n+1))).symm (t,v) ((0:Fin (n+1)).succAbove j)=v j
  exact splitCoord_symm_other _ _ _ _

theorem cubePoint_norm_sq {n:ℕ} (t:ℝ) (v:R245.HeatSpace n):
    ‖cubePoint n (t,v)‖^2=t^2+∑ j:Fin n,(v j)^2:=by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),Fin.sum_univ_succ,cubePoint_first,Real.norm_eq_abs,sq_abs]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Fin.succAbove_zero,cubePoint_other,Real.norm_eq_abs,sq_abs]

theorem cubePoint_norm_transverse {n:ℕ} (t:ℝ) (v:R245.HeatSpace n) (hv:v∈unitCube n):
    (‖cubePoint n (t,v)‖/Real.sqrt (((n+1:ℕ):ℝ)/3))^2=
      transverseSquare v+(3/((n+1:ℕ):ℝ))*t^2:=by
  have H:∀ j:Fin n,unitSquare (v j)=(v j)^2:=fun j=>unitSquare_eq (hv j)
  rw [div_pow,cubePoint_norm_sq,Real.sq_sqrt (by positivity)]
  unfold transverseSquare cubeSquareSum
  simp_rw [H]
  ring

theorem cubePoint_scaled_coordinate {n:ℕ} {s:ℝ} (t:ℝ) (v:R245.HeatSpace n)
    (hs:0<s) (he:‖cubePoint n (t,v)‖=Real.sqrt (((n+1:ℕ):ℝ)/3)*s):
    Real.sqrt ((n+1:ℕ):ℝ)*cubePoint n (t,v) 0/‖cubePoint n (t,v)‖=Real.sqrt 3*t/s:=by
  rw [cubePoint_first,he,Real.sqrt_div (by positivity)]
  field_simp [hs.ne',(Real.sqrt_pos.2 (by positivity : (0:ℝ)<(n+1:ℕ))).ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne']
  ring

theorem euclideanCubeProb_integral {d:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:Space d→F):
    ∫ x,f x ∂euclideanCubeProb d=
      (regionVolume (geometricRegion .cube (0:Space d) 1))⁻¹ • ∫ x in geometricRegion .cube (0:Space d) 1,f x:=by
  unfold euclideanCubeProb
  rw [integral_smul_measure]
  unfold regionVolume
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg)]

theorem euclideanCubeProb_ae {d:ℕ} {P:Space d→Prop} (h:∀ᵐ x ∂volume,P x):
    ∀ᵐ x ∂euclideanCubeProb d,P x:=by
  unfold euclideanCubeProb
  exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

theorem euclideanCubeProb_integrable {d:ℕ} (g:L2Space d):Integrable (g:Space d→ℂ) (euclideanCubeProb d):=by
  let S:=geometricRegion .cube (0:Space d) 1
  have hP:=region_volume_pos_finite .cube (0:Space d) 1 zero_lt_one
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by rw [Measure.restrict_apply_univ];exact hP.2⟩
  exact (((Lp.memLp g).restrict S).integrable (by norm_num)).smul_measure ENNReal.ofReal_ne_top

theorem cube_scalar_osc_expectation {d:ℕ} (g:L2Space d):
    localOscillation .one (geometricRegion .cube (0:Space d) 1) (fun _:Fin 1=>g)=
      ∫ x,‖g x-localMean (geometricRegion .cube (0:Space d) 1) g‖ ∂euclideanCubeProb d:=by
  rw [euclideanCubeProb_integral]
  simp only [localOscillation,oscillationSq,Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _),centeredCoord,smul_eq_mul]

end
end R248.Actual
