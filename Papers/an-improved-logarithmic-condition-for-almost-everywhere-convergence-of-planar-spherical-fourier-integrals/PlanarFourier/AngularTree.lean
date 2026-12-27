import PlanarFourier.TransverseOverlap
import R210.ActualRotatingSymbols
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.Floor

/- Canonical consolidated source component: PlanarFourier.SquaredAnnulusGeometry -/


namespace PlanarFourier
open MeasureTheory Set Filter Metric R210.Actual
open scoped Classical ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def determinantPair (x y:E):ℝ := x 0*y 1-x 1*y 0

lemma plane_norm_sq (x:E):‖x‖^2=(x 0)^2+(x 1)^2:=by
  have h:=plane_norm_pair (planeChart x)
  rw [MeasurableEquiv.symm_apply_apply,planeChart_apply] at h
  exact h
lemma dot_coordinates (x y:E):inner ℝ x y=x 0*y 0+x 1*y 1:=by
  simpa [planeChart_apply] using plane_inner_pair (planeChart x) (planeChart y)
lemma determinantPair_cauchy (x y:E):|determinantPair x y|≤‖x‖*‖y‖:=by
  have h:determinantPair x y^2+(inner ℝ x y)^2=‖x‖^2*‖y‖^2:=by
    rw [dot_coordinates,plane_norm_sq,plane_norm_sq]
    unfold determinantPair;ring
  have hp:0≤‖x‖*‖y‖:=by positivity
  refine abs_le_of_sq_le_sq ?_ hp
  rw [mul_pow]
  linarith [sq_nonneg (inner ℝ x y)]
lemma determinantPair_add (x y z w:E):
    determinantPair (x+z) (y+w)=determinantPair x y+determinantPair z y+
      determinantPair x w+determinantPair z w:=by
  unfold determinantPair
  simp only [PiLp.add_apply];ring
lemma determinantPair_sub_self (x u:E):determinantPair x (x-u)= -determinantPair x u:=by
  unfold determinantPair;simp only [PiLp.sub_apply];ring
lemma determinantPair_same (x:E):determinantPair x x=0:=by unfold determinantPair;ring
lemma determinantPair_zero (x:E):determinantPair x 0=0:=by simp [determinantPair]

lemma rotated_squared_norm (θ:ℝ)(x:E):
    coord θ x ^2+tac θ x ^2=‖x‖^2:=by
  rw [plane_norm_sq]
  unfold coord tac
  calc
    _=((x 0)^2+(x 1)^2)*(Real.cos θ^2+Real.sin θ^2):=by ring
    _=_:=by rw [Real.cos_sq_add_sin_sq,mul_one]
lemma rotated_dot (θ:ℝ)(x y:E):
    inner ℝ x y=coord θ x*coord θ y+tac θ x*tac θ y:=by
  rw [dot_coordinates]
  unfold coord tac
  calc
    _=(x 0*y 0+x 1*y 1)*(Real.cos θ^2+Real.sin θ^2):=by rw [Real.cos_sq_add_sin_sq,mul_one]
    _=_:=by ring
lemma coord_abs_le_norm (θ:ℝ)(x:E):|coord θ x|≤‖x‖:=by
  have h:=rotated_squared_norm θ x
  exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (tac θ x)]) (norm_nonneg x)
lemma tac_abs_le_norm (θ:ℝ)(x:E):|tac θ x|≤‖x‖:=by
  have h:=rotated_squared_norm θ x
  exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (coord θ x)]) (norm_nonneg x)
lemma rotated_coord_add (θ:ℝ)(x y:E):coord θ (x+y)=coord θ x+coord θ y:=by
  unfold coord;simp only [PiLp.add_apply];ring
lemma rotated_tac_add (θ:ℝ)(x y:E):tac θ (x+y)=tac θ x+tac θ y:=by
  unfold tac;simp only [PiLp.add_apply];ring
lemma rotated_coord_sub (θ:ℝ)(x y:E):coord θ (x-y)=coord θ x-coord θ y:=by
  unfold coord;simp only [PiLp.sub_apply];ring
lemma rotated_tac_sub (θ:ℝ)(x y:E):tac θ (x-y)=tac θ x-tac θ y:=by
  unfold tac;simp only [PiLp.sub_apply];ring
lemma rotated_det (θ:ℝ)(x y:E):determinantPair x y=
    coord θ x*tac θ y-tac θ x*coord θ y:=by
  unfold determinantPair coord tac
  calc
    _=(x 0*y 1-x 1*y 0)*(Real.cos θ^2+Real.sin θ^2):=by rw [Real.cos_sq_add_sin_sq,mul_one]
    _=_:=by ring

def rotationMatrix (θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![Real.cos θ,Real.sin θ;-Real.sin θ,Real.cos θ]
def rotationLinear (θ:ℝ):E→ₗ[ℝ]E:=Matrix.toEuclideanLin (rotationMatrix θ)
lemma rotationLinear_coords (θ:ℝ)(x:E):
    planeChart (rotationLinear θ x)=(coord θ x,tac θ x):=by
  rw [planeChart_apply]
  simp [rotationLinear,Matrix.toEuclideanLin_apply,rotationMatrix,coord,tac,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]
lemma rotationLinear_det (θ:ℝ):LinearMap.det (rotationLinear θ)=1:=by
  rw [rotationLinear,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,Matrix.det_fin_two]
  simp [rotationMatrix]
  nlinarith [Real.cos_sq_add_sin_sq θ]
lemma rotationLinear_measure_preserving (θ:ℝ):MeasurePreserving (rotationLinear θ)
    (volume:Measure E) volume:=by
  have hd:=rotationLinear_det θ
  refine ⟨ (rotationLinear θ).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (fun h=>one_ne_zero (hd.symm.trans h)),hd]
  norm_num

def rotationPair (θ:ℝ)(x:E):ℝ×ℝ:=(coord θ x,tac θ x)
lemma rotationPair_preserving (θ:ℝ):MeasurePreserving (rotationPair θ)
    (volume:Measure E) volume:=by
  convert planeChart_preserving.comp (rotationLinear_measure_preserving θ) using 1
  funext x
  exact (rotationLinear_coords θ x).symm

lemma frequencyComplex_norm (x:E):‖frequencyComplex x‖=‖x‖:=by
  have H:‖frequencyComplex x‖^2=‖x‖^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,plane_norm_sq]
    unfold frequencyComplex;simp;ring
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg (frequencyComplex x)) (norm_nonneg x)).mp H.le)
    ((sq_le_sq₀ (norm_nonneg x) (norm_nonneg (frequencyComplex x))).mp H.ge)
lemma rotate_to_first_axis (u:E):
    let θ:ℝ:=(frequencyComplex u).arg
    coord θ u=‖u‖∧tac θ u=0:=by
  dsimp
  rw [coord_cos,tac_cos,sub_self,Real.cos_zero,mul_one,zero_add,Real.cos_pi_div_two,mul_zero,frequencyComplex_norm]
  exact ⟨rfl,rfl⟩

/-- Actual Euclidean overlap estimate in squared-radius coordinates.
No polar Jacobian theorem is needed: rotation and the elementary
one-dimensional transverse slices give the sharp ε²/τ dependence. -/
theorem rotated_overlap_measure {A B:Set E}{a b ε τ:ℝ}
    (hε:0≤ε)(hτ:0<τ)
    (hA:∀ξ∈A,a≤‖ξ‖^2∧‖ξ‖^2≤a+ε)
    (hB:∀ξ∈B,b≤‖ξ‖^2∧‖ξ‖^2≤b+ε)
    (hdet:∀ξ∈A,∀η∈B,τ≤|determinantPair ξ η|)(u:E):
    volume {ξ:E|ξ∈A∧ξ-u∈B}≤ENNReal.ofReal (2*ε^2/τ):=by
  let O:Set E:={ξ|ξ∈A∧ξ-u∈B}
  change volume O≤_
  by_cases he:O.Nonempty
  · obtain ⟨ξ,hξ⟩:=he
    have hu:u≠0:=by
      intro h
      have hh:=hdet ξ hξ.1 (ξ-u) hξ.2
      rw [h,sub_zero,determinantPair_same,abs_zero] at hh
      linarith
    let d:=‖u‖
    have hd:0<d:=norm_pos_iff.mpr hu
    let θ:ℝ:=(frequencyComplex u).arg
    have hrot:coord θ u=d∧tac θ u=0:=rotate_to_first_axis u
    have H:O⊆ (rotationPair θ)⁻¹' transverseOverlap d a b ε τ:=by
      intro x hx
      have ha:=hA x hx.1
      have hb:=hB (x-u) hx.2
      have hdet':=hdet x hx.1 (x-u) hx.2
      rw [←rotated_squared_norm θ x] at ha
      rw [←rotated_squared_norm θ (x-u),rotated_coord_sub,rotated_tac_sub,hrot.1,hrot.2,sub_zero] at hb
      rw [determinantPair_sub_self,abs_neg,rotated_det θ,hrot.1,hrot.2,mul_zero,zero_sub,abs_neg,mul_comm] at hdet'
      exact ⟨ha.1,ha.2,hb.1,hb.2,hdet'⟩
    refine (measure_mono H).trans ?_
    rw [←Measure.map_apply (rotationPair_preserving θ).measurable (transverseOverlap_measurable _ _ _ _ _),
      (rotationPair_preserving θ).map_eq]
    exact transverse_overlap_measure hd hε hτ
  · rw [show O=∅ from Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
    exact zero_le _

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.ProjectiveAngles -/




namespace PlanarFourier
open MeasureTheory Set Real R210.Actual
open scoped Classical RealInnerProductSpace ENNReal
open Function
noncomputable section
set_option maxHeartbeats 2200000

def projectiveAngle (ξ:E):ℝ :=
  if (frequencyComplex ξ).arg<0 then (frequencyComplex ξ).arg+Real.pi
  else if (frequencyComplex ξ).arg=Real.pi then 0 else (frequencyComplex ξ).arg
def projectiveSign (ξ:E):ℝ :=
  if (frequencyComplex ξ).arg<0∨ (frequencyComplex ξ).arg=Real.pi then -1 else 1
lemma frequencyComplex_measurable:Measurable (frequencyComplex:E→ℂ):=by
  have h:frequencyComplex=(fun ξ:E=>(ξ 0:ℂ)+(ξ 1:ℂ)*Complex.I):=by
    funext ξ
    apply Complex.ext <;> simp [frequencyComplex]
  rw [h]
  exact (show Continuous (fun ξ:E=>(ξ 0:ℂ)+(ξ 1:ℂ)*Complex.I) from by fun_prop).measurable
lemma projectiveAngle_measurable:Measurable projectiveAngle:=by
  have h:Measurable (fun ξ:E=>(frequencyComplex ξ).arg):=Complex.measurable_arg.comp frequencyComplex_measurable
  unfold projectiveAngle
  exact Measurable.ite (measurableSet_lt h measurable_const) (h.add measurable_const)
    (Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const h)
lemma projectiveAngle_bounds (ξ:E):0≤projectiveAngle ξ∧projectiveAngle ξ<Real.pi:=by
  unfold projectiveAngle
  have hmin:=Complex.neg_pi_lt_arg (frequencyComplex ξ)
  have hmax:=Complex.arg_le_pi (frequencyComplex ξ)
  split
  · constructor<;>linarith
  · split
    · exact ⟨le_rfl,Real.pi_pos⟩
    · rename_i hneg hne
      exact ⟨le_of_not_gt hneg,lt_of_le_of_ne hmax hne⟩
lemma projectiveSign_abs (ξ:E):|projectiveSign ξ|=1:=by unfold projectiveSign;split<;>norm_num
lemma projective_coordinates (ξ:E):
    ξ 0=‖ξ‖*projectiveSign ξ*Real.cos (projectiveAngle ξ) ∧
    ξ 1=‖ξ‖*projectiveSign ξ*Real.sin (projectiveAngle ξ):=by
  have h0:=Complex.norm_mul_cos_arg (frequencyComplex ξ)
  have h1:=Complex.norm_mul_sin_arg (frequencyComplex ξ)
  rw [frequencyComplex_norm] at h0 h1
  change ‖ξ‖*Real.cos (frequencyComplex ξ).arg=ξ 0 at h0
  change ‖ξ‖*Real.sin (frequencyComplex ξ).arg=ξ 1 at h1
  by_cases h:(frequencyComplex ξ).arg<0
  · simp [projectiveAngle,projectiveSign,h,Real.cos_add_pi,Real.sin_add_pi]
    exact ⟨by linarith,by linarith⟩
  · by_cases he:(frequencyComplex ξ).arg=Real.pi
    · simp [projectiveAngle,projectiveSign,h,he,Real.pi_pos.not_lt,Real.cos_zero,Real.sin_zero]
      rw [he,Real.cos_pi] at h0
      rw [he,Real.sin_pi] at h1
      exact ⟨by linarith,by linarith⟩
    · simp [projectiveAngle,projectiveSign,h,he,h0,h1]
lemma projective_det (ξ η:E):
    |determinantPair ξ η|=
      ‖ξ‖*‖η‖*|Real.sin (projectiveAngle η-projectiveAngle ξ)|:=by
  obtain ⟨hx0,hx1⟩:=projective_coordinates ξ
  obtain ⟨hy0,hy1⟩:=projective_coordinates η
  unfold determinantPair
  rw [hx0,hx1,hy0,hy1]
  have E:‖ξ‖*projectiveSign ξ*Real.cos (projectiveAngle ξ)*
     (‖η‖*projectiveSign η*Real.sin (projectiveAngle η))-
     ‖ξ‖*projectiveSign ξ*Real.sin (projectiveAngle ξ)*
       (‖η‖*projectiveSign η*Real.cos (projectiveAngle η))=
    ‖ξ‖*‖η‖*projectiveSign ξ*projectiveSign η*
      Real.sin (projectiveAngle η-projectiveAngle ξ):=by rw [Real.sin_sub];ring
  rw [E]
  simp only [abs_mul,abs_of_nonneg (norm_nonneg _),projectiveSign_abs,mul_one]
lemma projective_tac (θ:ℝ)(ξ:E):
    |tac θ ξ|=‖ξ‖*|Real.sin (projectiveAngle ξ-θ)|:=by
  obtain ⟨h0,h1⟩:=projective_coordinates ξ
  unfold tac
  rw [h0,h1]
  have H:-(‖ξ‖*projectiveSign ξ*Real.cos (projectiveAngle ξ))*Real.sin θ+
      (‖ξ‖*projectiveSign ξ*Real.sin (projectiveAngle ξ))*Real.cos θ=
      ‖ξ‖*projectiveSign ξ*Real.sin (projectiveAngle ξ-θ):=by rw [Real.sin_sub];ring
  rw [H]
  simp only [abs_mul,abs_of_nonneg (norm_nonneg _),projectiveSign_abs,mul_one]

def projectiveDistance (a b:ℝ):ℝ:=min |a-b| (Real.pi-|a-b|)
lemma projectiveDistance_nonneg {a b:ℝ}(ha:0≤a∧a≤Real.pi)(hb:0≤b∧b≤Real.pi):
    0≤projectiveDistance a b:=by
  unfold projectiveDistance
  apply le_min (abs_nonneg _)
  apply sub_nonneg.mpr
  exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
lemma projectiveDistance_le_half (a b:ℝ):projectiveDistance a b≤Real.pi/2:=by
  unfold projectiveDistance
  rcases le_total |a-b| (Real.pi/2) with h|h
  · exact (min_le_left ..).trans h
  · exact (min_le_right ..).trans (by linarith)
lemma abs_sin_projectiveDistance {a b:ℝ}(ha:0≤a∧a≤Real.pi)(hb:0≤b∧b≤Real.pi):
    |Real.sin (a-b)|=Real.sin (projectiveDistance a b):=by
  have hπ:|a-b|≤Real.pi:=abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have hs: |Real.sin (a-b)|=Real.sin |a-b|:=by
    rcases le_total 0 (a-b) with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by rwa [abs_of_nonneg h] at hπ))]
    · rw [abs_of_nonpos h,Real.sin_neg,abs_of_nonpos]
      exact Real.sin_nonpos_of_nonnpos_of_neg_pi_le h (by rw [abs_of_nonpos h] at hπ;linarith)
  rw [hs]
  unfold projectiveDistance
  rcases le_total |a-b| (Real.pi-|a-b|) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,Real.sin_pi_sub]
lemma projective_sin_upper {a b:ℝ}(ha:0≤a∧a≤Real.pi)(hb:0≤b∧b≤Real.pi):
    |Real.sin (a-b)|≤projectiveDistance a b:=by
  rw [abs_sin_projectiveDistance ha hb]
  exact Real.sin_le (projectiveDistance_nonneg ha hb)
lemma projective_sin_lower {a b:ℝ}(ha:0≤a∧a≤Real.pi)(hb:0≤b∧b≤Real.pi):
    2/Real.pi*projectiveDistance a b≤|Real.sin (a-b)|:=by
  rw [abs_sin_projectiveDistance ha hb]
  exact Real.mul_le_sin (projectiveDistance_nonneg ha hb) (projectiveDistance_le_half a b)

def angularScale (h:ℕ):ℝ:=((2:ℝ)^h)⁻¹
def angularRank (h:ℕ)(ξ:E):ℕ:=⌊projectiveAngle ξ/(Real.pi*angularScale h)⌋₊
def angularSector (h i:ℕ):Set E:={ξ|angularRank h ξ=i}
def angularCenter (h i:ℕ):ℝ:=Real.pi*angularScale h*((i:ℝ)+1/2)
lemma angularScale_pos (h:ℕ):0<angularScale h:=by unfold angularScale;positivity
lemma angularRank_measurable (h:ℕ):Measurable (angularRank h):=
  Nat.measurable_floor.comp (projectiveAngle_measurable.div_const _)
lemma angularRank_lt (h:ℕ)(ξ:E):angularRank h ξ<2^h:=by
  have hπ:0<Real.pi*angularScale h:=mul_pos Real.pi_pos (angularScale_pos h)
  apply (Nat.floor_lt (div_nonneg (projectiveAngle_bounds ξ).1 hπ.le)).mpr
  rw [div_lt_iff₀ hπ]
  push_cast
  have hh:(2:ℝ)^h*(Real.pi*angularScale h)=Real.pi:=by unfold angularScale;field_simp [show (2:ℝ)^h≠0 by positivity]
  rw [hh];exact (projectiveAngle_bounds ξ).2
lemma angularSector_measurable (h i:ℕ):MeasurableSet (angularSector h i):=
  (measurableSet_singleton i).preimage (angularRank_measurable h)
lemma angularSector_pairwise (h:ℕ):Pairwise (Disjoint on angularSector h):=
  fun i j hn=>Set.disjoint_left.mpr (fun ξ hi hj=>hn (hi.symm.trans hj))
lemma angularSector_bounds {h i:ℕ}{ξ:E}(hx:ξ∈angularSector h i):
    (i:ℝ)*(Real.pi*angularScale h)≤projectiveAngle ξ∧
      projectiveAngle ξ<((i:ℝ)+1)*(Real.pi*angularScale h):=by
  have hp:0<Real.pi*angularScale h:=mul_pos Real.pi_pos (angularScale_pos h)
  change angularRank h ξ=i at hx
  unfold angularRank at hx
  have H:=Nat.floor_eq_iff (div_nonneg (projectiveAngle_bounds ξ).1 hp.le) |>.mp hx
  exact ⟨ (le_div_iff₀ hp).mp H.1,(div_lt_iff₀ hp).mp H.2⟩

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AngularPairs -/

namespace PlanarFourier
open MeasureTheory Set Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Projective cyclic distance in the exact dyadic angular index set. -/
-- Parenthesized nat subtraction is important: use the two one-sided gaps.
def rankGap (i k:ℕ):ℕ:=(i-k)+(k-i)
def circleGap (N i k:ℕ):ℕ:=min (rankGap i k) (N-rankGap i k)
def angularNear (h i k:ℕ):Prop:=circleGap (2^h) i k≤1

lemma rankGap_comm (i k:ℕ):rankGap i k=rankGap k i:=by unfold rankGap;omega
lemma rankGap_lt {N i k:ℕ}(hi:i<N)(hk:k<N):rankGap i k<N:=by
  unfold rankGap;omega
lemma circleGap_comm (N i k:ℕ):circleGap N i k=circleGap N k i:=by simp only [circleGap,rankGap_comm]

lemma rankGap_children_le (i k:ℕ):rankGap i k≤2*rankGap (i/2) (k/2)+1:=by
  unfold rankGap;omega
lemma rankGap_children_ge (i k:ℕ):2*rankGap (i/2) (k/2)≤rankGap i k+1:=by
  unfold rankGap;omega

lemma circleGap_children_le {N i k:ℕ}(hi:i<2*N)(hk:k<2*N):
    circleGap (2*N) i k≤2*circleGap N (i/2) (k/2)+1:=by
  unfold circleGap
  have h0:=rankGap_children_le i k
  have h1:=rankGap_children_ge i k
  have h2:=rankGap_lt (show i/2<N by omega) (show k/2<N by omega)
  have h3:=rankGap_lt hi hk
  rcases le_total (rankGap (i/2) (k/2)) (N-rankGap (i/2) (k/2)) with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans h0
  · rw [min_eq_right h]
    refine (min_le_right ..).trans ?_
    omega

lemma angularNear_zero {i k:ℕ}(hi:i<2^0)(hk:k<2^0):angularNear 0 i k:=by
  norm_num at hi hk
  have hi':i=0:=by omega
  have hk':k=0:=by omega
  simp [angularNear,circleGap,rankGap,hi',hk']

lemma firstSeparated_gap {h i k:ℕ}(hi:i<2^(h+1))(hk:k<2^(h+1))
    (hprev:angularNear h (i/2) (k/2))(hnow:¬angularNear (h+1) i k):
    2≤circleGap (2^(h+1)) i k ∧ circleGap (2^(h+1)) i k≤3:=by
  have H:circleGap (2^(h+1)) i k≤2*circleGap (2^h) (i/2) (k/2)+1:=by
    rw [pow_succ,Nat.mul_comm (2^h) 2] at hi hk ⊢
    exact circleGap_children_le hi hk
  unfold angularNear at hprev hnow
  omega

lemma angularScale_succ (h:ℕ):angularScale (h+1)=angularScale h/2:=by
  unfold angularScale
  rw [pow_succ,mul_inv]
  ring
lemma angularScale_eq (h:ℕ):(2:ℝ)^h*angularScale h=1:=by
  unfold angularScale
  exact mul_inv_cancel₀ (by positivity)

lemma angular_floor_parent (h:ℕ)(x:E):angularRank (h+1) x/2=angularRank h x:=by
  have ha:=angularSector_bounds (show x∈angularSector (h+1) (angularRank (h+1) x) from rfl)
  let k:=angularRank (h+1) x
  let p:=k/2
  have Hk:k=2*p+k%2:=by dsimp [p];omega
  have hrem:k%2<2:=by omega
  have hS:0<Real.pi*angularScale h:=mul_pos Real.pi_pos (angularScale_pos h)
  have Hlo:(p:ℝ)*(Real.pi*angularScale h)≤projectiveAngle x:=by
    rw [angularScale_succ] at ha
    have H:(2:ℝ)*(p:ℝ)≤ (k:ℝ):=by exact_mod_cast (show 2*p≤k by omega)
    refine le_trans ?_ ha.1
    nlinarith [mul_le_mul_of_nonneg_right H hS.le]
  have Hhi:projectiveAngle x<((p:ℝ)+1)*(Real.pi*angularScale h):=by
    rw [angularScale_succ] at ha
    have H:(k:ℝ)+1≤2*((p:ℝ)+1):=by exact_mod_cast (show k+1≤2*(p+1) by omega)
    refine ha.2.trans_le ?_
    nlinarith [mul_le_mul_of_nonneg_right H hS.le]
  have H:angularRank h x=p:=by
    unfold angularRank
    apply (Nat.floor_eq_iff (div_nonneg (projectiveAngle_bounds x).1 hS.le)).mpr
    exact ⟨ (le_div_iff₀ hS).mpr Hlo,(div_lt_iff₀ hS).mpr Hhi⟩
  exact H.symm

/-- Quantitative projective angular interval distance. Closed endpoint
intervals are intentional, so the later Minkowski support is compact. -/
lemma circle_interval_distance {N i k:ℕ}{s a b:ℝ}(hs:0<s)
    (hN:(N:ℝ)*s=Real.pi)(hi:i<N)(hk:k<N)
    (ha:(i:ℝ)*s≤a∧a≤((i:ℝ)+1)*s)
    (hb:(k:ℝ)*s≤b∧b≤((k:ℝ)+1)*s):
    ((circleGap N i k:ℝ)-1)*s≤projectiveDistance a b ∧
        projectiveDistance a b≤((circleGap N i k:ℝ)+1)*s:=by
  have hgap:(rankGap i k:ℝ)=|(i:ℝ)-(k:ℝ)|:=by
    unfold rankGap
    rcases le_total i k with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))];ring
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  have hg:((rankGap i k:ℝ)-1)*s≤|a-b|∧|a-b|≤((rankGap i k:ℝ)+1)*s:=by
    rw [hgap] -- expand index-center comparison using triangle bounds
    have H:|a-b-((i:ℝ)-(k:ℝ))*s|≤s:=abs_le.mpr ⟨by nlinarith [ha.1,ha.2,hb.1,hb.2],
      by nlinarith [ha.1,ha.2,hb.1,hb.2]⟩
    have H1:|a-b|≤|a-b-((i:ℝ)-(k:ℝ))*s|+|((i:ℝ)-(k:ℝ))*s|:=by
      simpa only [sub_zero] using (abs_sub_le (a-b) (((i:ℝ)-(k:ℝ))*s) 0)
    have H2:|((i:ℝ)-(k:ℝ))*s|≤|((i:ℝ)-(k:ℝ))*s-(a-b)|+|a-b|:=by
      simpa only [sub_zero] using (abs_sub_le (((i:ℝ)-(k:ℝ))*s) (a-b) 0)
    rw [abs_sub_comm (((i:ℝ)-(k:ℝ))*s) (a-b)] at H2
    simp only [abs_mul,abs_of_pos hs] at H1 H2
    constructor <;> nlinarith
  have hgc:(circleGap N i k:ℝ)=min (rankGap i k:ℝ) ((N:ℝ)-(rankGap i k:ℝ)):=by
    unfold circleGap
    rw [Nat.cast_min,Nat.cast_sub (rankGap_lt hi hk).le]
  rw [hgc]
  rcases le_total (rankGap i k:ℝ) ((N:ℝ)-(rankGap i k:ℝ)) with h|h
  · rw [min_eq_left h,projectiveDistance]
    constructor
    · apply le_min hg.1
      nlinarith [hg.2,mul_le_mul_of_nonneg_right h hs.le]
    · exact (min_le_left ..).trans hg.2
  · rw [min_eq_right h,projectiveDistance]
    constructor
    · apply le_min
      · linarith [hg.1,mul_le_mul_of_nonneg_right h hs.le]
      · linarith [hg.2]
    · refine (min_le_right ..).trans ?_
      linarith [hg.1]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AngularTree -/

namespace PlanarFourier
open Finset Set
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma near_child_parent {h i k:ℕ}(hi:i<2^(h+1))(hk:k<2^(h+1))
    (hc:angularNear (h+1) i k):angularNear h (i/2) (k/2):=by
  let N:=2^h
  have hi':i<2*N:=by simpa [N,pow_succ,Nat.mul_comm] using hi
  have hk':k<2*N:=by simpa [N,pow_succ,Nat.mul_comm] using hk
  have hG:=rankGap_children_ge i k
  have hH:=rankGap_children_le i k
  have hn:rankGap (i/2) (k/2)<N:=rankGap_lt (by omega) (by omega)
  have hn':rankGap i k<2*N:=rankGap_lt hi' hk'
  change min (rankGap i k) (2^(h+1)-rankGap i k)≤1 at hc
  rw [pow_succ,Nat.mul_comm (2^h) 2] at hc
  change min (rankGap (i/2) (k/2)) (N-rankGap (i/2) (k/2))≤1
  rcases min_le_iff.mp hc with h|h
  · exact min_le_iff.mpr (Or.inl (by omega))
  · exact min_le_iff.mpr (Or.inr (by omega))

def firstSeparated (h i k:ℕ):Prop:=angularNear h (i/2) (k/2)∧¬angularNear (h+1) i k

def angularChildren (h:ℕ):Fin (2^h)×Fin 2 ≃ Fin (2^(h+1)) where
  toFun p:=⟨2*p.1.val+p.2.val,by rw [pow_succ,Nat.mul_comm];omega⟩
  invFun p:=⟨⟨p.val/2,(Nat.div_lt_iff_lt_mul (by decide:0<2)).mpr (by simpa only [pow_succ] using p.isLt)⟩,⟨p.val%2,by omega⟩⟩
  left_inv p:=by
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  right_inv p:=by apply Fin.ext;simp;omega

def childParent {h:ℕ}(i:Fin (2^(h+1))):Fin (2^h):=(angularChildren h).symm i |>.1
lemma childParent_val {h:ℕ}(i:Fin (2^(h+1))):(childParent i).val=i.val/2:=rfl
lemma angularChildren_parent (h:ℕ)(i:Fin (2^h))(b:Fin 2):
    childParent ((angularChildren h) (i,b))=i:=by
  simp [childParent]

lemma angularNear_symm (h i k:ℕ):angularNear h i k↔angularNear h k i:=by
  unfold angularNear;rw [circleGap_comm]
lemma firstSeparated_symm (h i k:ℕ):firstSeparated h i k↔firstSeparated h k i:=by
  unfold firstSeparated;rw [angularNear_symm h (i/2) (k/2),angularNear_symm (h+1) i k]

/-- A fixed absolute degree bound for each scale, including wrap-around.
The harmless constant 8 instead of the sharp 4 makes degenerate low
cardinalities and endpoint labels uniform. -/
lemma firstSeparated_degree (h:ℕ)(i:Fin (2^(h+1))):
    (Finset.univ.filter (fun k:Fin (2^(h+1))=>firstSeparated h i.val k.val)).card≤8:=by
  let N:=2^(h+1)
  let A:Finset (Fin N):=Finset.univ.filter (fun k=>firstSeparated h i.val k.val)
  let L:List ℕ:=[i.val+2,i.val-2,i.val+3,i.val-3,i.val+(N-2),i.val-(N-2),i.val+(N-3),i.val-(N-3)]
  have hsub:A.image Fin.val⊆L.toFinset:=by
    intro v hv
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hv
    have hsep: firstSeparated h i.val k.val:=(Finset.mem_filter.mp hk).2
    have H:=firstSeparated_gap i.isLt k.isLt hsep.1 hsep.2
    have hG:=rankGap_lt i.isLt k.isLt
    change 2 ≤ min (rankGap i.val k.val) (N-rankGap i.val k.val) ∧
      min (rankGap i.val k.val) (N-rankGap i.val k.val) ≤ 3 at H
    have hl:2≤rankGap i.val k.val∧2≤N-rankGap i.val k.val:=le_min_iff.mp H.1
    have hu:rankGap i.val k.val≤3∨N-rankGap i.val k.val≤3:=min_le_iff.mp H.2
    have hcases:rankGap i.val k.val=2∨rankGap i.val k.val=3∨rankGap i.val k.val=N-2∨rankGap i.val k.val=N-3:=by omega
    rcases hcases with H|H|H|H <;>
      simp [L,List.mem_toFinset] <;> unfold rankGap at H <;> omega
  calc
    _=A.card:=rfl
    _=(A.image Fin.val).card:=(Finset.card_image_of_injective A Fin.val_injective).symm
    _≤L.toFinset.card:=Finset.card_le_card hsub
    _≤L.length:=List.toFinset_card_le _
    _=8:=rfl

lemma angularNear_degree (h:ℕ)(i:Fin (2^h)):
    (Finset.univ.filter (fun k:Fin (2^h)=>angularNear h i.val k.val)).card≤5:=by
  let N:=2^h
  let A:Finset (Fin N):=Finset.univ.filter (fun k=>angularNear h i.val k.val)
  let L:List ℕ:=[i.val,i.val+1,i.val-1,i.val+(N-1),i.val-(N-1)]
  have hsub:A.image Fin.val⊆L.toFinset:=by
    intro v hv
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hv
    have H:angularNear h i.val k.val:=(Finset.mem_filter.mp hk).2
    have hG:=rankGap_lt i.isLt k.isLt
    change min (rankGap i.val k.val) (N-rankGap i.val k.val)≤1 at H
    rcases min_le_iff.mp H with h|h
    · simp [L,List.mem_toFinset];unfold rankGap at h;omega
    · simp [L,List.mem_toFinset];unfold rankGap at hG h;omega
  calc
    _=A.card:=rfl
    _=(A.image Fin.val).card:=(Finset.card_image_of_injective A Fin.val_injective).symm
    _≤L.toFinset.card:=Finset.card_le_card hsub
    _≤L.length:=List.toFinset_card_le _
    _=5:=rfl

lemma symmetric_pair_charge {ι:Type*}[Fintype ι](R:ι→ι→Prop)[DecidableRel R]
    (hR:∀i j,R i j↔R j i)(C:ℕ)(hC:∀i,(Finset.univ.filter (R i)).card≤C)(a:ι→ℝ≥0∞):
    (∑i:ι,∑j:ι,if R i j then a i+a j else 0)≤ (2*(C:ℝ≥0∞))*∑i:ι,a i:=by
  have H:(∑i:ι,∑j:ι,if R i j then a i+a j else 0)=
      (∑i:ι,∑j:ι,if R i j then a i else 0)+(∑i:ι,∑j:ι,if R i j then a j else 0):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:R i j <;> simp [h]
  have hsum:(∑i:ι,∑j:ι,if R i j then a j else 0)=(∑i:ι,∑j:ι,if R i j then a i else 0):=by
    rw [Finset.sum_comm]
    simp_rw [hR]
  have Hbound:(∑i:ι,∑j:ι,if R i j then a i else 0)≤ (C:ℝ≥0∞)*∑i:ι,a i:=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_right' (Nat.cast_le.mpr (hC i)) _
  rw [H,hsum,two_mul,add_mul]
  exact add_le_add Hbound Hbound

def neighborProducts {h:ℕ}(U:Fin (2^h)→ℂ):ℂ:=
  ∑i:Fin (2^h),∑k:Fin (2^h),if angularNear h i.val k.val then U i*star (U k) else 0
def separatedProducts (h:ℕ)(U:Fin (2^(h+1))→ℂ):ℂ:=
  ∑i:Fin (2^(h+1)),∑k:Fin (2^(h+1)),if firstSeparated h i.val k.val then U i*star (U k) else 0

/-- Exact first-separation telescoping at one refinement. -/
lemma neighbor_refine (h:ℕ)(U:Fin (2^(h+1))→ℂ):
    neighborProducts (fun i:Fin (2^h)=>∑b:Fin 2,U ((angularChildren h) (i,b)))=
      separatedProducts h U+neighborProducts U:=by
  have he:(∑i:Fin (2^h),∑j:Fin (2^h),if angularNear h i.val j.val then
      (∑b:Fin 2,U ((angularChildren h) (i,b)))*star (∑b:Fin 2,U ((angularChildren h) (j,b))) else 0)=
      ∑p:Fin (2^h)×Fin 2,∑q:Fin (2^h)×Fin 2,
        if angularNear h p.1.val q.1.val then U ((angularChildren h) p)*star (U ((angularChildren h) q)) else 0:=by
    rw [show (∑p:Fin (2^h)×Fin 2,∑q:Fin (2^h)×Fin 2,
        if angularNear h p.1.val q.1.val then U ((angularChildren h) p)*star (U ((angularChildren h) q)) else 0)=
        ∑i:Fin (2^h),∑b:Fin 2,∑j:Fin (2^h),∑c:Fin 2,
          if angularNear h i.val j.val then U ((angularChildren h) (i,b))*star (U ((angularChildren h) (j,c))) else 0
          from by simp only [Fintype.sum_prod_type]]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hN:angularNear h i.val j.val
    · simp only [hN,if_true,star_sum,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    · simp [hN]
  have he2:(∑p:Fin (2^h)×Fin 2,∑q:Fin (2^h)×Fin 2,
      if angularNear h p.1.val q.1.val then U ((angularChildren h) p)*star (U ((angularChildren h) q)) else 0)=
      ∑i:Fin (2^(h+1)),∑j:Fin (2^(h+1)),
        if angularNear h (i.val/2) (j.val/2) then U i*star (U j) else 0:=by
    apply Fintype.sum_equiv (angularChildren h)
    intro p
    apply Fintype.sum_equiv (angularChildren h)
    intro q
    have hp:((angularChildren h) p).val/2=p.1.val:=by
      change (2*p.1.val+p.2.val)/2=p.1.val
      have H:=p.2.isLt
      omega
    have hq:((angularChildren h) q).val/2=q.1.val:=by
      change (2*q.1.val+q.2.val)/2=q.1.val
      have H:=q.2.isLt
      omega
    rw [hp,hq]
  unfold neighborProducts separatedProducts
  rw [he,he2,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp:angularNear h (i.val/2) (j.val/2)
  · by_cases hn:angularNear (h+1) i.val j.val <;> simp [firstSeparated,hp,hn]
  · have hn:¬angularNear (h+1) i.val j.val:=fun hh=>hp (near_child_parent i.isLt j.isLt hh)
    simp [firstSeparated,hp,hn]

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.plane_norm_sq
#print axioms PlanarFourier.dot_coordinates
#print axioms PlanarFourier.determinantPair_cauchy
#print axioms PlanarFourier.determinantPair_add
#print axioms PlanarFourier.determinantPair_sub_self
#print axioms PlanarFourier.determinantPair_same
#print axioms PlanarFourier.determinantPair_zero
#print axioms PlanarFourier.rotated_squared_norm
#print axioms PlanarFourier.rotated_dot
#print axioms PlanarFourier.coord_abs_le_norm
#print axioms PlanarFourier.tac_abs_le_norm
#print axioms PlanarFourier.rotated_coord_add
#print axioms PlanarFourier.rotated_tac_add
#print axioms PlanarFourier.rotated_coord_sub
#print axioms PlanarFourier.rotated_tac_sub
#print axioms PlanarFourier.rotated_det
#print axioms PlanarFourier.rotationLinear_coords
#print axioms PlanarFourier.rotationLinear_det
#print axioms PlanarFourier.rotationLinear_measure_preserving
#print axioms PlanarFourier.rotationPair_preserving
#print axioms PlanarFourier.frequencyComplex_norm
#print axioms PlanarFourier.rotate_to_first_axis
#print axioms PlanarFourier.rotated_overlap_measure
#print axioms PlanarFourier.frequencyComplex_measurable
#print axioms PlanarFourier.projectiveAngle_measurable
#print axioms PlanarFourier.projectiveAngle_bounds
#print axioms PlanarFourier.projectiveSign_abs
#print axioms PlanarFourier.projective_coordinates
#print axioms PlanarFourier.projective_det
#print axioms PlanarFourier.projective_tac
#print axioms PlanarFourier.projectiveDistance_nonneg
#print axioms PlanarFourier.projectiveDistance_le_half
#print axioms PlanarFourier.abs_sin_projectiveDistance
#print axioms PlanarFourier.projective_sin_upper
#print axioms PlanarFourier.projective_sin_lower
#print axioms PlanarFourier.angularScale_pos
#print axioms PlanarFourier.angularRank_measurable
#print axioms PlanarFourier.angularRank_lt
#print axioms PlanarFourier.angularSector_measurable
#print axioms PlanarFourier.angularSector_pairwise
#print axioms PlanarFourier.angularSector_bounds
#print axioms PlanarFourier.rankGap_comm
#print axioms PlanarFourier.rankGap_lt
#print axioms PlanarFourier.circleGap_comm
#print axioms PlanarFourier.rankGap_children_le
#print axioms PlanarFourier.rankGap_children_ge
#print axioms PlanarFourier.circleGap_children_le
#print axioms PlanarFourier.angularNear_zero
#print axioms PlanarFourier.firstSeparated_gap
#print axioms PlanarFourier.angularScale_succ
#print axioms PlanarFourier.angularScale_eq
#print axioms PlanarFourier.angular_floor_parent
#print axioms PlanarFourier.circle_interval_distance
#print axioms PlanarFourier.near_child_parent
#print axioms PlanarFourier.childParent_val
#print axioms PlanarFourier.angularChildren_parent
#print axioms PlanarFourier.angularNear_symm
#print axioms PlanarFourier.firstSeparated_symm
#print axioms PlanarFourier.firstSeparated_degree
#print axioms PlanarFourier.angularNear_degree
#print axioms PlanarFourier.symmetric_pair_charge
#print axioms PlanarFourier.neighbor_refine
