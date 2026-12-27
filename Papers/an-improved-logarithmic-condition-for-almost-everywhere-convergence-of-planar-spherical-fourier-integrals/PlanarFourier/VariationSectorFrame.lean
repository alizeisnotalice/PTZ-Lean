import PlanarFourier.VariationStatement
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxHeartbeats 2000000

/- Exact recovered source body: PlanarFourier.VariationAlgebra -/
namespace PlanarFourier
open Set MeasureTheory Filter Complex
open scoped ENNReal Classical Topology BigOperators
noncomputable section

/-- Actual two-tail list induction, including both previous lists. -/
@[elab_as_elim] theorem listTwoStepInduction {α:Type*} {motive:List α→Prop}
    (empty:motive []) (singleton:∀u,motive [u])
    (cons_cons:∀u v rest,motive rest→motive (v::rest)→motive (u::v::rest))
    (l:List α):motive l:=by
  cases l with
  | nil=>exact empty
  | cons u rest=>
    cases rest with
    | nil=>exact singleton u
    | cons v rest=>
      exact cons_cons u v rest (listTwoStepInduction empty singleton cons_cons rest)
        (listTwoStepInduction empty singleton cons_cons (v::rest))
termination_by l.length

lemma measurable_nonnegative_rpow {X:Type*}[MeasurableSpace X]{f:X→ℝ}
    (hf:Measurable f)(hn:∀x,0≤f x)(q:ℝ):Measurable (fun x=>f x^q):=by
  have he:(fun x=>f x^q)=fun x=>if f x=0 then (0:ℝ)^q else Real.exp (Real.log (f x)*q):=by
    funext x
    by_cases hz:f x=0
    · simp [hz]
    · simp [hz,Real.rpow_def_of_pos (lt_of_le_of_ne (hn x) (Ne.symm hz))]
  rw [he]
  exact Measurable.ite (hf (measurableSet_singleton (0:ℝ))) measurable_const
    (Real.measurable_exp.comp ((Real.measurable_log.comp hf).mul_const q))

lemma jumpMass_measurable {α X:Type*}[MeasurableSpace X]
    (r:ℝ)(F:α→X→ℂ)(hm:∀ u,Measurable (F u))(l:List α):
    Measurable (fun x=>jumpMass r (fun u=>F u x) l):=by
  induction l using listTwoStepInduction with
  | empty=>exact measurable_const
  | singleton u=>exact measurable_const
  | cons_cons u v rest ih₁ ih₂=>
    simp only [jumpMass]
    exact (ENNReal.measurable_ofReal.comp (measurable_nonnegative_rpow ((hm v).sub (hm u)).norm (fun _=>norm_nonneg _) r)).add ih₂

lemma initialJumpMass_measurable {α X:Type*}[MeasurableSpace X]
    (r:ℝ)(F:α→X→ℂ)(hm:∀ u,Measurable (F u))(l:List α):
    Measurable (fun x=>initialJumpMass r (fun u=>F u x) l):=by
  cases l with
  | nil=>exact measurable_const
  | cons u rest=>
    exact (ENNReal.measurable_ofReal.comp (measurable_nonnegative_rpow (hm u).norm (fun _=>norm_nonneg _) r)).add
      (jumpMass_measurable r F hm _)

instance orderedSubsequence_countable (D:Finset ℝ):Countable (OrderedSubsequence D):=
  inferInstance

lemma finiteVariationSq_measurable {X:Type*}[MeasurableSpace X]
    (D:Finset ℝ)(r:ℝ)(F:ℝ→X→ℂ)(hm:∀ u,Measurable (F u)):
    Measurable (fun x=>finiteVariationSq D r (fun u=>F u x)):=by
  unfold finiteVariationSq
  exact Measurable.iSup (fun l=>ENNReal.continuous_rpow_const.measurable.comp (jumpMass_measurable r (fun (u:{x // x∈D})=>F u.1) (fun u=>hm u.1) l.1))
lemma finiteVariation0Sq_measurable {X:Type*}[MeasurableSpace X]
    (D:Finset ℝ)(r:ℝ)(F:ℝ→X→ℂ)(hm:∀ u,Measurable (F u)):
    Measurable (fun x=>finiteVariation0Sq D r (fun u=>F u x)):=by
  unfold finiteVariation0Sq
  exact Measurable.iSup (fun l=>ENNReal.continuous_rpow_const.measurable.comp (initialJumpMass_measurable r (fun (u:{x // x∈D})=>F u.1) (fun u=>hm u.1) l.1))

lemma jumpMass_sub_const {α:Type*}(r:ℝ)(F:α→ℂ)(c:ℂ)(l:List α):
    jumpMass r (fun u=>F u-c) l=jumpMass r F l:=by
  induction l using listTwoStepInduction with
  | empty=>rfl
  | singleton u=>rfl
  | cons_cons u v rest ih₁ ih₂=>
    simp only [jumpMass]
    rw [ih₂]
    congr 3
    ring

lemma jumpMass_map {α β:Type*}(r:ℝ)(F:β→ℂ)(f:α→β)(l:List α):
    jumpMass r F (l.map f)=jumpMass r (F∘f) l:=by
  induction l using listTwoStepInduction with
  | empty=>rfl
  | singleton u=>rfl
  | cons_cons u v rest ih₁ ih₂=>
    change ENNReal.ofReal (‖F (f v)-F (f u)‖^r)+jumpMass r F ((v::rest).map f)=
      ENNReal.ofReal (‖F (f v)-F (f u)‖^r)+jumpMass r (F∘f) (v::rest)
    rw [ih₂]

/-- Prepending the exact lower cutoff proves the initial-jump
version even if the approximating Schwartz function has a nonzero
value at that cutoff: subtract its value, not its frequency tail. -/
theorem initialVariation_le_prepended (D:Finset ℝ)(r:ℝ)(a:ℝ)(F:ℝ→ℂ)
    (ha:∀ u∈D,a<u):
    finiteVariation0Sq D r (fun u=>F u-F a)≤finiteVariationSq (insert a D) r F:=by
  unfold finiteVariation0Sq finiteVariationSq
  apply iSup_le
  intro l
  let f : {x:ℝ//x∈D}→{x:ℝ//x∈insert a D}:=fun u=>⟨u.1,Finset.mem_insert_of_mem u.2⟩
  let base : {x:ℝ//x∈insert a D}:=⟨a,Finset.mem_insert_self _ _⟩
  let L:List {x:ℝ//x∈insert a D}:=base::l.1.map f
  have hL:L.Pairwise (fun u v=>u.1<v.1):=by
    apply List.pairwise_cons.mpr
    constructor
    · intro v hv
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hv
      exact ha u u.2
    · rw [List.pairwise_map]
      exact l.2
  refine le_iSup_of_le ⟨L,hL⟩ ?_
  apply le_of_eq
  congr 1
  change initialJumpMass r (fun u:{x:ℝ//x∈D}=>F u.1-F a) l.1=
    jumpMass r (fun u:{x:ℝ//x∈insert a D}=>F u.1) (base::l.1.map f)
  have he(l0:List {x:ℝ//x∈D}):initialJumpMass r (fun u:{x:ℝ//x∈D}=>F u.1-F a) l0=
      jumpMass r (fun u:{x:ℝ//x∈insert a D}=>F u.1) (base::l0.map f):=by
    cases l0 with
    | nil=>rfl
    | cons u rest=>
      change ENNReal.ofReal (‖F u.1-F a‖^r)+jumpMass r (fun u:{x:ℝ//x∈D}=>F u.1-F a) (u::rest)=
        ENNReal.ofReal (‖F u.1-F a‖^r)+jumpMass r (fun u:{x:ℝ//x∈insert a D}=>F u.1) ((u::rest).map f)
      rw [jumpMass_map,jumpMass_sub_const]
      rfl
  exact he l.1

lemma norm_rpow_add_bound {r:ℝ}(hr:1≤r)(z w:ℂ):
    ENNReal.ofReal (‖z+w‖^r)≤(2:ℝ≥0∞)^(r-1)*
      (ENNReal.ofReal (‖z‖^r)+ENNReal.ofReal (‖w‖^r)):=by
  have h1:=Real.rpow_le_rpow (norm_nonneg _) (norm_add_le z w) (by linarith)
  have h:=ENNReal.ofReal_le_ofReal h1
  refine h.trans ?_
  have hr0:0≤r:=zero_le_one.trans hr
  rw [←ENNReal.ofReal_rpow_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w)) hr0,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr0,←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg w) hr0]
  exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr

lemma jumpMass_add_bound {α:Type*}{r:ℝ}(hr:1≤r)(F G:α→ℂ)(l:List α):
    jumpMass r (fun u=>F u+G u) l≤(2:ℝ≥0∞)^(r-1)*(jumpMass r F l+jumpMass r G l):=by
  induction l using listTwoStepInduction with
  | empty=>simp [jumpMass]
  | singleton u=>simp [jumpMass]
  | cons_cons u v rest ih₁ ih₂=>
    simp only [jumpMass]
    rw [show F v+G v-(F u+G u)=(F v-F u)+(G v-G u) by ring]
    exact (add_le_add (norm_rpow_add_bound hr (F v-F u) (G v-G u)) ih₂).trans_eq (by ring)

lemma initialJumpMass_add_bound {α:Type*}{r:ℝ}(hr:1≤r)(F G:α→ℂ)(l:List α):
    initialJumpMass r (fun u=>F u+G u) l≤(2:ℝ≥0∞)^(r-1)*(initialJumpMass r F l+initialJumpMass r G l):=by
  cases l with
  | nil=>simp [initialJumpMass]
  | cons u rest=>
    exact (add_le_add (norm_rpow_add_bound hr (F u) (G u)) (jumpMass_add_bound hr F G (u::rest))).trans_eq (by simp only [initialJumpMass];ring)

theorem finiteVariation0_add_bound (D:Finset ℝ){r:ℝ}(hr:2<r)(F G:ℝ→ℂ):
    finiteVariation0Sq D r (fun u=>F u+G u)≤
      ((2:ℝ≥0∞)^(r-1))^(2/r)*(finiteVariation0Sq D r F+finiteVariation0Sq D r G):=by
  unfold finiteVariation0Sq
  apply iSup_le
  intro l
  have hp:0<2/r:=by positivity
  have hp1:2/r≤1:=(div_le_one (by linarith)).mpr hr.le
  calc
    _≤((2:ℝ≥0∞)^(r-1)*(initialJumpMass r (fun u=>F u.1) l.1+
      initialJumpMass r (fun u=>G u.1) l.1))^(2/r):=
      ENNReal.rpow_le_rpow (initialJumpMass_add_bound (by linarith) _ _ _) hp.le
    _≤_:=by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      have hF:(initialJumpMass r (fun u:{x:ℝ//x∈D}=>F u.1) l.1)^(2/r)≤
          ⨆ w:OrderedSubsequence D,(initialJumpMass r (fun u=>F u.1) w.1)^(2/r):=le_iSup (fun w:OrderedSubsequence D=>(initialJumpMass r (fun u=>F u.1) w.1)^(2/r)) l
      have hG:(initialJumpMass r (fun u:{x:ℝ//x∈D}=>G u.1) l.1)^(2/r)≤
          ⨆ w:OrderedSubsequence D,(initialJumpMass r (fun u=>G u.1) w.1)^(2/r):=le_iSup (fun w:OrderedSubsequence D=>(initialJumpMass r (fun u=>G u.1) w.1)^(2/r)) l
      exact mul_le_mul_left' ((ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add hF hG)) _

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationSectorGeometry -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical RealInnerProductSpace Topology BigOperators
noncomputable section

lemma sectorCount_real_lower (j:ℕ):100*gridSide j≤(sectorCount j:ℝ):=
  Nat.le_ceil _
lemma sectorCount_pos (j:ℕ):0<sectorCount j:=by
  have h:=sectorCount_real_lower j
  have hh:0<100*gridSide j:=mul_pos (by norm_num) (gridSide_pos j)
  exact_mod_cast hh.trans_le h

def pointComplex (ξ:E):ℂ:=⟨ξ 0,ξ 1⟩

lemma pointComplex_norm (ξ:E):‖pointComplex ξ‖=‖ξ‖:=by
  have h:=plane_norm_pair (planeChart ξ)
  rw [MeasurableEquiv.symm_apply_apply,planeChart_apply] at h
  have hc:‖pointComplex ξ‖^2=(ξ 0)^2+(ξ 1)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    unfold pointComplex
    ring
  nlinarith [norm_nonneg (pointComplex ξ),norm_nonneg ξ]

lemma pointAngle_cos (ξ:E):Real.cos (pointAngle ξ)=Real.cos (Complex.arg (pointComplex ξ)):=by
  unfold pointAngle pointComplex
  dsimp only
  split_ifs
  · rfl
  · exact Real.cos_add_two_pi _
lemma pointAngle_sin (ξ:E):Real.sin (pointAngle ξ)=Real.sin (Complex.arg (pointComplex ξ)):=by
  unfold pointAngle pointComplex
  dsimp only
  split_ifs
  · rfl
  · exact Real.sin_add_two_pi _
lemma pointAngle_range (ξ:E):0≤pointAngle ξ∧pointAngle ξ<2*Real.pi:=by
  have hp:Complex.arg (⟨ξ 0,ξ 1⟩:ℂ)≤Real.pi:=Complex.arg_le_pi _
  have hn: -Real.pi<Complex.arg (⟨ξ 0,ξ 1⟩:ℂ):=Complex.neg_pi_lt_arg _
  unfold pointAngle
  dsimp only
  split_ifs with h
  · exact ⟨h,by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith [Real.pi_pos],by linarith [lt_of_not_ge h]⟩

lemma pointAngle_measurable:Measurable pointAngle:=by
  have he:pointComplex=(fun ξ:E=>(ξ 0:ℂ)+(ξ 1:ℂ)*Complex.I):=by
    funext ξ
    apply Complex.ext <;> simp [pointComplex]
  have hc:Continuous pointComplex:=by rw [he];fun_prop
  have h:Measurable (fun ξ:E=>Complex.arg (pointComplex ξ)):=Complex.measurable_arg.comp hc.measurable
  unfold pointAngle
  exact Measurable.ite (measurableSet_le measurable_const h) h (h.add_const _)

lemma sector_measurable (j:ℕ)(k:Fin (sectorCount j)):MeasurableSet (sector j k):=
  (measurableSet_le measurable_const pointAngle_measurable).inter
    (measurableSet_lt pointAngle_measurable measurable_const)

lemma sector_center_unit (j:ℕ)(k:Fin (sectorCount j)):‖centerVec j k‖=1:=by
  unfold centerVec
  rw [←sq_eq_sq₀ (norm_nonneg _) (by norm_num:0≤(1:ℝ)),plane_norm_pair]
  simpa using Real.cos_sq_add_sin_sq (centerAngle j k)

lemma inner_sector_center (j:ℕ)(k:Fin (sectorCount j))(ξ:E):
    inner ℝ ξ (centerVec j k)=‖ξ‖*Real.cos (pointAngle ξ-centerAngle j k):=by
  have hpair:=plane_inner_pair (planeChart ξ)
    (Real.cos (centerAngle j k),Real.sin (centerAngle j k))
  rw [MeasurableEquiv.symm_apply_apply,planeChart_apply] at hpair
  change inner ℝ ξ (centerVec j k)=ξ 0*Real.cos (centerAngle j k)+ξ 1*Real.sin (centerAngle j k) at hpair
  rw [hpair]
  have hc:=Complex.norm_mul_cos_arg (pointComplex ξ)
  have hs:=Complex.norm_mul_sin_arg (pointComplex ξ)
  rw [pointComplex_norm,←pointAngle_cos] at hc
  rw [pointComplex_norm,←pointAngle_sin] at hs
  simp only [Real.cos_sub,mul_add,←mul_assoc,hc,hs] <;> rfl

lemma sector_angle_gap {j:ℕ}{k:Fin (sectorCount j)}{ξ:E}(hξ:ξ∈sector j k):
    |pointAngle ξ-centerAngle j k|≤Real.pi/(sectorCount j:ℝ):=by
  have hN:0<(sectorCount j:ℝ):=by exact_mod_cast sectorCount_pos j
  change 2*Real.pi*k/(sectorCount j:ℝ)≤pointAngle ξ∧
    pointAngle ξ<2*Real.pi*((k:ℝ)+1)/(sectorCount j:ℝ) at hξ
  have hC:centerAngle j k=2*Real.pi*(k:ℝ)/(sectorCount j:ℝ)+Real.pi/(sectorCount j:ℝ):=by unfold centerAngle;ring
  have hU:2*Real.pi*((k:ℝ)+1)/(sectorCount j:ℝ)=
      2*Real.pi*(k:ℝ)/(sectorCount j:ℝ)+2*(Real.pi/(sectorCount j:ℝ)):=by ring
  rw [hU] at hξ
  rw [hC,abs_le]
  constructor<;>linarith [hξ.1,hξ.2]

/-- Literal sector tangent comparison with actual half-open angle
partition. Neither a Cartesian box approximation nor a changed
sector is used. The explicit bound is even stronger than w. -/
theorem sector_tangent_error {j:ℕ}{k:Fin (sectorCount j)}{ξ:E}
    (hξ:ξ∈annulus∩sector j k):
    0≤‖ξ‖-inner ℝ ξ (centerVec j k)∧
      ‖ξ‖-inner ℝ ξ (centerVec j k)< meshStep j:=by
  have hL:=gridSide_pos j
  have hN:0<(sectorCount j:ℝ):=by exact_mod_cast sectorCount_pos j
  let δ:=pointAngle ξ-centerAngle j k
  have hgap:=sector_angle_gap hξ.2
  have hgap':|δ|≤Real.pi/(100*gridSide j):=
    hgap.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (sectorCount_real_lower j))
  have hu:0≤1-Real.cos δ:=sub_nonneg.mpr (Real.cos_le_one _)
  have hcos:1-Real.cos δ≤δ^2/2:=by linarith [Real.one_sub_sq_div_two_le_cos (x:=δ)]
  have hnorm:‖ξ‖≤2:=hξ.1.2
  have hs:δ^2≤(Real.pi/(100*gridSide j))^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg δ) hgap' 2
  have hp:Real.pi^2<10000:=by nlinarith [Real.pi_pos,Real.pi_lt_four]
  rw [inner_sector_center]
  change 0≤‖ξ‖-‖ξ‖*Real.cos δ∧‖ξ‖-‖ξ‖*Real.cos δ< meshStep j
  have he:‖ξ‖-‖ξ‖*Real.cos δ=‖ξ‖*(1-Real.cos δ):=by ring
  rw [he]
  refine ⟨mul_nonneg (norm_nonneg _) hu,?_⟩
  calc
    _≤2*(δ^2/2):=mul_le_mul hnorm hcos hu (by norm_num)
    _≤(Real.pi/(100*gridSide j))^2:=by linarith
    _< meshStep j:=by
      rw [div_pow,mul_pow,side_square,meshStep]
      have hpow:0<(2:ℝ)^j:=by positivity
      rw [←one_div]
      apply (div_lt_div_iff₀ (by positivity) hpow).2
      nlinarith only [mul_lt_mul_of_pos_right hp hpow]

def tangentDiscrepancy (j:ℕ)(k:Fin (sectorCount j))(u:ℝ):Set E:=
  annulus∩sector j k∩{ξ|inner ℝ ξ (centerVec j k)≤1+u ∧ 1+u<‖ξ‖}

lemma tangentDiscrepancy_measurable (j:ℕ)(k:Fin (sectorCount j))(u:ℝ):
    MeasurableSet (tangentDiscrepancy j k u):=
  ((radialBand_measurable 1 2).inter (sector_measurable j k)).inter
    ((isClosed_le (show Continuous (fun ξ:E=>inner ℝ ξ (centerVec j k)) from continuous_id.inner continuous_const) continuous_const).measurableSet.inter
      (isOpen_lt continuous_const continuous_norm).measurableSet)

lemma tangentDiscrepancy_radius {j:ℕ}{k:Fin (sectorCount j)}{u:ℝ}{ξ:E}
    (hξ:ξ∈tangentDiscrepancy j k u):1+u<‖ξ‖∧‖ξ‖<1+u+meshStep j:=by
  have h:=sector_tangent_error hξ.1
  exact ⟨hξ.2.2,by linarith [h.2,hξ.2.1]⟩

lemma distinct_mesh_gap {j:ℕ}{u v:ℝ}(hu:u∈meshValues j)(hv:v∈meshValues j)(h:u<v):
    u+meshStep j≤v:=by
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hv
  have hp:=meshStep_pos j
  have hab:(a:ℝ)<b:=(mul_lt_mul_right hp).mp h
  have hn:a<b:=by exact_mod_cast hab
  have hab':a+1≤b:=by omega
  unfold mesh
  calc
    _=((a:ℝ)+1)*meshStep j:=by ring
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hab') hp.le

theorem tangentDiscrepancy_disjoint (j:ℕ)(k:Fin (sectorCount j)):
    (meshValues j:Set ℝ).PairwiseDisjoint (tangentDiscrepancy j k):=by
  intro u hu v hv hne
  apply Set.disjoint_left.mpr
  intro ξ hξu hξv
  have h1:=tangentDiscrepancy_radius hξu
  have h2:=tangentDiscrepancy_radius hξv
  rcases lt_or_gt_of_ne hne with h|h
  · linarith [distinct_mesh_gap hu hv h,h1.2,h2.1]
  · linarith [distinct_mesh_gap hv hu h,h2.2,h1.1]

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationErrorAlgebra -/
namespace PlanarFourier
open Set MeasureTheory Complex Finset
open scoped ENNReal Classical BigOperators
noncomputable section

def squareMass {α:Type*}(F:α→ℂ)(l:List α):ℝ≥0∞:=(l.map (fun u=>ENNReal.ofReal (‖F u‖^2))).sum

def jumpSquareMass {α:Type*}(F:α→ℂ):List α→ℝ≥0∞
  | []=>0
  | [_]=>0
  | u::v::l=>ENNReal.ofReal (‖F v-F u‖^2)+jumpSquareMass F (v::l)

lemma ofReal_rpow_r_to_two {r:ℝ}(hr:0<r)(z:ℂ):
    (ENNReal.ofReal (‖z‖^r))^(2/r)=ENNReal.ofReal (‖z‖^2):=by
  rw [ENNReal.ofReal_rpow_of_nonneg (x:=‖z‖^r) (p:=2/r) (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
  rw [←Real.rpow_mul (norm_nonneg _),show r*(2/r)=2 by field_simp [hr.ne'],Real.rpow_two]

lemma jumpMass_power_le_square {α:Type*}{r:ℝ}(hr:2<r)(F:α→ℂ)(l:List α):
    (jumpMass r F l)^(2/r)≤jumpSquareMass F l:=by
  have hr0:0<r:=by linarith
  have hp:0<2/r:=by positivity
  have hp1:2/r≤1:=(div_le_one hr0).mpr hr.le
  induction l using listTwoStepInduction with
  | empty=>simp [jumpMass,jumpSquareMass,ENNReal.zero_rpow_of_pos hp]
  | singleton u=>simp [jumpMass,jumpSquareMass,ENNReal.zero_rpow_of_pos hp]
  | cons_cons u v rest ih₁ ih₂=>
    simp only [jumpMass,jumpSquareMass]
    refine (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans ?_
    rw [ofReal_rpow_r_to_two hr0]
    exact add_le_add_left ih₂ _

lemma jumpSquareMass_head_bound {α:Type*}(F:α→ℂ)(u:α)(l:List α):
    jumpSquareMass F (u::l)≤2*ENNReal.ofReal (‖F u‖^2)+4*squareMass F l:=by
  induction l generalizing u with
  | nil=>simp [jumpSquareMass,squareMass]
  | cons v rest ih=>
    have hnorm:‖F v-F u‖^2≤2*(‖F v‖^2+‖F u‖^2):=by
      have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F v) (F u)) 2
      exact h.trans (by nlinarith [sq_nonneg (‖F v‖-‖F u‖)])
    have h:=ENNReal.ofReal_le_ofReal hnorm
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
    simp only [jumpSquareMass,squareMass,List.map_cons,List.sum_cons]
    refine (add_le_add h (ih v)).trans_eq ?_
    unfold squareMass
    ring

lemma initialJumpMass_power_bound {α:Type*}{r:ℝ}(hr:2<r)(F:α→ℂ)(l:List α):
    (initialJumpMass r F l)^(2/r)≤4*squareMass F l:=by
  have hr0:0<r:=by linarith
  have hp:0<2/r:=by positivity
  have hp1:2/r≤1:=(div_le_one hr0).mpr hr.le
  cases l with
  | nil=>simp [initialJumpMass,squareMass,ENNReal.zero_rpow_of_pos hp]
  | cons u rest=>
    simp only [initialJumpMass]
    refine (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans ?_
    rw [ofReal_rpow_r_to_two hr0]
    refine (add_le_add_left ((jumpMass_power_le_square hr F _).trans (jumpSquareMass_head_bound F u rest)) _).trans ?_
    simp only [squareMass,List.map_cons,List.sum_cons]
    rw [mul_add]
    calc
      _=3*ENNReal.ofReal (‖F u‖^2)+4*(rest.map (fun u=>ENNReal.ofReal (‖F u‖^2))).sum:=by ring
      _≤_:=add_le_add_right (mul_le_mul_right' (by norm_num) _) _

/-- True initial finite variation dominated by the quadratic sum
of the original values; no cardinality of the cutoff mesh enters. -/
theorem finiteVariation0_error_bound (D:Finset ℝ){r:ℝ}(hr:2<r)(F:ℝ→ℂ):
    finiteVariation0Sq D r F≤4*(∑ u∈D,ENNReal.ofReal (‖F u‖^2)):=by
  unfold finiteVariation0Sq
  apply iSup_le
  intro l
  refine (initialJumpMass_power_bound hr _ _).trans ?_
  have hn:l.1.Nodup:=l.2.imp (fun h he=>ne_of_lt h (congrArg Subtype.val he))
  have he:squareMass (fun u:{x//x∈D}=>F u.1) l.1=
      ∑ u∈l.1.toFinset,ENNReal.ofReal (‖F u.1‖^2):=by
    rw [List.sum_toFinset _ hn] <;> rfl
  rw [he]
  have hs:l.1.toFinset⊆D.attach:=fun _ _=>mem_attach _ _
  exact mul_le_mul_left' ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>zero_le _)).trans_eq
    (sum_attach D (fun u=>ENNReal.ofReal (‖F u‖^2)))) _

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationSectorError -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric Finset
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators
noncomputable section

def tangentCutoff (j:ℕ)(k:Fin (sectorCount j))(u:ℝ):Set E:=
  annulus∩sector j k∩{ξ|inner ℝ ξ (centerVec j k)≤1+u}

lemma tangentCutoff_measurable (j:ℕ)(k:Fin (sectorCount j))(u:ℝ):
    MeasurableSet (tangentCutoff j k u):=
  ((radialBand_measurable 1 2).inter (sector_measurable j k)).inter
    (isClosed_le (by fun_prop) continuous_const).measurableSet

def tangentSymbol (j:ℕ)(k:Fin (sectorCount j))(u:ℝ):Symbol:=
  indicatorSymbol (tangentCutoff j k u) (tangentCutoff_measurable j k u)
def discrepancySymbol (j:ℕ)(k:Fin (sectorCount j))(u:ℝ):Symbol:=
  indicatorSymbol (tangentDiscrepancy j k u) (tangentDiscrepancy_measurable j k u)

lemma tangentSymbol_compact (j:ℕ)(k:Fin (sectorCount j))(u:ℝ):
    CompactFrequency (tangentSymbol j k u):=by
  refine ⟨2,fun ξ hξ=>?_⟩
  rw [←disk_eq_closedBall] at hξ
  have hn:ξ∉tangentCutoff j k u:=fun h=>hξ h.1.1.2
  simp [tangentSymbol,indicatorSymbol_apply,hn]
lemma discrepancySymbol_compact (j:ℕ)(k:Fin (sectorCount j))(u:ℝ):
    CompactFrequency (discrepancySymbol j k u):=by
  refine ⟨2,fun ξ hξ=>?_⟩
  rw [←disk_eq_closedBall] at hξ
  have hn:ξ∉tangentDiscrepancy j k u:=fun h=>hξ h.1.1.2
  simp [discrepancySymbol,indicatorSymbol_apply,hn]

def tangentPath (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)(u:ℝ)(x:E):ℂ:=
  pointwiseT (tangentSymbol j k u) (FT.symm g) x
def discrepancyPath (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)(u:ℝ)(x:E):ℂ:=
  pointwiseT (discrepancySymbol j k u) (FT.symm g) x

lemma tangentPath_continuous (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)(u:ℝ):
    Continuous (tangentPath j k g u):=pointwiseT_continuous _ (tangentSymbol_compact j k u) _
lemma discrepancyPath_continuous (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)(u:ℝ):
    Continuous (discrepancyPath j k g u):=pointwiseT_continuous _ (discrepancySymbol_compact j k u) _

lemma tangent_symbol_split {j:ℕ}{k:Fin (sectorCount j)}{u:ℝ}{ξ:E}
    (hξ:ξ∈annulus∩sector j k):
    tangentSymbol j k u ξ=bandSymbol 1 (1+u) ξ+discrepancySymbol j k u ξ:=by
  have hrad:1<‖ξ‖:=hξ.1.1
  have hdiff:=sector_tangent_error hξ
  by_cases h:‖ξ‖≤1+u
  · have ht:inner ℝ ξ (centerVec j k)≤1+u:= (sub_nonneg.mp hdiff.1).trans h
    have hT:ξ∈tangentCutoff j k u:=⟨hξ,ht⟩
    have hD:ξ∉tangentDiscrepancy j k u:=fun hd=>(not_lt_of_ge h) hd.2.2
    simp [tangentSymbol,discrepancySymbol,indicatorSymbol_apply,hT,hD,bandSymbol_at,hrad,h]
  · have hh:1+u<‖ξ‖:=lt_of_not_ge h
    by_cases hf:inner ℝ ξ (centerVec j k)≤1+u
    · have hT:ξ∈tangentCutoff j k u:=⟨hξ,hf⟩
      have hD:ξ∈tangentDiscrepancy j k u:=⟨hξ,hf,hh⟩
      simp [tangentSymbol,discrepancySymbol,indicatorSymbol_apply,hT,hD,bandSymbol_at,h]
    · have hT:ξ∉tangentCutoff j k u:=fun ht=>hf ht.2
      have hD:ξ∉tangentDiscrepancy j k u:=fun hd=>hf hd.2.1
      simp [tangentSymbol,discrepancySymbol,indicatorSymbol_apply,hT,hD,bandSymbol_at,h]

lemma actual_tangent_split {j:ℕ}{k:Fin (sectorCount j)}{g:ActualL2}(hg:sectorSupported j k g)
    (u:ℝ)(x:E):tangentPath j k g u x=P g u x+discrepancyPath j k g u x:=by
  unfold tangentPath discrepancyPath P bandInv pointwiseT
  simp only [FT.apply_symm_apply,Real.fourierIntegralInv_eq']
  let phase(ξ:E):ℂ:=Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have h(m:Symbol)(hm:CompactFrequency m):Integrable (fun ξ=>phase ξ*(m ξ*g ξ)):=by
    have hi:=compact_frequency_integrable m hm (FT.symm g)
    rw [FT.apply_symm_apply] at hi
    apply hi.norm.mono' ((show Continuous phase by unfold phase;fun_prop).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with ξ
    simp [phase,norm_mul,Complex.norm_exp]
  simp only [smul_eq_mul]
  change (∫ ξ,phase ξ*(tangentSymbol j k u ξ*g ξ))=
      (∫ ξ,phase ξ*(bandSymbol 1 (1+u) ξ*g ξ))+(∫ ξ,phase ξ*(discrepancySymbol j k u ξ*g ξ))
  rw [←integral_add (h _ (bandSymbol_compact 1 (1+u))) (h _ (discrepancySymbol_compact j k u))]
  apply integral_congr_ae
  filter_upwards [hg] with ξ hξ
  by_cases hs:ξ∈annulus∩sector j k
  · rw [tangent_symbol_split hs];ring
  · simp [hξ hs]

/-- Actual disjoint thin radial error supports, exact Plancherel
and a full finite mesh energy budget. -/
theorem actual_tangent_error_energy (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):
    ∑ u∈meshValues j,energy volume (discrepancyPath j k g u)≤energy volume g:=by
  classical
  let D:=meshValues j
  let m:D→Symbol:=fun u=>discrepancySymbol j k u.1
  have hM (ξ:E):∑ u:D,‖m u ξ‖^2≤1:=by
    by_cases h:∃u:D,ξ∈tangentDiscrepancy j k u.1
    · obtain ⟨u,hu⟩:=h
      have hz(v:D)(hv:v≠u):m v ξ=0:=by
        have hn:ξ∉tangentDiscrepancy j k v.1:=by
          intro hx
          exact Set.disjoint_left.mp (tangentDiscrepancy_disjoint j k v.2 u.2 (fun hh=>hv (Subtype.ext hh))) hx hu
        simp [m,discrepancySymbol,indicatorSymbol_apply,hn]
      rw [←Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hsum:∑ v∈Finset.univ.erase u,‖m v ξ‖^2=0:=by
        apply sum_eq_zero
        intro v hv
        rw [hz v (ne_of_mem_erase hv)]
        simp
      rw [hsum,add_zero]
      simp [m,discrepancySymbol,indicatorSymbol_apply,hu]
    · push_neg at h
      simp [m,discrepancySymbol,indicatorSymbol_apply,h]
  have hE:=frequency_energy_bound m hM (FT.symm g)
  rw [FT.symm.norm_map,one_mul] at hE
  rw [←sum_attach D]
  have he(u:D):energy volume (discrepancyPath j k g u.1)=
      ENNReal.ofReal (‖T (m u) (FT.symm g)‖^2):=
    (energy_congr (pointwiseT_ae _ (discrepancySymbol_compact j k u.1) _)).trans (energy_l2 _)
  simp_rw [he,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  rw [energy_l2]
  exact ENNReal.ofReal_le_ofReal hE

theorem actual_tangent_error_variation (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2){r:ℝ}(hr:2<r):
    (∫⁻ x,finiteVariation0Sq (meshValues j) r (fun u=>discrepancyPath j k g u x))≤4*energy volume g:=by
  refine (lintegral_mono (fun x=>finiteVariation0_error_bound (meshValues j) hr (fun u=>discrepancyPath j k g u x))).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun u _=>
    ((discrepancyPath_continuous j k g u).measurable.norm.pow_const 2).ennreal_ofReal)),
    lintegral_finset_sum]
  · exact mul_le_mul_left' (actual_tangent_error_energy j k g) _
  · intro u hu
    exact ((discrepancyPath_continuous j k g u).measurable.norm.pow_const 2).ennreal_ofReal

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationSectorFrame -/
namespace PlanarFourier
open MeasureTheory Set Complex Metric
open scoped ENNReal Classical RealInnerProductSpace FourierTransform
noncomputable section

/-- Exact orthogonal frame with tangent first and central normal
last. The real symmetric matrix is an involution, so both
directions of the coordinate change are explicit. -/
def frameFn (θ:ℝ)(x:E):E:=
  planeChart.symm (-Real.sin θ*x 0+Real.cos θ*x 1,
    Real.cos θ*x 0+Real.sin θ*x 1)

lemma frameFn_zero (θ:ℝ)(x:E):
    frameFn θ x 0= -Real.sin θ*x 0+Real.cos θ*x 1:=rfl
lemma frameFn_one (θ:ℝ)(x:E):
    frameFn θ x 1=Real.cos θ*x 0+Real.sin θ*x 1:=rfl

lemma frameFn_involution (θ:ℝ):Function.Involutive (frameFn θ):=by
  intro x
  ext i
  fin_cases i
  · change frameFn θ (frameFn θ x) 0=x 0
    rw [frameFn_zero,frameFn_zero,frameFn_one]
    linear_combination (x 0)*(Real.sin_sq_add_cos_sq θ)
  · change frameFn θ (frameFn θ x) 1=x 1
    rw [frameFn_one,frameFn_zero,frameFn_one]
    linear_combination (x 1)*(Real.sin_sq_add_cos_sq θ)

lemma frameFn_norm (θ:ℝ)(x:E):‖frameFn θ x‖=‖x‖:=by
  have hx:=plane_norm_pair (planeChart x)
  rw [MeasurableEquiv.symm_apply_apply,planeChart_apply] at hx
  have hy:‖frameFn θ x‖^2=‖x‖^2:=by
    unfold frameFn
    rw [plane_norm_pair,hx]
    linear_combination ((x 0)^2+(x 1)^2)*(Real.sin_sq_add_cos_sq θ)
  nlinarith [norm_nonneg (frameFn θ x),norm_nonneg x]

def sectorFrame (θ:ℝ):E≃ₗᵢ[ℝ]E where
  toLinearEquiv:=
    { toFun:=frameFn θ
      invFun:=frameFn θ
      left_inv:=frameFn_involution θ
      right_inv:=frameFn_involution θ
      map_add':=by
        intro x y
        ext i;fin_cases i<;>simp [frameFn_zero,frameFn_one,PiLp.add_apply]<;>ring
      map_smul':=by
        intro r x
        ext i;fin_cases i<;>simp [frameFn_zero,frameFn_one,PiLp.smul_apply,smul_eq_mul]<;>ring }
  norm_map':=frameFn_norm θ

lemma sectorFrame_preserving (θ:ℝ):MeasurePreserving (sectorFrame θ) (volume:Measure E) volume:=
  (sectorFrame θ).measurePreserving

def sectorProduct (θ:ℝ):E≃ᵐ ℝ×ℝ:=
  (sectorFrame θ).toMeasurableEquiv.trans planeChart

lemma sectorProduct_preserving (θ:ℝ):MeasurePreserving (sectorProduct θ) (volume:Measure E) volume:=
  planeChart_preserving.comp (sectorFrame_preserving θ)

lemma sectorProduct_inv_formula (θ η s:ℝ):
    (sectorProduct θ).symm (η,s)=frameFn θ (planeChart.symm (η,s)):=rfl

lemma sectorProduct_normal_coord (j:ℕ)(k:Fin (sectorCount j))(ξ:E):
    inner ℝ ξ (centerVec j k)=(sectorProduct (centerAngle j k) ξ).2:=by
  have hpair:=plane_inner_pair (planeChart ξ)
    (Real.cos (centerAngle j k),Real.sin (centerAngle j k))
  rw [MeasurableEquiv.symm_apply_apply,planeChart_apply] at hpair
  change inner ℝ ξ (centerVec j k)=ξ 0*Real.cos (centerAngle j k)+ξ 1*Real.sin (centerAngle j k) at hpair
  rw [hpair]
  change _=frameFn (centerAngle j k) ξ 1
  rw [frameFn_one]
  ring

lemma sectorProduct_inner (θ:ℝ)(x ξ:ℝ×ℝ):
    inner ℝ ((sectorProduct θ).symm ξ) ((sectorProduct θ).symm x)=
      ξ.1*x.1+ξ.2*x.2:=by
  rcases ξ with ⟨η,s⟩
  rcases x with ⟨y,t⟩
  simp only [sectorProduct_inv_formula]
  change inner ℝ ((sectorFrame θ) (planeChart.symm (η,s))) ((sectorFrame θ) (planeChart.symm (y,t)))=_
  rw [(sectorFrame θ).inner_map_map,plane_inner_pair]

lemma sectorProduct_inverse_coord_bound (θ:ℝ)(p:ℝ×ℝ):
    |p.1|≤‖(sectorProduct θ).symm p‖∧|p.2|≤‖(sectorProduct θ).symm p‖:=by
  rcases p with ⟨η,s⟩
  rw [sectorProduct_inv_formula,frameFn_norm]
  exact ⟨by simpa using plane_coord_le_norm (planeChart.symm (η,s)) 0,
    by simpa using plane_coord_le_norm (planeChart.symm (η,s)) 1⟩

end
end PlanarFourier

