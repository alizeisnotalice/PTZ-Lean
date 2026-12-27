import Caloric.ActualPointReturn

/-! Draft scalar Laplace-defect calculus on extended nonnegative
actual first-exit times. At infinite time the defect is one, not
the artificial value obtained by ENNReal.toReal infinity = 0. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def laplaceDefect (H : ℝ) (u : ℝ≥0∞) : ℝ :=
  if u=⊤ then 1 else 1-exp (-u.toReal/H^2)

theorem laplaceDefect_measurable (H : ℝ) : Measurable (laplaceDefect H) := by
  unfold laplaceDefect
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      (ENNReal.measurable_toReal.neg.div_const _)))

theorem laplaceDefect_nonneg (H : ℝ) (u : ℝ≥0∞) : 0≤laplaceDefect H u := by
  unfold laplaceDefect
  split_ifs with h
  · norm_num
  · have he : exp (-u.toReal/H^2)≤1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ENNReal.toReal_nonneg) (sq_nonneg H))
    linarith

theorem laplaceDefect_le_one (H : ℝ) (u : ℝ≥0∞) : laplaceDefect H u≤1 := by
  unfold laplaceDefect
  split_ifs
  · rfl
  · linarith [Real.exp_pos (-u.toReal/H^2)]

theorem laplaceDefect_zero (H : ℝ) : laplaceDefect H 0=0 := by simp [laplaceDefect]

theorem laplaceDefect_mono (H : ℝ) : Monotone (laplaceDefect H) := by
  intro u v huv
  by_cases hv:v=⊤
  · simpa [hv,laplaceDefect] using laplaceDefect_le_one H u
  · have hu := ne_top_of_le_ne_top hv huv
    simp only [laplaceDefect,hu,hv,if_false]
    have hh := ENNReal.toReal_mono hv huv
    have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hh) (sq_nonneg H))
    linarith

theorem laplaceDefect_subadd (H : ℝ) (u v : ℝ≥0∞) :
    laplaceDefect H (u+v)≤laplaceDefect H u+laplaceDefect H v := by
  by_cases hu:u=⊤
  · rw [hu,top_add,laplaceDefect,if_pos rfl]
    change 1≤1+laplaceDefect H v
    linarith [laplaceDefect_nonneg H v]
  by_cases hv:v=⊤
  · rw [hv,add_top,laplaceDefect,if_pos rfl]
    change 1≤laplaceDefect H u+1
    linarith [laplaceDefect_nonneg H u]
  have hn := ENNReal.add_ne_top.2 ⟨hu,hv⟩
  simp only [laplaceDefect,hn,hu,hv,if_false,ENNReal.toReal_add hu hv]
  rw [show -(u.toReal+v.toReal)/H^2=(-u.toReal/H^2)+(-v.toReal/H^2) by ring,Real.exp_add]
  have hu1 : exp (-u.toReal/H^2)≤1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ENNReal.toReal_nonneg) (sq_nonneg H))
  have hv1 := Real.exp_le_one_iff.mpr (show -v.toReal/H^2≤0 from div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ENNReal.toReal_nonneg) (sq_nonneg H))
  nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)]

theorem laplaceDefect_le_elapsed (H : ℝ) (s : ℝ≥0) :
    laplaceDefect H (s:ℝ≥0∞)≤(s:ℝ)/H^2 := by
  simp only [laplaceDefect,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal]
  calc
    _≤1-(-((s:ℝ))/H^2+1) := sub_le_sub_left (Real.add_one_le_exp _) 1
    _=_ := by ring

def actualExpectedDefect {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (H : ℝ) (z : SpaceTime n) :=
  ∫ p,laplaceDefect H (exitTime c Ω z p) ∂wienerMeasure n

theorem actualDefect_integrable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (H : ℝ) (z : SpaceTime n) :
    Integrable (fun p=>laplaceDefect H (exitTime c Ω z p)) (wienerMeasure n) :=
  Integrable.of_bound ((laplaceDefect_measurable H).comp (exitTime_measurable hΩ z)).aestronglyMeasurable 1
    (ae_of_all _ fun p=>by rw [Real.norm_of_nonneg (laplaceDefect_nonneg _ _)];exact laplaceDefect_le_one _ _)

theorem actualExpectedDefect_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (H : ℝ) :
    Measurable (actualExpectedDefect c Ω H) := by
  unfold actualExpectedDefect
  exact (((laplaceDefect_measurable H).comp (actual_exitTime_joint_measurable hΩ)).stronglyMeasurable.integral_prod_right').measurable

theorem actualExpectedDefect_mem_Icc {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (H : ℝ) (z : SpaceTime n) :
    actualExpectedDefect c Ω H z∈Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg (fun p=>laplaceDefect_nonneg _ _)
  · have h := integral_mono (actualDefect_integrable (c:=c) hΩ H z) (integrable_const (1:ℝ))
      (fun p=>laplaceDefect_le_one _ _)
    simpa [actualExpectedDefect] using h

theorem actual_ray_defect {b H : ℝ} (hb : 0<b) (hH : 0<H) :
    (∫ p,laplaceDefect H (exitTime .forward (rayDomain (0:Fin 1) b) (rayPole 1) p)
      ∂wienerMeasure 1)=1-exp (-b/H) := by
  let R := rayDomain (0:Fin 1) b
  let z := rayPole 1
  let P := wienerMeasure 1
  let τ (p : SpatialPath 1) := exitTime .forward R z p
  have hτ : Measurable τ := exitTime_measurable (rayDomain_open (0:Fin 1) b) z
  have hfin := actual_ray_hit_finite_ae (wienerLaw_actual 1) (0:Fin 1) hb
  have hEq := Measure.restrict_eq_self_of_ae_mem (s:=finiteExitSet .forward R z)
    (μ:=P) hfin
  have hL := actual_ray_Laplace (wienerLaw_actual 1) (0:Fin 1) hb hH
  unfold rayHitTimeLaw at hL
  change (∫ t,exp (-t/H^2) ∂Measure.map (fun p=> (τ p).toReal)
    (P.restrict (finiteExitSet .forward R z)))=_ at hL
  let e (t : ℝ) := exp (-t/H^2)
  let f (p : SpatialPath 1) := (τ p).toReal
  have he : Measurable e := by unfold e;fun_prop
  have hf : Measurable f := ENNReal.measurable_toReal.comp hτ
  change (∫ t,e t ∂Measure.map f (P.restrict (finiteExitSet .forward R z)))=_ at hL
  rw [hEq,integral_map hf.aemeasurable he.aestronglyMeasurable] at hL
  change (∫ p,exp (-(τ p).toReal/H^2) ∂P)=_ at hL
  have hI : Integrable (fun p=>exp (-(τ p).toReal/H^2)) P := by
    exact Integrable.of_bound (he.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun p=>by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ENNReal.toReal_nonneg) (sq_nonneg H)))

  change (∫ p,laplaceDefect H (τ p) ∂P)=_
  rw [integral_congr_ae (show (fun p=>laplaceDefect H (τ p))=ᵐ[P]
      (fun p=>1-exp (-(τ p).toReal/H^2)) by
      filter_upwards [hfin] with p hp
      change τ p≠⊤ at hp
      simp [laplaceDefect,hp])]
  rw [integral_sub (integrable_const _) hI,hL]
  simp

theorem actual_point_return_defect_eq (x : Spatial 1) (z : SpaceTime 1) {H : ℝ} (hH : 0<H) :
    (∫ p,laplaceDefect H (pointReturnTime x z p) ∂wienerMeasure 1)=
      1-exp (-|z.1 0-x 0|/H) := by
  rcases lt_trichotomy (z.1 0) (x 0) with hl|he|hr
  · rw [integral_congr_ae (show (fun p=>laplaceDefect H (pointReturnTime x z p))=ᵐ[wienerMeasure 1]
      (fun p=>laplaceDefect H (exitTime .forward (rayDomain (0:Fin 1) (x 0-z.1 0)) (rayPole 1) p)) by
      filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
      rw [ray_to_point_return hp hl])]
    rw [actual_ray_defect (sub_pos.2 hl) hH,abs_of_neg (sub_neg.mpr hl)]
    congr 1
    ring
  · have hz : z.1=x := by ext i;have h : i=0 := Subsingleton.elim _ _;simpa [h] using he
    rw [integral_congr_ae (show (fun p=>laplaceDefect H (pointReturnTime x z p))=ᵐ[wienerMeasure 1]
      (fun _=>0) by
      filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
      rw [pointReturnTime_zero hz hp,laplaceDefect_zero])]
    simp [he]
  · let w : SpaceTime 1 := (-z.1,z.2)
    have hpos : w.1 0<(-x:Spatial 1) 0 := by simpa [w] using neg_lt_neg hr
    have h := actual_ray_defect (sub_pos.2 hpos) hH
    have hStep : (∫ p,laplaceDefect H (pointReturnTime (-x) w p) ∂wienerMeasure 1)=
        1-exp (-((-x:Spatial 1) 0-w.1 0)/H) := by
      rw [integral_congr_ae (show (fun p=>laplaceDefect H (pointReturnTime (-x) w p))=ᵐ[wienerMeasure 1]
          (fun p=>laplaceDefect H (exitTime .forward
            (rayDomain (0:Fin 1) ((-x:Spatial 1) 0-w.1 0)) (rayPole 1) p)) by
          filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
          rw [ray_to_point_return hp hpos])]
      exact h
    let F (p : SpatialPath 1) := laplaceDefect H (pointReturnTime (-x) w p)
    have hRet : Measurable (pointReturnTime (-x) w) := exitTime_measurable (pointReturnDomain_open (-x)) w
    have hm : Measurable F := (laplaceDefect_measurable H).comp hRet
    change (∫ p,F p ∂wienerMeasure 1)=_ at hStep
    rw [←actual_wiener_neg (wienerLaw_actual 1),integral_map
      spatialPath_neg_measurable.aemeasurable hm.aestronglyMeasurable] at hStep
    change (∫ p,laplaceDefect H (pointReturnTime (-x) (-z.1,z.2) (-p)) ∂wienerMeasure 1)=_ at hStep
    simp_rw [pointReturnTime_reflect] at hStep
    rw [hStep,abs_of_pos (sub_pos.2 hr)]
    simp [w] <;> ring

theorem actual_point_return_defect_le (x : Spatial 1) (z : SpaceTime 1) {H : ℝ} (hH : 0<H) :
    (∫ p,laplaceDefect H (pointReturnTime x z p) ∂wienerMeasure 1)≤|z.1 0-x 0|/H := by
  rw [actual_point_return_defect_eq x z hH]
  calc
    _≤1-(-|z.1 0-x 0|/H+1) := sub_le_sub_left (Real.add_one_le_exp _) 1
    _=_ := by ring

end Caloric.Actual
