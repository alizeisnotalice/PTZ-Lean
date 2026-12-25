import R411.ActualDirectional
import R411.SimplexCoordinateReceiver
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

def geometryPolytope {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) : Set (DVec d) :=
  {x | ∀ l,0≤c l+inner ℝ (a l) x}

def geometryFacetNormal {d : ℕ} (a : DVec d) (c : ℝ) : DVec (d+1) :=
  (WithLp.equiv 2 _).symm (Fin.cons c (fun j=>a j))

lemma geometryFacetNormal_ne_zero {d : ℕ} {a : DVec d} (ha : a≠0) (c : ℝ) :
    geometryFacetNormal a c≠0 := by
  intro H
  apply ha
  ext i
  have HH := congrArg (fun v : DVec (d+1)=>v i.succ) H
  change a i=(0:ℝ) at HH
  exact HH

lemma geometryFacetNormal_inner {d : ℕ} (a x : DVec d) (c : ℝ) :
    inner ℝ (geometryFacetNormal a c) (actualChartDirection x)=c+inner ℝ a x := by
  rw [← actualChartEval_eq_inner,EuclideanSpace.inner_eq_star_dotProduct]
  simp [actualChartEval,geometryFacetNormal,dotProduct,mul_comm]

lemma geometryPolytope_closed {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) :
    IsClosed (geometryPolytope a c) := by
  rw [show geometryPolytope a c=⋂ l : Fin F,{x | (0:ℝ)≤c l+inner ℝ (a l) x} by ext x; simp [geometryPolytope]]
  exact isClosed_iInter (fun l=>isClosed_le continuous_const (continuous_const.add (continuous_const.inner continuous_id)))

lemma geometryPolytope_strict_interior {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (x : DVec d) (hx : ∀ l,0<c l+inner ℝ (a l) x) :
    x∈interior (geometryPolytope a c) := by
  let U := ⋂ l : Fin F,{x : DVec d | 0<c l+inner ℝ (a l) x}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun l=>isOpen_lt continuous_const (continuous_const.add (continuous_const.inner continuous_id)))
  have hSub : U⊆geometryPolytope a c := by
    intro y hy l
    exact ((mem_iInter.mp hy l) : 0<c l+inner ℝ (a l) y).le
  exact (interior_maximal hSub hU) (mem_iInter.mpr hx)

/-- True nearest affine-facet comparison and inner ball for a bounded or
unbounded convex polyhedral cell. The comparison point needs no clipping
or artificial normal and works for points on a facet (radius zero). -/
theorem geometryPolytope_facet {d F : ℕ} (hF : 0<F)
    (a : Fin F→DVec d) (ha : ∀ l,a l≠0) (c : Fin F→ℝ)
    (y : DVec d) (hy : y∈geometryPolytope a c) :
    ∃ s : ℝ,∃ z : DVec d,0≤s ∧ ‖y-z‖=s ∧
       Metric.ball y s⊆interior (geometryPolytope a c) ∧
       ∃ l : Fin F,inner ℝ (geometryFacetNormal (a l) (c l)) (actualChartDirection z)=0 := by
  let f (l : Fin F) := (c l+inner ℝ (a l) y)/‖a l‖
  have hf (l : Fin F) : 0≤f l := div_nonneg (hy l) (norm_nonneg _)
  have hA (l : Fin F) : 0<‖a l‖ := norm_pos_iff.mpr (ha l)
  letI : Nonempty (Fin F) := ⟨⟨0,hF⟩⟩
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hMin (i : Fin F) : f l≤f i := hl i (Finset.mem_univ i)
  let z := y-(f l/‖a l‖)•a l
  refine ⟨f l,z,hf l,?_,?_,l,?_⟩
  · change ‖y-(y-(f l/‖a l‖)•a l)‖=f l
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hf l) (norm_nonneg _))]
    exact div_mul_cancel₀ _ (hA l).ne'
  · intro x hx
    apply geometryPolytope_strict_interior
    intro i
    have hdist : ‖x-y‖<f l := mem_ball.mp hx
    have H := abs_real_inner_le_norm (a i) (x-y)
    have hI : -(‖a i‖*‖x-y‖) ≤ inner ℝ (a i) (x-y) := by
      linarith [(abs_le.mp H).1]
    have hF' : ‖a i‖*f l≤c i+inner ℝ (a i) y := by
      have HH := (le_div_iff₀ (hA i)).mp (hMin i)
      linarith
    have hM := mul_lt_mul_of_pos_left hdist (hA i)
    rw [inner_sub_right] at hI
    linarith
  · rw [geometryFacetNormal_inner]
    change c l+inner ℝ (a l) (y-(f l/‖a l‖)•a l)=0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hn : ‖a l‖≠0 := (hA l).ne'
    have hEq : f l/‖a l‖*‖a l‖^2=c l+inner ℝ (a l) y := by
      dsimp [f]
      field_simp [hn]
      ring_nf
      simp
    linarith
end
end R411
