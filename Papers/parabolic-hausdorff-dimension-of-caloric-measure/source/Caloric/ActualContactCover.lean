import Caloric.ActualContactJacobian
import Caloric.ActualAreaReceiver

/-! Uniform compact physical contact covering and genuine weighted
area receiver. The target set is a literal compact support, and the
covering follows from first contact for every opening. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace ENNReal MeasureTheory
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory

/-- All four contact-opening constraints, with the actual
largest-eigenvalue constraint expressed as positive semidefiniteness
of I−A/a. -/
def contactAdmissible {n : ℕ} (v : OrdinaryST n→ℝ) (a0 a : ℝ) (z : OrdinaryST n) : Prop :=
  a0≤a ∧ (∀ e : Spatial n,⟪spatialHessian v z e,e⟫_ℝ≤a*‖e‖^2) ∧
    -a≤timeDerivative v z ∧ ‖spatialGradient v z‖^2≤2*a*v z

theorem spatialHessian_continuous {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (spatialHessian v) := by
  have hG := (smooth_spatialGradient hv).continuous_fderiv (by norm_num)
  unfold spatialHessian fullGradientDerivative
  exact ((ContinuousLinearMap.compL ℝ (Spatial n) (OrdinaryST n) (Spatial n)).flip
    (spaceIn n)).continuous.comp hG

theorem timeDerivative_continuous {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (timeDerivative v) := by
  unfold timeDerivative
  exact (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem contactAdmissible_closed {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    (a0 a : ℝ) : IsClosed {z | contactAdmissible v a0 a z} := by
  have hH := spatialHessian_continuous hv
  have ht := timeDerivative_continuous hv
  have hg := (smooth_spatialGradient hv).continuous
  have hv' := hv.continuous
  have he : {z | contactAdmissible v a0 a z}=
      (⋂ e : Spatial n,{z | ⟪spatialHessian v z e,e⟫_ℝ≤a*‖e‖^2})∩
        {z | -a≤timeDerivative v z} ∩ {z | ‖spatialGradient v z‖^2≤2*a*v z} ∩
        {z : OrdinaryST n | a0≤a} := by
    ext z
    simp [contactAdmissible,and_assoc,and_left_comm,and_comm]
  rw [he]
  apply IsClosed.inter
  · apply IsClosed.inter
    · apply IsClosed.inter
      · apply isClosed_iInter
        intro e
        exact isClosed_le ((hH.clm_apply continuous_const).inner continuous_const) continuous_const
      · exact isClosed_le continuous_const ht
    · exact isClosed_le (hg.norm.pow 2) (continuous_const.mul hv')
  · by_cases hh:a0≤a <;> simp [hh]

theorem firstContact_admissible {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) {a0 a t0 B b : ℝ} (ha : 0<a) (hA : a0≤a)
    {y : Spatial n} {z : OrdinaryST n} (h : FirstContact v a t0 y b z)
    (hbounded : ∀ w,t0≤w.2→0<v w ∧ v w≤B) :
    contactAdmissible v a0 a z := by
  have hdiffx : DifferentiableAt ℝ (fun x=>v (x,z.2)) z.1 := by
    exact (hv.differentiable (by norm_num) z).comp z.1 (by fun_prop)
  have hdifft : DifferentiableAt ℝ (fun t=>v (z.1,t)) z.2 := by
    exact (hv.differentiable (by norm_num) z).comp z.2 (by fun_prop)
  refine ⟨hA,fun e=>firstContact_hessian_le ha h hv e,?_,?_⟩
  · have ht := firstContact_timeDerivative ha h hdifft
    rw [←timeDerivative_eq_deriv (hv.differentiable (by norm_num) z)] at ht
    have hd := (le_div_iff₀ ha).1 (show -1≤timeDerivative v z/a by linarith)
    linarith
  · rw [firstContact_gradient ha h hdiffx,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
    have hh := (firstContact_bounds ha h hbounded).2.2
    have hh' := (le_div_iff₀ ha).mp hh
    nlinarith [mul_le_mul_of_nonneg_left hh' ha.le]

/-- One fixed bounded relatively compact open set D works for all
a≥a0, with explicit time separation and no assumed coverage.
The positivity/boundedness assumption is only on t≥t0; this is the
literal graph situation before mollification. -/
theorem actual_contact_cover {n : ℕ} {B t0 : ℝ} (hB : 0<B)
    {T : Set (OrdinaryST n)} (hT : IsCompact T) (hTN : T.Nonempty)
    (hTime : ∀ z∈T,t0<z.2) :
    ∃ a0≥(1:ℝ),∃ D : Set (OrdinaryST n),
      IsOpen D ∧ IsCompact (closure D) ∧ closure D⊆{z | t0<z.2} ∧ T⊆D ∧
      ∀ v : OrdinaryST n→ℝ, ContDiff ℝ 2 v→
        (∀ z,t0≤z.2→0<v z ∧ v z≤B)→
        ∀ a≥a0,T⊆contactMap v a '' (D∩{z | contactAdmissible v a0 a z}) := by
  obtain ⟨zmin,hmin,hm⟩ := hT.exists_isMinOn hTN continuous_snd.continuousOn
  obtain ⟨zmax,hmax,hM⟩ := hT.exists_isMaxOn hTN continuous_snd.continuousOn
  obtain ⟨zn,hn,hN⟩ := hT.exists_isMaxOn hTN continuous_fst.norm.continuousOn
  have hMin (z : OrdinaryST n) (hz:z∈T) : zmin.2≤z.2 := hm hz
  have hMax (z : OrdinaryST n) (hz:z∈T) : z.2≤zmax.2 := hM hz
  have hNorm (z : OrdinaryST n) (hz:z∈T) : ‖z.1‖≤‖zn.1‖ := hN hz
  let δ := (zmin.2-t0)/4
  have hδ : 0<δ := by unfold δ;linarith [hTime zmin hmin]
  let a0 := max 1 (B/δ)
  have ha01 : 1≤a0 := le_max_left _ _
  have ha0 : 0<a0 := zero_lt_one.trans_le ha01
  let R := ‖zn.1‖+√(2*B)+1
  let lo := t0+δ
  let hi := zmax.2+1
  let D : Set (OrdinaryST n) := ball (0:Spatial n) R ×ˢ Ioo lo hi
  have hR : 0<R := by unfold R;positivity
  have hD : IsOpen D := isOpen_ball.prod isOpen_Ioo
  have hcl : closure D⊆closedBall (0:Spatial n) R ×ˢ Icc lo hi := by
    apply closure_minimal
    · exact Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self
    · exact isClosed_closedBall.prod isClosed_Icc
  have hD' : IsCompact (closure D) := ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset isClosed_closure hcl
  have ht0 : closure D⊆{z | t0<z.2} := by
    intro z hz
    have ht := (hcl hz).2.1
    change t0+δ≤z.2 at ht
    change t0<z.2
    linarith
  have hTD : T⊆D := by
    intro z hz
    refine ⟨?_,?_,?_⟩
    · rw [mem_ball,dist_zero_right]
      unfold R
      linarith [hNorm z hz,Real.sqrt_nonneg (2*B)]
    · unfold lo δ
      linarith [hMin z hz,hTime zmin hmin]
    · unfold hi
      linarith [hMax z hz]
  refine ⟨a0,ha01,D,hD,hD',ht0,hTD,?_⟩
  intro v hv hbounded a ha z hz
  have ha1 := ha01.trans ha
  have ha' : 0<a := zero_lt_one.trans_le ha1
  have hBdiv : B/a≤δ := by
    apply (div_le_iff₀ ha').mpr
    have hh : B/δ≤a := (le_max_right 1 (B/δ)).trans ha
    have hh' := (div_le_iff₀ hδ).mp hh
    linarith
  have hgap : t0+B/a<z.2 := by
    have ht := hMin z hz
    unfold δ at hBdiv
    linarith [hTime zmin hmin]
  obtain ⟨w,hw⟩ := exists_firstContact v hv.continuous ha' hB hgap hbounded z.1
  obtain ⟨hwt,hwt',hws⟩ := firstContact_bounds ha' hw hbounded
  have hwD : w∈D := by
    refine ⟨?_,?_,?_⟩
    · rw [mem_ball,dist_zero_right]
      have hb := (hbounded w hw.timeLower.le).2
      have hh : ‖w.1-z.1‖^2≤2*B := by
        have hq := div_le_div_of_nonneg_right (show 2*v w≤2*B by linarith) ha'.le
        have hq' : 2*B/a≤2*B := by
          apply div_le_self (by positivity) ha1
        linarith
      have hs : ‖w.1-z.1‖≤√(2*B) := by
        apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
        exact hh
      have ht : ‖w.1‖≤‖w.1-z.1‖+‖z.1‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w.1-z.1) z.1
      unfold R
      linarith [hNorm z hz]
    · change t0+δ<w.2
      have hh : z.2-w.2≤δ := hwt'.trans hBdiv
      unfold δ at hh ⊢
      linarith [hMin z hz,hTime zmin hmin]
    · unfold hi
      linarith [hMax z hz]
  have hdiffx : DifferentiableAt ℝ (fun x=>v (x,w.2)) w.1 := by
    exact (hv.differentiable (by norm_num) w).comp w.1 (by fun_prop)
  exact ⟨w,⟨hwD,firstContact_admissible hv ha' ha hw hbounded⟩,
      (by simpa using firstContact_map_eq ha' hw hdiffx)⟩

theorem contactMap_continuous {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (a : ℝ) : Continuous (contactMap v a) := by
  have hg := (smooth_spatialGradient hv).continuous
  have hV := hv.continuous
  unfold contactMap
  fun_prop

/-- The actual loss lies in [0,1] at every physical point when heat
defect is nonnegative. The counted set retains all constraints. -/
def contactLoss {n : ℕ} (v : OrdinaryST n→ℝ) (a0 a : ℝ) (z : OrdinaryST n) :=
  1-({w | contactAdmissible v a0 a w}:Set (OrdinaryST n)).indicator (contactJacobian v a) z

theorem contactLoss_mem_Icc {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    {a0 a : ℝ} (ha : 0<a) (z : OrdinaryST n) (hf : 0≤heatDefect v z) :
    contactLoss v a0 a z∈Icc (0:ℝ) 1 := by
  by_cases h:contactAdmissible v a0 a z
  · have hj := actual_contactJacobian_bounds hv ha z h.2.1 h.2.2.1
    have hexp : exp (-heatDefect v z/a)≤1 := by
      rw [←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      apply div_nonpos_of_nonpos_of_nonneg
      exact neg_nonpos.mpr hf
      exact ha.le
    unfold contactLoss
    rw [indicator_of_mem h]
    exact ⟨sub_nonneg.mpr (hj.2.1.trans (hj.2.2.trans hexp)),by linarith [hj.1]⟩
  · unfold contactLoss
    rw [indicator_of_notMem h]
    simp

end Caloric.Actual
