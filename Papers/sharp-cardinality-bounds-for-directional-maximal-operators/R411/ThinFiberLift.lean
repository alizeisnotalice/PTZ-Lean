import R411.PVAllPFromWeak
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

def thinFrameSlab {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m) : Set (DVec m) :=
  {x|ContinuousLinearMap.adjoint (L.toContinuousLinearMap) x∈ball 0 1}

lemma thinFrameSlab_measurable {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m) :
    MeasurableSet (thinFrameSlab L) :=
  measurableSet_ball.preimage (ContinuousLinearMap.adjoint L.toContinuousLinearMap).continuous.measurable

lemma thinFrameSlab_mass {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m) (x : DVec m) :
    volume {t : DVec a|x+L t∈thinFrameSlab L}=volume (ball (0:DVec a) 1) := by
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  have hJL : J.comp L.toContinuousLinearMap=1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self L.toContinuousLinearMap).mp L.norm_map
  have hJ (t : DVec a) : J (L t)=t := by
    have H := congrArg (fun A : DVec a→L[ℝ] DVec a=>A t) hJL
    exact H
  have He : {t : DVec a|x+L t∈thinFrameSlab L} =
      (fun t : DVec a=>J x+t) ⁻¹' ball (0:DVec a) 1 := by
    ext t
    simp only [thinFrameSlab,mem_setOf_eq,mem_preimage,map_add]
    exact iff_of_eq (congrArg (fun y : DVec a=>y∈ball 0 1) (congrArg (fun y=>J x+y) (hJ t)))
  rw [He]
  exact (measurePreserving_add_left volume (J x)).measure_preimage measurableSet_ball.nullMeasurableSet

/-- Exact affine-fiber Fubini mass identity for an arbitrary isometric
a-frame inside Euclidean m-space. The finite slab is measured by the
actual Euclidean a-ball; no decomposition or Jacobian is assumed. -/
theorem thinFrame_slab_mass_exact {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m)
    (g : DVec m→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in thinFrameSlab L,∫⁻ t : DVec a,g (x+L t)) =
      volume (ball (0:DVec a) 1)*(∫⁻ x,g x) := by
  classical
  let S := thinFrameSlab L
  have hS : MeasurableSet S := thinFrameSlab_measurable L
  rw [show (∫⁻ x in S,∫⁻ t : DVec a,g (x+L t))=∫⁻ t : DVec a,∫⁻ x in S,g (x+L t) from
    lintegral_lintegral_swap (by exact (hg.comp (by fun_prop : Measurable (fun z : DVec m×DVec a=>z.1+L z.2))).aemeasurable)]
  have ht (t : DVec a) : (∫⁻ x in S,g (x+L t))=
      ∫⁻ y, (fun x=>S.indicator (fun x=>g (x+L t)) x) (y-L t) := by
    rw [← lintegral_indicator hS]
    simp only [sub_eq_add_neg,lintegral_add_right_eq_self]
  simp_rw [ht]
  have H : (fun t : DVec a=>∫⁻ y,(fun x=>S.indicator (fun x=>g (x+L t)) x) (y-L t))=
      fun t=>∫⁻ y,if y-L t∈S then g y else 0 := by
    funext t
    apply lintegral_congr
    intro y
    by_cases h : y-L t∈S <;> simp [Set.indicator,h]
  have hm : Measurable (fun z : DVec m×DVec a=> if z.1-L z.2∈S then g z.1 else 0) :=
    (hg.comp measurable_fst).piecewise (hS.preimage (by fun_prop)) measurable_const
  rw [H,lintegral_lintegral_swap (f:=fun (t : DVec a) (y : DVec m)=>if y-L t∈S then g y else 0) (hm.comp measurable_swap).aemeasurable]
  have hMass (y : DVec m) : volume {t : DVec a|y-L t∈S}=volume (ball (0:DVec a) 1) := by
    have H' : {t : DVec a|y-L t∈S}=(fun t : DVec a=> -t) ⁻¹' {t : DVec a|y+L t∈S} := by
      ext t
      simp [sub_eq_add_neg]
    have hB : MeasurableSet {t : DVec a|y+L t∈S} := hS.preimage (measurable_const.add L.continuous.measurable)
    rw [H',(Measure.measurePreserving_neg (volume:Measure (DVec a))).measure_preimage hB.nullMeasurableSet]
    exact thinFrameSlab_mass L y
  calc
    _ = ∫⁻ y,volume (ball (0:DVec a) 1)*g y := by
      apply lintegral_congr
      intro y
      let A : Set (DVec a) := {t|y-L t∈S}
      have hA : MeasurableSet A := hS.preimage (by fun_prop)
      have he : (fun t : DVec a=>if y-L t∈S then g y else 0)=A.indicator (fun _=>g y) := rfl
      change (∫⁻ t : DVec a,if y-L t∈S then g y else 0)=_
      rw [he,lintegral_indicator_const hA,mul_comm,hMass]
    _ = _ := lintegral_const_mul' _ _ measure_ball_lt_top.ne

def actualLabelPositive {n : ℕ} {Q : Type*} [Fintype Q] (v : Q→DVec n)
    (f : DInput n) (x : DVec n) := ⨆ j : Q,actualLineMax (v j) f x

lemma actualLabelPositive_measurable {n : ℕ} {Q : Type*} [Fintype Q] (v : Q→DVec n)
    {f : DInput n} (hf : Measurable f) : Measurable (actualLabelPositive v f) :=
  Measurable.iSup (fun j=>actualLineMax_measurable (v j) hf)

lemma actualLabelPositive_eq_finset {n : ℕ} {Q : Type*} [Fintype Q] (v : Q→DVec n)
    (f : DInput n) (x : DVec n) :
    actualLabelPositive v f x=actualFiniteMax DirectionalKind.positive (Finset.univ.image v) f x := by
  apply le_antisymm
  · apply iSup_le
    intro j
    exact le_iSup (fun w : {w//w∈Finset.univ.image v}=>actualLineMax w.val f x) ⟨v j,by simp⟩
  · apply iSup_le
    intro w
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp w.property
    change actualLineMax w.val f x≤_
    rw [← hj]
    exact le_iSup (fun j=>actualLineMax (v j) f x) j

lemma actualLabelPositive_frame_point {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m)
    {Q : Type*} [Fintype Q] (v : Q→DVec a) (f : DInput m) (x : DVec m) (s : DVec a) :
    actualLabelPositive (fun j=>L (v j)) f (x+L s)=
      actualLabelPositive v (fun t=>f (x+L t)) s := by
  unfold actualLabelPositive
  congr 1
  funext j
  unfold actualLineMax
  congr 1
  funext r
  unfold actualLineAverage
  congr 1
  apply lintegral_congr
  intro t
  simp [map_sub,map_smul,← add_sub_assoc]

/-- Actual positive strong Lp operator lifted from an a-dimensional
frame to all m-dimensional affine fibers, with exactly the same norm. -/
theorem actualLabelPositive_frame_bound {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m)
    {Q : Type*} [Fintype Q] (v : Q→DVec a) {p K : ℝ} (hp : 0<p) (hK : 0≤K)
    (hB : ∀ f : DInput a,Measurable f→actualInputLp p f<⊤→
      actualOutputLp p (actualLabelPositive v f)≤ENNReal.ofReal K*actualInputLp p f)
    (f : DInput m) (hf : Measurable f) (hL : actualInputLp p f<⊤) :
    actualOutputLp p (actualLabelPositive (fun j=>L (v j)) f)≤ENNReal.ofReal K*actualInputLp p f := by
  let g (x : DVec m) := ENNReal.ofReal (‖f x‖^p)
  let O (x : DVec m) := (actualLabelPositive (fun j=>L (v j)) f x)^p
  have hg : Measurable g := (hf.norm.pow measurable_const).ennreal_ofReal
  have hO : Measurable O := by
    -- ENNReal positive powers preserve measurable real outputs, including infinity.
    exact (show Monotone (fun z : ℝ≥0∞=>z^p) from fun x y h=>ENNReal.rpow_le_rpow h hp.le).measurable.comp (actualLabelPositive_measurable _ hf)
  have hgf : (∫⁻ x,g x)<⊤ := by
    rw [actualInputLp_moment f hp.le,ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hL
    exact hL
  let S := thinFrameSlab L
  let c := volume (ball (0:DVec a) 1)
  have hc : c≠0 := (measure_ball_pos volume (0:DVec a) zero_lt_one).ne'
  have hct : c≠⊤ := measure_ball_lt_top.ne
  have hF : Measurable (fun x=>∫⁻ t : DVec a,g (x+L t)) :=
    (hg.comp (measurable_fst.add (L.continuous.measurable.comp measurable_snd))).lintegral_prod_right'
  have hAlmost : ∀ᵐ x ∂volume.restrict S,(∫⁻ t : DVec a,g (x+L t))<⊤ := by
    apply ae_lt_top hF
    exact ne_top_of_lt (by rw [show S=thinFrameSlab L from rfl,thinFrame_slab_mass_exact L g hg]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hct) hgf)
  have HP : ∀ᵐ x ∂volume.restrict S, (∫⁻ t : DVec a,O (x+L t))≤
      (ENNReal.ofReal K)^p*(∫⁻ t : DVec a,g (x+L t)) := by
    filter_upwards [hAlmost] with x hx
    let F (t : DVec a) := f (x+L t)
    have hmf : Measurable F := hf.comp (measurable_const.add L.continuous.measurable)
    have hLf : actualInputLp p F<⊤ := by
      rw [actualInputLp_moment F hp.le,ENNReal.rpow_lt_top_iff_of_pos (by positivity)]
      exact hx
    have HH := ENNReal.rpow_le_rpow (hB F hmf hLf) hp.le
    unfold actualOutputLp at HH
    rw [actualInputLp_moment F hp.le,ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ← ENNReal.rpow_mul,← ENNReal.rpow_mul,show 1/p*p=1 by field_simp [hp.ne'],ENNReal.rpow_one,ENNReal.rpow_one] at HH
    simpa [O,g,F,actualLabelPositive_frame_point] using HH
  have H := lintegral_mono_ae HP
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne,
    show S=thinFrameSlab L from rfl,thinFrame_slab_mass_exact L O hO,thinFrame_slab_mass_exact L g hg] at H
  have H' : c*(∫⁻ x,O x)≤c*((ENNReal.ofReal K)^p*(∫⁻ x,g x)) := by
    simpa only [c,mul_left_comm] using H
  have HH := ENNReal.rpow_le_rpow ((ENNReal.mul_le_mul_left hc hct).mp H') (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [hp.ne'],
    ENNReal.rpow_one] at HH
  rw [actualInputLp_moment f hp.le]
  exact HH

end
end R411
