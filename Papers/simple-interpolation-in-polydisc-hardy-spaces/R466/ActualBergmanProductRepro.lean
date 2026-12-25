import R466.ActualBergmanReproduce
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

def productBergmanConj {d:ℕ} (z w:Fin d→ℂ):ℂ:=∏ j,oneBergmanConj (z j) (w j)

theorem closedPolydisc_eq_pi (d:ℕ) (R:ℝ):closedPolydisc d R=univ.pi (fun _:Fin d=>closedBall (0:ℂ) R):=by
  ext x
  simp [closedPolydisc,Set.mem_pi,dist_zero_right]

theorem polydisc_eq_pi (d:ℕ) (R:ℝ):polydisc d R=univ.pi (fun _:Fin d=>ball (0:ℂ) R):=by
  ext x
  simp [polydisc,Set.mem_pi,dist_zero_right]

theorem closedPolydisc_compact (d:ℕ) (R:ℝ):IsCompact (closedPolydisc d R):=by
  rw [closedPolydisc_eq_pi]
  exact isCompact_univ_pi (fun _=>isCompact_closedBall _ _)

instance bergmanMeasure_finiteCompacts (d:ℕ):IsFiniteMeasureOnCompacts (bergmanMeasure d):=by
  unfold bergmanMeasure
  infer_instance

theorem productBergmanConj_continuousOn {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1) :
    ContinuousOn (productBergmanConj z) (closedPolydisc d 1):=by
  apply continuousOn_finset_prod _
  intro j hj
  exact (oneBergmanConj_continuousOn _ (hz j)).comp (continuous_apply j).continuousOn
    (fun w hw=>by simpa [dist_zero_right] using hw j)

theorem productBergmanConj_integrableOn {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR: R<1) (z:Fin d→ℂ) (hz:z∈polydisc d 1) :
    IntegrableOn (fun w=>productBergmanConj z w*f w) (closedPolydisc d R) (bergmanMeasure d):=by
  apply ContinuousOn.integrableOn_compact (closedPolydisc_compact d R)
  have h1:closedPolydisc d R⊆closedPolydisc d 1:=fun w hw j=>(hw j).trans hR.le
  have h2:closedPolydisc d R⊆polydisc d 1:=fun w hw j=>(hw j).trans_lt hR
  exact ((productBergmanConj_continuousOn z hz).mono h1).mul (hf.1.mono h2)

theorem integral_product_split {n:ℕ} (μs:Fin (n+1)→Measure ℂ) [∀ i,SigmaFinite (μs i)]
    (F:(Fin (n+1)→ℂ)→ℂ) (hf:Integrable F (Measure.pi μs)) :
    (∫ x,F x ∂Measure.pi μs) =
      ∫ a, (∫ y:Fin n→ℂ,F (Fin.cons a y) ∂Measure.pi (fun j=>μs j.succ)) ∂μs 0 := by
  let P := (measurePreserving_piFinSuccAbove μs 0).symm
  rw [←P.integral_comp']
  have hi := (P.integrable_comp hf.aestronglyMeasurable).mpr hf
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq] at hi ⊢
  exact integral_prod _ hi

/-- True closed product-disk area reproducing identity, not assumed from Hardy. -/
theorem actual_product_bergman_radius {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR:0<R) (hR1:R<1) (z:Fin d→ℂ) (hz:z∈polydisc d 1) :
    (∫ w in closedPolydisc d R,productBergmanConj z w*f w ∂bergmanMeasure d) =
      (↑(R^2):ℂ)^d*f (fun j=>(↑(R^2):ℂ)*z j) := by
  induction d with
  | zero=>
    have hU:closedPolydisc 0 R=univ:=by ext x;simp [closedPolydisc]
    have H:∀ w:Fin 0→ℂ,f w=f (fun j=>(↑(R^2):ℂ)*z j):=fun w=>congrArg f (Subsingleton.elim _ _)
    simp [hU,productBergmanConj,bergmanMeasure,H,Measure.pi_empty_univ,Measure.real]
  | succ n ih=>
    let F:=fun w=>productBergmanConj z w*f w
    let μs:Fin (n+1)→Measure ℂ:=fun _=>areaMeasure.restrict (closedBall 0 R)
    have hI:Integrable F (Measure.pi μs):=by
      have H:=productBergmanConj_integrableOn f hf R hR1 z hz
      rw [closedPolydisc_eq_pi,bergmanMeasure,IntegrableOn,Measure.restrict_pi_pi] at H
      exact H
    unfold bergmanMeasure
    rw [closedPolydisc_eq_pi,Measure.restrict_pi_pi,integral_product_split _ F hI]
    let zt:=Fin.tail z
    let aT:Fin n→ℂ:=fun j=>(↑(R^2):ℂ)*zt j
    have hAT:aT∈polydisc n 1:=by
      intro j
      have h:=hz j.succ
      unfold aT zt Fin.tail
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (z j.succ)]
    have hInner:∀ a∈closedBall (0:ℂ) R,
        (∫ y:Fin n→ℂ,F (Fin.cons a y) ∂Measure.pi (fun j=>μs j.succ)) =
          oneBergmanConj (z 0) a*((↑(R^2):ℂ)^n*f (Fin.cons a aT)):=by
      intro a ha
      have ha1:‖a‖<1:=lt_of_le_of_lt (by simpa [dist_zero_right] using ha) hR1
      have H:=ih (fun y=>f (Fin.cons a y)) (analytic_slice_tail f hf a ha1) zt (fun j=>hz j.succ)
      rw [closedPolydisc_eq_pi,bergmanMeasure,Measure.restrict_pi_pi] at H
      calc
        _=∫ y:Fin n→ℂ,oneBergmanConj (z 0) a*(productBergmanConj zt y*f (Fin.cons a y)) ∂Measure.pi (fun j=>μs j.succ):=by
          apply integral_congr_ae
          filter_upwards with y
          unfold F productBergmanConj zt
          rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
          simp only [Fin.cons_succ,Fin.tail]
        _=_:=by rw [integral_const_mul]; exact congrArg (fun t=>oneBergmanConj (z 0) a*t) H
    have hOuter:(∫ a,(∫ y:Fin n→ℂ,F (Fin.cons a y) ∂Measure.pi (fun j=>μs j.succ)) ∂μs 0)=
       ∫ a in closedBall 0 R,oneBergmanConj (z 0) a*((↑(R^2):ℂ)^n*f (Fin.cons a aT)) ∂areaMeasure:=by
      apply setIntegral_congr_fun measurableSet_closedBall hInner
    rw [hOuter]
    have he:(∫ a in closedBall 0 R,oneBergmanConj (z 0) a*((↑(R^2):ℂ)^n*f (Fin.cons a aT)) ∂areaMeasure)=
      (↑(R^2):ℂ)^n*(∫ a in closedBall 0 R,oneBergmanConj (z 0) a*f (Fin.cons a aT) ∂areaMeasure):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with a
      ring
    rw [he,actual_bergman_radius (fun a=>f (Fin.cons a aT)) R hR hR1 (z 0) (hz 0)
      (analytic_slice_head f hf aT hAT),pow_succ (↑(R^2):ℂ) n,←mul_assoc]
    congr 2
    funext j
    cases j using Fin.cases <;> rfl

theorem productBergmanConj_bound {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1) :
    ∃ C:ℝ,0<C ∧ ∀ w∈polydisc d 1,‖productBergmanConj z w‖≤C:=by
  let C:=∏ j,((1-‖z j‖)⁻¹)^2
  have hC:0<C:=Finset.prod_pos (fun j _=>pow_pos (inv_pos.mpr (sub_pos.mpr (hz j))) _)
  refine ⟨C,hC,?_⟩
  intro w hw
  unfold C productBergmanConj
  rw [norm_prod]
  apply Finset.prod_le_prod (fun j _=>norm_nonneg _)
  intro j hj
  have H:=norm_le_norm_add_norm_sub' (1:ℂ) (z j*(starRingEnd ℂ) (w j))
  rw [norm_one,norm_mul,Complex.norm_conj] at H
  have hD:1-‖z j‖≤‖1-z j*(starRingEnd ℂ) (w j)‖:=by
    have Hmul:‖z j‖*‖w j‖≤‖z j‖:=mul_le_of_le_one_right (norm_nonneg _) (hw j).le
    linarith
  unfold oneBergmanConj
  rw [norm_pow,norm_inv]
  exact pow_le_pow_left₀ (norm_nonneg _ |> inv_nonneg.mpr) ((inv_le_inv₀ (lt_of_lt_of_le (sub_pos.mpr (hz j)) hD)
    (sub_pos.mpr (hz j))).mpr hD) _

/-- Full actual product Bergman reproduction for every area-integrable
analytic f. Exhaust closed radii; no boundary regularity premise. -/
theorem actual_product_bergman {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (hi:IntegrableOn f (polydisc d 1) (bergmanMeasure d))
    (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    (∫ w in polydisc d 1,productBergmanConj z w*f w ∂bergmanMeasure d)=f z:=by
  obtain ⟨C,hC,hB⟩:=productBergmanConj_bound z hz
  have hKI:IntegrableOn (fun w=>productBergmanConj z w*f w) (polydisc d 1) (bergmanMeasure d):=by
    apply (hi.norm.const_mul C).mono'
    · exact (((productBergmanConj_continuousOn z hz).mono (fun w hw j=>(hw j).le)).mul hf.1).aestronglyMeasurable
        (polydisc_isOpen d 1).measurableSet
    · filter_upwards [ae_restrict_mem (polydisc_isOpen d 1).measurableSet] with w hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB w hw) (norm_nonneg _)
  let R:ℕ→ℝ:=fun n=>1-(1/((n:ℝ)+2))
  have hR:∀ n,0<R n∧R n<1:=fun n=>by
    have H:0<((n:ℝ)+2):=by positivity
    have H1:1/((n:ℝ)+2)<1:=(div_lt_one H).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact ⟨by dsimp [R];linarith,by dsimp [R];linarith [one_div_pos.mpr H]⟩
  have hRt:Tendsto R atTop (nhds 1):=by
    have H:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [R,one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp H)
  have hRm:Monotone R:=by
    intro m n h
    unfold R
    have hm:0<(m:ℝ)+2:=by positivity
    have hn:0<(n:ℝ)+2:=by positivity
    have H:=one_div_le_one_div_of_le hm (show (m:ℝ)+2≤(n:ℝ)+2 by exact add_le_add_right (by exact_mod_cast h) _)
    linarith
  have hUnion:(⋃ n,closedPolydisc d (R n))=polydisc d 1:=by
    ext w
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩ j
      exact (hn j).trans_lt (hR n).2
    · intro hw
      obtain ⟨s,hs0,hs1,hs⟩:=polydisc_member_uniform_radius w hw
      have ha:= (tendsto_order.mp hRt).1 s hs1
      obtain ⟨n,hn⟩:=ha.exists
      exact ⟨n,fun j=>(hs j).trans hn.le⟩
  have hsem:∀ n,MeasurableSet (closedPolydisc d (R n)):=fun n=>(closedPolydisc_compact d (R n)).measurableSet
  have hsm:Monotone (fun n=>closedPolydisc d (R n)):=fun m n hm w hw j=>(hw j).trans (hRm hm)
  have H:=tendsto_setIntegral_of_monotone hsem hsm (by rwa [hUnion])
  rw [hUnion] at H
  have he:∀ n,(∫ w in closedPolydisc d (R n),productBergmanConj z w*f w ∂bergmanMeasure d)=
    (↑((R n)^2):ℂ)^d*f (fun j=>(↑((R n)^2):ℂ)*z j):=
    fun n=>actual_product_bergman_radius f hf _ (hR n).1 (hR n).2 z hz
  simp_rw [he] at H
  have hza:∀ n,(fun j=>(↑((R n)^2):ℂ)*z j)∈polydisc d 1:=fun n j=>by
    change ‖(↑((R n)^2):ℂ)*z j‖<1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [(hR n).1,(hR n).2,hz j,norm_nonneg (z j)]
  have hLimA:Tendsto (fun n:ℕ=>(↑((R n)^2):ℂ)) atTop (nhds 1):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hRt.pow 2)
  have hLimZ:Tendsto (fun n=>fun j=>(↑((R n)^2):ℂ)*z j) atTop (nhds z):=by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa using hLimA.mul_const (z j)
  have hLimF:Tendsto (fun n=>f (fun j=>(↑((R n)^2):ℂ)*z j)) atTop (nhds (f z)):=
    hf.1.continuousAt ((polydisc_isOpen d 1).mem_nhds hz) |>.tendsto.comp hLimZ
  have hLim:Tendsto (fun n=>(↑((R n)^2):ℂ)^d*f (fun j=>(↑((R n)^2):ℂ)*z j)) atTop (nhds (f z)):=by
    simpa using (hLimA.pow d).mul hLimF
  exact tendsto_nhds_unique H hLim
end
end R466
