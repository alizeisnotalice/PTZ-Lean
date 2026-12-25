import R366.CriticalRangeReceiver
namespace R366
open Set Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Nonzero scalar rescaling cannot convert an ambiguous signal into a
unique one, for any complex linear measurement. -/
lemma criticalScale_nonunique {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S:H→L[ℂ] SampleLp) {f:H} (hf:f∉uniquenessSet (fun f k=>S f k)) {a:ℂ} (ha:a≠0) :
    a•f∉uniquenessSet (fun f k=>S f k) := by
  intro h
  apply hf
  intro g hmod
  obtain ⟨w,hw,he⟩:=h (a•g) (fun k=>by
    change ‖S (a•g) k‖=‖S (a•f) k‖
    rw [sample_smul,sample_smul,norm_mul,norm_mul]
    exact congrArg (fun z=>‖a‖*z) (hmod k))
  refine ⟨w,hw,?_⟩
  calc
    g=a⁻¹•(a•g) := by rw [smul_smul,inv_mul_cancel₀ ha,one_smul]
    _=a⁻¹•(w•(a•f)) := by rw [he]
    _=w•f := by
      simp only [smul_smul]
      rw [show a⁻¹*(w*a)=w*(a⁻¹*a) by ring,inv_mul_cancel₀ ha,mul_one]

theorem criticalRange_small_ambiguous {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) (f:H)
    (r:ℝ) (hr:0 < r) :
    ∃ g∈Metric.ball f r,g∉uniquenessSet (fun f k=>S f k) := by
  classical
  by_cases hf:f=0
  · subst f
    obtain ⟨u,hu,hU⟩:=criticalRange_nonzero_unique R
    obtain ⟨v,hv,hAmb⟩:=criticalRange_small_ambiguous_nonzero R hu 1 one_pos
    let ε:ℝ:=r/(2*(‖v‖+1))
    have hε:0 < ε:=by dsimp[ε];positivity
    refine ⟨(ε:ℂ)•v,?_,criticalScale_nonunique S hAmb (Complex.ofReal_ne_zero.mpr hε.ne')⟩
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_of_nonneg hε.le]
    dsimp[ε]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < 2*(‖v‖+1))]
    nlinarith [mul_nonneg hr.le (norm_nonneg v)]
  · exact criticalRange_small_ambiguous_nonzero R hf r hr

/-- All critical-density classification and topology are deduced from
the actual finite-perturbation/Abel range, not assumed. -/
theorem criticalRange_classification {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) :
    IsClosed (uniquenessSet (fun f k=>S f k)) ∧
      IsNowhereDense (uniquenessSet (fun f k=>S f k)) ∧
      (0:H)∈uniquenessSet (fun f k=>S f k) ∧
      (∃ f:H,f≠0 ∧ f∈uniquenessSet (fun f k=>S f k)) ∧
      (∀ f:H,f∈uniquenessSet (fun f k=>S f k)↔∃ j,DominantAt (fun k=>S f k) j) := by
  have hClosed:=criticalRange_unique_closed R
  refine ⟨hClosed,?_,?_,criticalRange_nonzero_unique R,criticalRange_unique_iff R⟩
  · rw [IsNowhereDense,hClosed.closure_eq]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have H:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
    obtain ⟨r,hr,hB⟩:=H
    obtain ⟨g,hg,hnot⟩:=criticalRange_small_ambiguous R f r hr
    exact hnot (hB hg)
  · rw [criticalRange_unique_iff R]
    refine ⟨(0,0),?_⟩
    simp [DominantAt,sample_zero,summable_zero]
end
end R366
