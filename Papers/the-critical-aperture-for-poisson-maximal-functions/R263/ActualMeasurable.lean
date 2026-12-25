import R263.ActualContinuity
import R263.PaperTheorem
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma coneMax_witness {d:ℕ} {α:ℝ} {f:Space d→ℂ} {x:Space d} {c:ℝ≥0∞}
    (h:c<coneMax α f x):
    ∃t:ℝ,0<t ∧ ∃y:Space d,radius (y-x)≤α*t ∧ c<‖poissonP t f y‖ₑ := by
  unfold coneMax at h
  obtain ⟨t,ht⟩:=lt_iSup_iff.mp h
  obtain ⟨y,hy⟩:=lt_iSup_iff.mp ht
  split_ifs at hy with h
  · exact ⟨t,h.1,y,h.2,hy⟩
  · exact (not_lt_of_ge (zero_le c) hy).elim

lemma coneMax_open_witness {d:ℕ} {p α:ℝ} (hp:1<p) (hα:0<α) {f:Space d→ℂ}
    (hf:MemLp f (ENNReal.ofReal p) volume) {x:Space d} {c:ℝ≥0∞}
    (h:c<coneMax α f x):
    ∃t:ℝ,0<t ∧ ∃y:Space d,radius (y-x)<α*t ∧ c<‖poissonP t f y‖ₑ := by
  obtain ⟨t,ht,y,hxy,hc⟩:=coneMax_witness h
  have hpair:ContinuousAt (fun s:ℝ=>(s,y)) t := continuousAt_id.prodMk continuousAt_const
  have hC:ContinuousAt (fun s:ℝ=>‖poissonP s f y‖ₑ) t :=
    ((poissonP_continuousAt hp hf (t,y) ht).comp (f:=fun s:ℝ=>(s,y)) hpair).enorm
  have hE:∀ᶠ s:ℝ in 𝓝 t,c<‖poissonP s f y‖ₑ:=hC.eventually (Ioi_mem_nhds hc)
  have hE':∀ᶠ s:ℝ in 𝓝[>] t,c<‖poissonP s f y‖ₑ:=hE.filter_mono nhdsWithin_le_nhds
  have hD:∀ᶠ s:ℝ in 𝓝[>] t,t<s:=self_mem_nhdsWithin
  obtain ⟨s,hs1,hs2⟩:=(hE'.and hD).exists
  exact ⟨s,ht.trans hs2,y,hxy.trans_lt (mul_lt_mul_of_pos_left hs2 hα),hs1⟩

theorem coneMax_lowerSemicontinuous {d:ℕ} {p α:ℝ} (hp:1<p) (hα:0≤α)
    {f:Space d→ℂ} (hf:MemLp f (ENNReal.ofReal p) volume):
    LowerSemicontinuous (coneMax α f) := by
  intro x c h
  by_cases Hα:α=0
  · obtain ⟨t,ht,y,hxy,hc⟩:=coneMax_witness h
    have he:radius (y-x)=0:=le_antisymm (by simpa [Hα] using hxy) (radius_nonneg _)
    have he':y=x:=sub_eq_zero.mp ((radius_eq_zero _).mp he)
    subst y
    have hC:ContinuousAt (fun u:Space d=>‖poissonP t f u‖ₑ) x:=
      ((poissonP_continuousAt hp hf (t,x) ht).comp (continuousAt_const.prodMk continuousAt_id)).enorm
    have hE:∀ᶠ u:Space d in 𝓝 x,c<‖poissonP t f u‖ₑ:=hC.eventually (Ioi_mem_nhds hc)
    exact hE.mono fun u hu=>hu.trans_le (coneMax_lower α f u u ht (by
      rw [sub_self,(radius_eq_zero (0:Space d)).mpr rfl,Hα,zero_mul]))
  · have hα0:0<α:=lt_of_le_of_ne hα (Ne.symm Hα)
    obtain ⟨t,ht,y,hxy,hc⟩:=coneMax_open_witness hp hα0 hf h
    have hC:ContinuousAt (fun u:Space d=>radius (y-u)) x:=
      radius_continuous.continuousAt.comp (continuousAt_const.sub continuousAt_id)
    have hE:∀ᶠ u:Space d in 𝓝 x,radius (y-u)<α*t:=hC.eventually (Iio_mem_nhds hxy)
    exact hE.mono fun u hu=>hc.trans_le (coneMax_lower α f u y ht hu.le)

theorem coneMax_measurable {d:ℕ} {p α:ℝ} (hp:1<p) (hα:0≤α) {f:Space d→ℂ}
    (hf:MemLp f (ENNReal.ofReal p) volume):
    Measurable (coneMax α f) := (coneMax_lowerSemicontinuous hp hα hf).measurable

/-- The defined admissible constants are exactly the constants of the ordinary
strong Lp bound, with the actual Bochner Poisson integral and all real radii. -/
theorem admissible_iff_Lp {d:ℕ} {p α:ℝ} (hp:1<p) (C:ℝ≥0∞):
    admissible d p α C ↔ ∀ f:Space d→ℂ,MemLp f (ENNReal.ofReal p) volume→
      eLpNorm (coneMax α f) (ENNReal.ofReal p) volume≤C*eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0:0<p:=by linarith
  have hP0:ENNReal.ofReal p≠0:=ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hPt:ENNReal.ofReal p≠⊤:=ENNReal.ofReal_ne_top
  have hF (f:Space d→ℂ):
      eLpNorm f (ENNReal.ofReal p) volume=(inputEnergy p f)^(1/p):=by
    rw [eLpNorm_eq_lintegral_rpow_enorm hP0 hPt,ENNReal.toReal_ofReal hp0.le,inputEnergy]
  have hG (f:Space d→ℂ):
      eLpNorm (coneMax α f) (ENNReal.ofReal p) volume=(coneEnergy p α f)^(1/p):=by
    rw [eLpNorm_eq_lintegral_rpow_enorm hP0 hPt,ENNReal.toReal_ofReal hp0.le,coneEnergy]
    simp only [enorm_eq_self]
  have hPower (A:ℝ≥0∞):(A^(1/p))^p=A:=by
    rw [← ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one]
  unfold admissible
  constructor
  · intro h f hf
    rw [hF,hG]
    have H:=ENNReal.rpow_le_rpow (h f hf) (by positivity:0≤1/p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
      show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
    exact H
  · intro h f hf
    have H:=h f hf
    rw [hF,hG] at H
    have J:=ENNReal.rpow_le_rpow H hp0.le
    rw [hPower,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,hPower] at J
    exact J

theorem poissonNorm_eq_strongNorm {d:ℕ} {p α:ℝ} (hp:1<p):
    poissonNorm d p α=sInf {C:ℝ≥0∞|∀ f:Space d→ℂ,MemLp f (ENNReal.ofReal p) volume→
      eLpNorm (coneMax α f) (ENNReal.ofReal p) volume≤C*eLpNorm f (ENNReal.ofReal p) volume} := by
  unfold poissonNorm
  congr 1
  ext C
  exact admissible_iff_Lp hp C

end
end R263
