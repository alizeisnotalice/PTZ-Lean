import AcuteSets.TailIntegrability

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- Exact selected interval in exterior distance s; this is the original
I_out integrand with η=s−h. -/
def outBand (t h b r : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo h (h+b*r),Qe t s

/-- Exact selected interval in interior distance u, equivalent by
η=h−u to the original I_in integrand. -/
def inBand (t h b r : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo (h-min h (b*max (r-h) 0)) h,Qe t u

theorem outBand_measurable (t h : ℝ) : Measurable (fun p : ℝ×ℝ=>outBand t h p.1 p.2) := by
  let A : Set ((ℝ×ℝ)×ℝ) := {p | h<p.2 ∧ p.2<h+p.1.1*p.1.2}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.add ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst))))
  have hm := ((Qe_measurable t).comp measurable_snd |>.indicator hA).lintegral_prod_right' (ν:=(volume : Measure ℝ))
  have he : (fun p : ℝ×ℝ=>∫⁻ s,A.indicator (fun p=>Qe t p.2) (p,s))=
      fun p=>outBand t h p.1 p.2 := by
    funext p
    unfold outBand
    rw [←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro s
    by_cases hs : s∈Ioo h (h+p.1*p.2)
    · rw [indicator_of_mem hs,indicator_of_mem (show (p,s)∈A from hs)]
    · rw [indicator_of_notMem hs,indicator_of_notMem (show (p,s)∉A from hs)]
  change Measurable (fun p : ℝ×ℝ=>∫⁻ s : ℝ,A.indicator (fun p=>Qe t p.2) (p,s)) at hm
  rw [he] at hm
  exact hm

theorem inBand_measurable (t h : ℝ) : Measurable (fun p : ℝ×ℝ=>inBand t h p.1 p.2) := by
  let A : Set ((ℝ×ℝ)×ℝ) := {p | h-min h (p.1.1*max (p.1.2-h) 0)<p.2 ∧ p.2<h}
  have hm1 : Measurable (fun p : (ℝ×ℝ)×ℝ=>h-min h (p.1.1*max (p.1.2-h) 0)) := by fun_prop
  have hA : MeasurableSet A := (measurableSet_lt hm1 measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)
  have hm := ((Qe_measurable t).comp measurable_snd |>.indicator hA).lintegral_prod_right' (ν:=(volume : Measure ℝ))
  have he : (fun p : ℝ×ℝ=>∫⁻ s,A.indicator (fun p=>Qe t p.2) (p,s))=
      fun p=>inBand t h p.1 p.2 := by
    funext p
    unfold inBand
    rw [←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro s
    by_cases hs : s∈Ioo (h-min h (p.1*max (p.2-h) 0)) h
    · rw [indicator_of_mem hs,indicator_of_mem (show (p,s)∈A from hs)]
    · rw [indicator_of_notMem hs,indicator_of_notMem (show (p,s)∉A from hs)]
  change Measurable (fun p : ℝ×ℝ=>∫⁻ s : ℝ,A.indicator (fun p=>Qe t p.2) (p,s)) at hm
  rw [he] at hm
  exact hm

theorem excludedMass_ofReal (ρ d r : ℝ) : ENNReal.ofReal (excludedMass ρ d r)=volume (excludedSet ρ d r) :=
  ENNReal.ofReal_toReal (excludedSet_finite ρ d r)

/-- Holding the distance fixed, integrating every excluded threshold f
gives exactly its genuine excluded Lebesgue length. -/
theorem excludedMass_lintegral (ρ d r : ℝ) (q : ℝ≥0∞) :
    ∫⁻ f in Icc (1/2:ℝ) ρ,(if d<apertureBeta f*r then q else 0)=
      q*ENNReal.ofReal (excludedMass ρ d r) := by
  let A : Set ℝ := {f | d<apertureBeta f*r}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (apertureBeta_measurable.mul_const _)
  change ∫⁻ f in Icc (1/2:ℝ) ρ,A.indicator (fun _=>q) f=_
  rw [lintegral_indicator hA,Measure.restrict_restrict hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    excludedMass_ofReal]
  have he : A∩Icc (1/2:ℝ) ρ=excludedSet ρ d r := by ext f; exact and_comm
  rw [he]

/-- Outer exclusion layer Tonelli identity in the literal distance
coordinate. No endpoint count or probabilistic approximation is used. -/
theorem outer_exclusion_tonelli (ρ t h r : ℝ) (hh : 0<h) :
    (∫⁻ s : ℝ in Ioi 0,if h<s then Qe t s*ENNReal.ofReal (excludedMass ρ (s-h) r) else 0)=
      ∫⁻ f in Icc (1/2:ℝ) ρ,outBand t h (apertureBeta f) r := by
  let A : Set (ℝ×ℝ) := {p | h<p.1 ∧ p.1-h<apertureBeta p.2*r}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (measurable_fst.sub measurable_const) ((apertureBeta_measurable.comp measurable_snd).mul_const r))
  let F := A.indicator (fun p=>Qe t p.1)
  have hF : Measurable F := ((Qe_measurable t).comp measurable_fst).indicator hA
  have hTon := setLIntegral_prod (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))
    (s:=Ioi 0) (t:=Icc (1/2) ρ) F hF.aemeasurable
  have hTon' := setLIntegral_prod_symm (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))
    (s:=Ioi 0) (t:=Icc (1/2) ρ) F hF.aemeasurable
  have h1 (s : ℝ) : (∫⁻ f in Icc (1/2:ℝ) ρ,F (s,f))=
      if h<s then Qe t s*ENNReal.ofReal (excludedMass ρ (s-h) r) else 0 := by
    by_cases hs : h<s
    · rw [if_pos hs,←excludedMass_lintegral]
      apply lintegral_congr
      intro f
      change F (s,f)=if s-h<apertureBeta f*r then Qe t s else 0
      by_cases hf : s-h<apertureBeta f*r
      · rw [if_pos hf];exact indicator_of_mem (show (s,f)∈A from ⟨hs,hf⟩) _
      · rw [if_neg hf];exact indicator_of_notMem (show (s,f)∉A from fun h=>hf h.2) _
    · rw [if_neg hs]
      have he (f : ℝ) : F (s,f)=0 := indicator_of_notMem (show (s,f)∉A from fun h=>hs h.1) _
      simp_rw [he];rw [lintegral_zero]
  have h2 (f : ℝ) : (∫⁻ s : ℝ in Ioi 0,F (s,f))=outBand t h (apertureBeta f) r := by
    let B := Ioo h (h+apertureBeta f*r)
    have he : (fun s=>F (s,f))=B.indicator (Qe t) := by
      funext s
      by_cases hs : s∈B
      · rw [indicator_of_mem hs]
        exact indicator_of_mem (show (s,f)∈A from ⟨hs.1,by linarith [hs.2]⟩) _
      · rw [indicator_of_notMem hs]
        exact indicator_of_notMem (show (s,f)∉A from fun h=>hs ⟨h.1,by linarith [h.2]⟩) _
    rw [he,lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show B⊆Ioi 0 from fun _ hx=>hh.trans hx.1)]
    rfl
  simp_rw [h1] at hTon
  simp_rw [h2] at hTon'
  exact hTon.symm.trans hTon'

/-- Inner exclusion layer identity: after excluding u<h and fixing the
actual radius r, the surviving interval is exactly the original
min(h,β(f)(r−h)_+) length. -/
theorem inner_exclusion_tonelli (ρ t h r : ℝ) (hh : 0<h) :
    (∫⁻ u : ℝ in Ioo 0 r,if u<h then Qe t u*ENNReal.ofReal (excludedMass ρ (h-u) (max (r-h) 0)) else 0)=
      ∫⁻ f in Icc (1/2:ℝ) ρ,inBand t h (apertureBeta f) r := by
  let a := max (r-h) 0
  let A : Set (ℝ×ℝ) := {p | p.1<h ∧ h-p.1<apertureBeta p.2*a}
  have hA : MeasurableSet A := (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt (measurable_const.sub measurable_fst) ((apertureBeta_measurable.comp measurable_snd).mul_const a))
  let F := A.indicator (fun p=>Qe t p.1)
  have hF : Measurable F := ((Qe_measurable t).comp measurable_fst).indicator hA
  have hTon := setLIntegral_prod (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))
    (s:=Ioo 0 r) (t:=Icc (1/2) ρ) F hF.aemeasurable
  have hTon' := setLIntegral_prod_symm (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))
    (s:=Ioo 0 r) (t:=Icc (1/2) ρ) F hF.aemeasurable
  have h1 (u : ℝ) : (∫⁻ f in Icc (1/2:ℝ) ρ,F (u,f))=
      if u<h then Qe t u*ENNReal.ofReal (excludedMass ρ (h-u) a) else 0 := by
    by_cases hu : u<h
    · rw [if_pos hu,←excludedMass_lintegral]
      apply lintegral_congr
      intro f
      by_cases hf : h-u<apertureBeta f*a
      · rw [if_pos hf];exact indicator_of_mem (show (u,f)∈A from ⟨hu,hf⟩) _
      · rw [if_neg hf];exact indicator_of_notMem (show (u,f)∉A from fun h=>hf h.2) _
    · rw [if_neg hu]
      have he (f : ℝ) : F (u,f)=0 := indicator_of_notMem (show (u,f)∉A from fun h=>hu h.1) _
      simp_rw [he];rw [lintegral_zero]
  have h2 (f : ℝ) : (∫⁻ u : ℝ in Ioo 0 r,F (u,f))=inBand t h (apertureBeta f) r := by
    let B := {u : ℝ | u<h ∧ h-u<apertureBeta f*a}
    have hB : MeasurableSet B := (measurableSet_lt measurable_id measurable_const).inter (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
    have he : (fun u=>F (u,f))=B.indicator (Qe t) := by
      funext u
      by_cases hu : u∈B
      · rw [indicator_of_mem hu];exact indicator_of_mem (show (u,f)∈A from hu) _
      · rw [indicator_of_notMem hu];exact indicator_of_notMem (show (u,f)∉A from hu) _
    rw [he,lintegral_indicator hB,Measure.restrict_restrict hB]
    have hset : B∩Ioo 0 r=Ioo (h-min h (apertureBeta f*a)) h := by
      ext u
      have hb : 0≤apertureBeta f*a := mul_nonneg (apertureBeta_nonneg _) (le_max_right _ _)
      change (u<h ∧ h-u<apertureBeta f*a) ∧ (0<u ∧ u<r) ↔ h-min h (apertureBeta f*a)<u ∧ u<h
      by_cases hr : r≤h
      · have ha : a=0 := max_eq_right (sub_nonpos.mpr hr)
        rw [ha,mul_zero,min_eq_right hh.le,sub_zero]
        constructor <;> intro hu <;> exfalso <;> linarith [hu.1,hu.2]
      · have hm : h-min h (apertureBeta f*a)=max 0 (h-apertureBeta f*a) := by
          by_cases hh' : h≤apertureBeta f*a
          · rw [min_eq_left hh',sub_self,max_eq_left (sub_nonpos.mpr hh')]
          · have hh'' := le_of_not_ge hh'
            rw [min_eq_right hh'',max_eq_right (sub_nonneg.mpr hh'')]
        rw [hm,max_lt_iff]
        constructor
        · rintro ⟨⟨hu,hu'⟩,h0,hr'⟩
          exact ⟨⟨h0,by linarith⟩,hu⟩
        · rintro ⟨⟨h0,h1⟩,h2⟩
          exact ⟨⟨h2,by linarith⟩,h0,h2.trans (lt_of_not_ge hr)⟩
    rw [hset]
    rfl
  simp_rw [h1] at hTon
  simp_rw [h2] at hTon'
  exact hTon.symm.trans hTon'

end AcuteSets
