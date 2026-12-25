import R248.ActualIntervalPoincare

/-! Dimension-free tensorization of the true interval Poincare inequality.
The conditional averages are actual uniform-coordinate integrals, and
their derivatives are justified by bounded dominated differentiation. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem coordLine_shift_add {d:ℕ} (x:R245.HeatSpace d) (i:Fin d) (h k:ℝ):
    R245.coordLine (R245.coordLine x i h) i k=R245.coordLine x i (h+k):=by
  funext j
  by_cases hj:j=i <;> simp [R245.coordLine,hj] <;> ring

theorem coordDeriv_at_shift {d:ℕ} {f D:R245.HeatSpace d→ℝ} {i:Fin d}
    (hD:CoordDeriv i f D) (x:R245.HeatSpace d) (h:ℝ):
    HasDerivAt (fun k=>f (R245.coordLine x i k)) (D (R245.coordLine x i h)) h:=by
  have H:=hD (R245.coordLine x i h)
  simp_rw [coordLine_shift_add] at H
  have HH:=H.comp_of_eq h ((hasDerivAt_id h).sub_const h) (by simp)
  convert HH using 1
  · funext y
    simp only [Function.comp_def,id_eq]
    rw [show h+(y-h)=y by ring]
  · ring

theorem splitCoord_other_shift {n:ℕ} (i:Fin (n+1)) (j:Fin n) (s h:ℝ) (v:R245.HeatSpace n):
    R245.coordLine ((splitCoord i).symm (s,v)) (i.succAbove j) h=
      (splitCoord i).symm (s,R245.coordLine v j h):=by
  apply funext
  rw [i.forall_iff_succAbove]
  constructor
  · simp [R245.coordLine,Ne.symm (Fin.succAbove_ne i j),splitCoord_symm_same]
  · intro l
    by_cases hl:l=j
    · subst l;simp [R245.coordLine_same,splitCoord_symm_other]
    · have hne:i.succAbove l≠i.succAbove j:=fun he=>hl (Fin.succAbove_right_injective he)
      simp [R245.coordLine,hne,hl,splitCoord_symm_other]

def cubeSectionMean {n:ℕ} (i:Fin (n+1)) (f:R245.HeatSpace (n+1)→ℝ) (v:R245.HeatSpace n):ℝ:=
    ∫ s:ℝ,f ((splitCoord i).symm (s,v)) ∂intervalProb

theorem cubeSectionMean_measurable {n:ℕ} (i:Fin (n+1)) {f:R245.HeatSpace (n+1)→ℝ} (hf:Measurable f):
    Measurable (cubeSectionMean i f):=by
  have H:Measurable (fun p:R245.HeatSpace n×ℝ=>f ((splitCoord i).symm (p.2,p.1))):=
    hf.comp ((splitCoord i).symm.measurable.comp (measurable_snd.prodMk measurable_fst))
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem cubeSectionMean_abs_le {n:ℕ} (i:Fin (n+1)) {f:R245.HeatSpace (n+1)→ℝ} (hf:Measurable f)
    {M:ℝ} (hM:0≤M) (hb:∀ x,|f x|≤M) (v:R245.HeatSpace n):|cubeSectionMean i f v|≤M:=by
  exact bounded_prob_mean_abs_le (hf.comp ((splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const))) hM (fun _=>hb _)

theorem cubeSectionMean_coordDeriv {n:ℕ} (i:Fin (n+1)) (j:Fin n)
    {f D:R245.HeatSpace (n+1)→ℝ} (hf:Measurable f) (hD:Measurable D)
    {M B:ℝ} (hM:0≤M) (hB:0≤B) (hb:∀ x,|f x|≤M) (hDb:∀ x,|D x|≤B)
    (hder:CoordDeriv (i.succAbove j) f D):
    CoordDeriv j (cubeSectionMean i f) (cubeSectionMean i D):=by
  intro v
  let G:=fun h (s:ℝ)=>f ((splitCoord i).symm (s,R245.coordLine v j h))
  let G':=fun h (s:ℝ)=>D ((splitCoord i).symm (s,R245.coordLine v j h))
  have hm:∀ u:ℝ,Measurable (G u):=fun u=>hf.comp ((splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hm':∀ u:ℝ,Measurable (G' u):=fun u=>hD.comp ((splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hd:∀ u s:ℝ,HasDerivAt (fun h=>G h s) (G' u s) u:=by
    intro u s
    have H:=coordDeriv_at_shift hder ((splitCoord i).symm (s,v)) u
    simpa only [G,G',splitCoord_other_shift] using H
  obtain ⟨_,H⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=intervalProb)
      (F:=G) (F':=G') (x₀:=0) (bound:=fun _=>B) zero_lt_one
      (Eventually.of_forall fun u=>(hm u).aestronglyMeasurable)
      (bounded_prob_integrable (hm 0) hM (fun _=>hb _)) (hm' 0).aestronglyMeasurable
      (Eventually.of_forall fun s u _=>by rw [Real.norm_eq_abs];exact hDb _)
      (integrable_const B) (Eventually.of_forall fun s u _=>hd u s)
  simpa only [G,G',cubeSectionMean,R245.coordLine_zero] using H

theorem cubeProb_section_integral {n:ℕ} (i:Fin (n+1)) {f:R245.HeatSpace (n+1)→ℝ}
    (hf:Measurable f) {M:ℝ} (hM:0≤M) (hb:∀ x,|f x|≤M):
    ∫ x,f x ∂cubeProb (n+1)=∫ v,cubeSectionMean i f v ∂cubeProb n:=by
  let E:=splitCoord i
  have H:Integrable (fun p:ℝ×R245.HeatSpace n=>f (E.symm p)) (intervalProb.prod (cubeProb n)):=
    bounded_prob_integrable (hf.comp E.symm.measurable) hM (fun _=>hb _)
  rw [←(cubeProb_split i).symm.integral_comp E.symm.measurableEmbedding f,integral_prod_symm _ H]
  exact rfl

theorem cubeSectionMean_jensen_integral {n:ℕ} (i:Fin (n+1)) {f:R245.HeatSpace (n+1)→ℝ}
    (hf:Measurable f) {M:ℝ} (hM:0≤M) (hb:∀ x,|f x|≤M):
    ∫ v,(cubeSectionMean i f v)^2 ∂cubeProb n≤∫ x,f x^2 ∂cubeProb (n+1):=by
  rw [cubeProb_section_integral i (hf.pow_const (2:ℕ)) (sq_nonneg M)
    (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)]
  have h1:=bounded_prob_integrable (μ:=cubeProb n) ((cubeSectionMean_measurable i hf).pow_const (2:ℕ)) (sq_nonneg M)
    (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (cubeSectionMean_abs_le i hf hM hb v) 2)
  have h2:=bounded_prob_integrable (μ:=cubeProb n) (cubeSectionMean_measurable i (hf.pow_const (2:ℕ))) (sq_nonneg M)
    (cubeSectionMean_abs_le i (hf.pow_const (2:ℕ)) (sq_nonneg M) (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2))
  apply integral_mono h1 h2
  intro v
  exact probability_Jensen_square (μ:=intervalProb)
    (hf.comp ((splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const))) hM (fun _=>hb _)

theorem cube_poincare (d:ℕ) (f:R245.HeatSpace d→ℝ) (D:Fin d→R245.HeatSpace d→ℝ)
    (hf:Measurable f) (hD:∀ i,Measurable (D i)) (M B:ℝ) (hM:0≤M) (hB:0≤B)
    (hb:∀ x,|f x|≤M) (hDb:∀ i x,|D i x|≤B)
    (hder:∀ i,CoordDeriv i f (D i)):
    realVariance (cubeProb d) f≤4*∑ i:Fin d,∫ x,D i x^2 ∂cubeProb d:=by
  induction d with
  | zero =>
    have he:f=(fun _=>f 0):=funext fun x=>congrArg f (Subsingleton.elim x 0)
    rw [he]
    simp [realVariance]
  | succ n ih =>
    let i:Fin (n+1):=0
    let E:=splitCoord i
    let F:=cubeSectionMean i f
    let D':Fin n→R245.HeatSpace n→ℝ:=fun j=>cubeSectionMean i (D (i.succAbove j))
    have hF:=cubeSectionMean_measurable i hf
    have hFbd:=cubeSectionMean_abs_le i hf hM hb
    have hD' (j:Fin n):Measurable (D' j):=cubeSectionMean_measurable i (hD _)
    have hD'bd (j:Fin n):∀ v,|D' j v|≤B:=cubeSectionMean_abs_le i (hD _) hB (hDb _)
    have hD'der (j:Fin n):CoordDeriv j F (D' j):=
      cubeSectionMean_coordDeriv i j hf (hD _) hM hB hb (hDb _) (hder _)
    have hInd:=ih F D' hF hD' hFbd hD'bd hD'der
    have hDec:realVariance (cubeProb (n+1)) f=
        (∫ v,realVariance intervalProb (fun s=>f (E.symm (s,v))) ∂cubeProb n)+realVariance (cubeProb n) F:=by
      have hf2:∀ x,|f x^2|≤M^2:=fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      unfold realVariance
      rw [cubeProb_section_integral i (hf.pow_const (2:ℕ)) (sq_nonneg M) hf2,cubeProb_section_integral i hf hM hb]
      have hA:=bounded_prob_integrable (μ:=cubeProb n) (cubeSectionMean_measurable i (hf.pow_const (2:ℕ))) (sq_nonneg M)
        (cubeSectionMean_abs_le i (hf.pow_const (2:ℕ)) (sq_nonneg M) hf2)
      have hB2:=bounded_prob_integrable (μ:=cubeProb n) (hF.pow_const (2:ℕ)) (sq_nonneg M)
        (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hFbd v) 2)
      change _=(∫ v,cubeSectionMean i (fun x=>f x^2) v-F v^2 ∂cubeProb n)+_
      rw [integral_sub hA hB2];ring
    have hOne:(∫ v,realVariance intervalProb (fun s=>f (E.symm (s,v))) ∂cubeProb n)≤
      4*(∫ x,D i x^2 ∂cubeProb (n+1)):=by
      have hff:∀ x,|f x^2|≤M^2:=fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      have hdd:∀ x,|(D i x)^2|≤B^2:=fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hDb i x) 2
      rw [cubeProb_section_integral i ((hD i).pow_const (2:ℕ)) (sq_nonneg B) hdd,←integral_const_mul]
      have hA:=bounded_prob_integrable (μ:=cubeProb n) (cubeSectionMean_measurable i (hf.pow_const (2:ℕ))) (sq_nonneg M)
        (cubeSectionMean_abs_le i (hf.pow_const (2:ℕ)) (sq_nonneg M) hff)
      have hB2:=bounded_prob_integrable (μ:=cubeProb n) (hF.pow_const (2:ℕ)) (sq_nonneg M)
        (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hFbd v) 2)
      have hI:Integrable (fun v=>realVariance intervalProb (fun s=>f (E.symm (s,v)))) (cubeProb n):=hA.sub hB2
      have hJ:=bounded_prob_integrable (μ:=cubeProb n) (cubeSectionMean_measurable i ((hD i).pow_const (2:ℕ))) (sq_nonneg B)
        (cubeSectionMean_abs_le i ((hD i).pow_const (2:ℕ)) (sq_nonneg B) hdd)
      apply integral_mono hI (hJ.const_mul 4)
      intro v
      exact interval_poincare
        (hf.comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const)))
        ((hD i).comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const)))
        hM hB (fun _=>hb _) (fun _=>hDb i _) (fun s=>coordDeriv_section (hder i) v s)
    have hRest:∑ j:Fin n,∫ v,D' j v^2 ∂cubeProb n≤
        ∑ j:Fin n,∫ x,D (i.succAbove j) x^2 ∂cubeProb (n+1):=
      Finset.sum_le_sum (fun j _=>cubeSectionMean_jensen_integral i (hD _) hB (hDb _))
    rw [hDec,Fin.sum_univ_succAbove _ i]
    exact (add_le_add hOne (hInd.trans (mul_le_mul_of_nonneg_left hRest (by norm_num)))).trans_eq (by ring)

end
end R248.Actual
