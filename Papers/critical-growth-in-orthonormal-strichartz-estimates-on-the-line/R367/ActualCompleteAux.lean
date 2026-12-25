import R367.ActualFull

-- FILE ActualApproxNumbers
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
universe u v
variable {E:Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F:Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Finite-rank constraint: the range is contained in the span of at most n
actual vectors. This is the usual rank-at-most-n condition. -/
def rankAtMost (B:E→L[ℂ] F) (n:ℕ) : Prop :=
  ∃ s:Finset F,s.card ≤ n ∧ ∀ x,B x∈Submodule.span ℂ (s:Set F)

def approximationSet (A:E→L[ℂ] F) (n:ℕ) : Set ℝ :=
  {r|∃ B:E→L[ℂ] F,rankAtMost B n ∧ r=‖A-B‖}

/-- Zero-based standard approximation characterization of Hilbert singular
values: s(n) is distance in operator norm to rank at most n. -/
def singularApprox (A:E→L[ℂ] F) (n:ℕ) : ℝ := sInf (approximationSet A n)

lemma approximationSet_nonempty (A:E→L[ℂ] F) (n:ℕ) :
    (approximationSet A n).Nonempty := by
  refine ⟨‖A‖,0,⟨∅,by simp,?_⟩,by simp⟩
  intro x
  simp

lemma approximationSet_bddBelow (A:E→L[ℂ] F) (n:ℕ) :
    BddBelow (approximationSet A n) := by
  refine ⟨0,?_⟩
  rintro r ⟨B,hB,rfl⟩
  exact norm_nonneg _

lemma singularApprox_nonneg (A:E→L[ℂ] F) (n:ℕ) : 0 ≤ singularApprox A n := by
  apply le_csInf (approximationSet_nonempty A n)
  rintro r ⟨B,hB,rfl⟩
  exact norm_nonneg _

lemma singularApprox_le_norm (A:E→L[ℂ] F) (n:ℕ) : singularApprox A n ≤ ‖A‖ :=
  csInf_le (approximationSet_bddBelow A n) (by
    refine ⟨0,⟨∅,by simp,?_⟩,by simp⟩
    intro x; simp)

lemma singularApprox_antitone (A:E→L[ℂ] F) : Antitone (singularApprox A) := by
  intro m n hmn
  apply csInf_le_csInf (approximationSet_bddBelow A n) (approximationSet_nonempty A m)
  rintro r ⟨B,⟨s,hs,hBs⟩,rfl⟩
  exact ⟨B,⟨s,hs.trans hmn,hBs⟩,rfl⟩

lemma rankAtMost_comp_project (A:E→L[ℂ] F) (s:Finset E) :
    rankAtMost (A.comp ((Submodule.span ℂ (s:Set E)).subtypeL.comp
      (Submodule.span ℂ (s:Set E)).orthogonalProjection)) s.card := by
  refine ⟨s.image A,(Finset.card_image_le),?_⟩
  intro x
  rw [Finset.coe_image]
  exact Submodule.image_span_subset_span A.toLinearMap (s:Set E)
    ⟨_,((Submodule.span ℂ (s:Set E)).orthogonalProjection x).property,rfl⟩

lemma singularApprox_le_complement (A:E→L[ℂ] F) (s:Finset E) (n:ℕ) (hs:s.card≤n) :
    singularApprox A n ≤ ‖A.comp ((Submodule.span ℂ (s:Set E))ᗮ).subtypeL‖ := by
  let V := Submodule.span ℂ (s:Set E)
  let P := V.subtypeL.comp V.orthogonalProjection
  let R := Vᗮ.subtypeL.comp Vᗮ.orthogonalProjection
  have hP : rankAtMost (A.comp P) n := by
    obtain ⟨q,hq,hq'⟩ := rankAtMost_comp_project A s
    exact ⟨q,hq.trans hs,hq'⟩
  have he : A-A.comp P = (A.comp Vᗮ.subtypeL).comp Vᗮ.orthogonalProjection := by
    ext x
    change A x-A (V.orthogonalProjection x:E) =
      A (Vᗮ.orthogonalProjection x:E)
    rw [V.orthogonalProjection_orthogonal_val, map_sub]
  calc
    _ ≤ ‖A-A.comp P‖ := csInf_le (approximationSet_bddBelow A n) ⟨A.comp P,hP,rfl⟩
    _ = _ := he.symm ▸ rfl
    _ ≤ ‖A.comp Vᗮ.subtypeL‖*‖Vᗮ.orthogonalProjection‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A.comp Vᗮ.subtypeL‖*1 := mul_le_mul_of_nonneg_left Vᗮ.orthogonalProjection_norm_le (norm_nonneg (A.comp Vᗮ.subtypeL))
    _ = _ := mul_one _

/-- A genuine new unit vector perpendicular to all previous test vectors
witnesses approximate singular value n, unless it is already ≤ epsilon. -/
lemma singularApprox_extend (A:E→L[ℂ] F) (s:Finset E) (n:ℕ) (hs:s.card≤n)
    (ε:ℝ) (hε:0<ε) (h:ε<singularApprox A n) :
    ∃ x:E,‖x‖=1 ∧ x∈(Submodule.span ℂ (s:Set E))ᗮ ∧
      singularApprox A n-ε < ‖A x‖ := by
  let V := Submodule.span ℂ (s:Set E)
  let R := A.comp Vᗮ.subtypeL
  have hR : singularApprox A n-ε < ‖R‖ := by
    have h1 := singularApprox_le_complement A s n hs
    change singularApprox A n ≤ ‖R‖ at h1
    linarith
  have he : ¬(∀ x:Vᗮ,‖R x‖≤(singularApprox A n-ε)*‖x‖) := fun hall=>
    not_le_of_gt hR (R.opNorm_le_bound (by linarith) hall)
  push_neg at he
  obtain ⟨x,hx⟩ := he
  have hx0 : x≠0 := by intro hz; subst x; simp at hx
  let y : Vᗮ := ((‖x‖⁻¹:ℝ):ℂ)•x
  have hy : ‖y‖=1 := by
    change ‖((‖x‖⁻¹:ℝ):ℂ) • x‖=1
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  refine ⟨y,hy,y.property,?_⟩
  change singularApprox A n-ε < ‖R y‖
  rw [show R y=((‖x‖⁻¹:ℝ):ℂ)•R x from map_smul R _ x,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),mul_comm]
  exact (lt_div_iff₀ (norm_pos_iff.2 hx0)).2 hx

lemma orthonormal_insert_span {s:Finset E} (hs:Orthonormal ℂ (fun i:s=>(i:E)))
    {x:E} (hx:‖x‖=1) (hxo:x∈(Submodule.span ℂ (s:Set E))ᗮ) :
    x∉s ∧ Orthonormal ℂ (fun i:(insert x s:Finset E)=>(i:E)) := by
  have hn : x∉s := by
    intro hmem
    have hz := (Submodule.mem_orthogonal _ _).1 hxo x (Submodule.subset_span hmem)
    rw [inner_self_eq_norm_sq_to_K,hx] at hz
    norm_num at hz
  refine ⟨hn,?_⟩
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij:i=j
  · subst j
    rw [if_pos rfl,inner_self_eq_norm_sq_to_K]
    rcases Finset.mem_insert.1 i.property with h|h
    · rw [h,hx]; norm_num
    · rw [show ‖(i:E)‖=1 from hs.norm_eq_one (⟨i,h⟩:s)]
      norm_num
  · rw [if_neg hij]
    rcases Finset.mem_insert.1 i.property with hi|hi
    · have hj : (j:E)∈s := by
        rcases Finset.mem_insert.1 j.property with hj|hj
        · exact False.elim (hij (Subtype.ext (hi.trans hj.symm)))
        · exact hj
      rw [hi]
      exact (Submodule.mem_orthogonal' _ _).1 hxo j (Submodule.subset_span hj)
    · rcases Finset.mem_insert.1 j.property with hj|hj
      · rw [hj]
        exact (Submodule.mem_orthogonal _ _).1 hxo i (Submodule.subset_span hi)
      · exact hs.inner_eq_zero (show (⟨i,hi⟩:s)≠⟨j,hj⟩ from fun h=>hij (Subtype.ext (congrArg (fun z:s=>(z:E)) h)))

theorem singularApprox_greedy (A:E→L[ℂ] F) (ε:ℝ) (hε:0<ε) (N:ℕ) :
    ∃ s:Finset E,s.card≤N ∧ Orthonormal ℂ (fun i:s=>(i:E)) ∧
      ∑ i∈Finset.range N,(max 0 (singularApprox A i-ε))^2 ≤ ∑ x∈s,‖A x‖^2 := by
  induction N with
  | zero =>
      refine ⟨∅,by simp,?_,by simp⟩
      rw [orthonormal_iff_ite]
      intro i
      exact False.elim (Finset.notMem_empty _ i.property)
  | succ n ih =>
      obtain ⟨s,hsc,hs,hbound⟩ := ih
      by_cases h:ε<singularApprox A n
      · obtain ⟨x,hx,hxo,hl⟩ := singularApprox_extend A s n hsc ε hε h
        obtain ⟨hn,ho⟩ := orthonormal_insert_span hs hx hxo
        refine ⟨insert x s,by rw [Finset.card_insert_of_notMem hn]; omega,ho,?_⟩
        rw [Finset.sum_range_succ,Finset.sum_insert hn,max_eq_right (by linarith : 0≤singularApprox A n-ε)]
        have hb := pow_le_pow_left₀ (by linarith : 0≤singularApprox A n-ε) hl.le 2
        linarith
      · refine ⟨s,by omega,hs,?_⟩
        rw [Finset.sum_range_succ,max_eq_left (by linarith : singularApprox A n-ε≤0)]
        simpa using hbound

/-- Transfer a genuine all-orthonormal-family square output bound to the
standard approximation numbers, without invoking an assumed singular basis. -/
theorem approximation_prefix_of_ON (A:E→L[ℂ] F) (B:ℝ) (hB:0≤B)
    (hON:∀ s:Finset E,Orthonormal ℂ (fun i:s=>(i:E))→
      ∑ x∈s,‖A x‖^2≤B*Real.log (1+(s.card:ℝ))) (N:ℕ) :
    ∑ i∈range N,singularApprox A i ^2≤B*Real.log (1+(N:ℝ)) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(2*((N:ℝ)+1)*(‖A‖+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨s,hs,ho,hgreedy⟩ := singularApprox_greedy A ε hε N
  have htest : ∑ i∈range N,(max 0 (singularApprox A i-ε))^2 ≤ B*Real.log (1+(N:ℝ)) :=
    (hgreedy.trans (hON s ho)).trans (by gcongr)
  have hterm (i:ℕ) : singularApprox A i^2≤(max 0 (singularApprox A i-ε))^2+2*ε*‖A‖ := by
    have h0 := singularApprox_nonneg A i
    have hn := singularApprox_le_norm A i
    by_cases h:ε<singularApprox A i
    · rw [max_eq_right (by linarith : 0≤singularApprox A i-ε)]
      nlinarith [mul_le_mul_of_nonneg_left hn hε.le,sq_nonneg ε]
    · rw [max_eq_left (by linarith : singularApprox A i-ε≤0)]
      have hmul := mul_le_mul_of_nonneg_right (le_of_not_gt h) h0
      have hmul2 := mul_le_mul_of_nonneg_left hn hε.le
      nlinarith
  calc
    _ ≤ ∑ i∈range N,((max 0 (singularApprox A i-ε))^2+2*ε*‖A‖) :=
      Finset.sum_le_sum fun i _=>hterm i
    _ = (∑ i∈range N,(max 0 (singularApprox A i-ε))^2)+(N:ℝ)*2*ε*‖A‖ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
    _ ≤ B*Real.log (1+(N:ℝ))+δ := by
      have hsmall : (N:ℝ)*2*ε*‖A‖≤δ := by
        dsimp [ε]
        have hn : (0:ℝ)<(N:ℝ)+1 := by positivity
        have ha : 0<‖A‖+1 := by positivity
        calc
          _ = δ*((N:ℝ)/((N:ℝ)+1))*(‖A‖/(‖A‖+1)) := by field_simp [ne_of_gt hn,ne_of_gt ha]; ring
          _ ≤ δ*1*1 := by gcongr <;> apply (div_le_one (by positivity)).2 <;> linarith
          _ = δ := by ring
      linarith

end
end R367

namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical Topology InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1800000
universe u v
variable {E:Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F:Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma finite_rank_compact {A:E→L[ℂ] F} {n:ℕ} (h:rankAtMost A n) :
    IsCompactOperator A := by
  obtain ⟨s,hs,hA⟩ := h
  let V := Submodule.span ℂ (s:Set F)
  let K := V.subtypeL '' Metric.closedBall (0:V) ‖A‖
  have hK:IsCompact K := (isCompact_closedBall _ _).image V.subtypeL.continuous
  apply (isCompactOperator_iff_image_closedBall_subset_compact A.toLinearMap (by norm_num:0<(1:ℝ))).2
  refine ⟨K,hK,?_⟩
  rintro x ⟨y,hy,rfl⟩
  let z : V := ⟨A y,hA y⟩
  refine ⟨z,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hy ⊢
  change ‖A y‖≤‖A‖
  exact (A.le_opNorm y).trans (by simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg A))

/-- Actual approximation numbers converge to zero if their square prefixes
have the manuscript's logarithmic bound. -/
theorem singularApprox_tendsto_zero (A:E→L[ℂ] F) (B:ℝ) (hB:0≤B)
    (hpre:∀ N:ℕ,∑ i∈range N,singularApprox A i ^2≤B*Real.log (1+(N:ℝ))) :
    Tendsto (singularApprox A) atTop (𝓝 0) := by
  have hterm (n:ℕ) : singularApprox A n^2 ≤ B*Real.log (1+((n+1:ℕ):ℝ))/((n+1:ℕ):ℝ) := by
    have hh : ((n+1:ℕ):ℝ)*singularApprox A n^2 ≤ ∑ i∈range (n+1),singularApprox A i^2 := by
      rw [show ((n+1:ℕ):ℝ)*singularApprox A n^2=∑ _i∈range (n+1),singularApprox A n^2 by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]]
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (singularApprox_nonneg A n) (singularApprox_antitone A (by have := Finset.mem_range.1 hi; omega)) 2
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hh.trans (hpre (n+1)))
  have hlim : Tendsto (fun n:ℕ=>B*Real.log (1+((n+1:ℕ):ℝ))/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hNat : Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    have hNat2 : Tendsto (fun n:ℕ=>1+((n:ℝ)+1)) atTop atTop :=
      (tendsto_const_nhds (x:=(1:ℝ))).add_atTop hNat
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hNat2
    have hinv : Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNat
    have hm := (tendsto_const_nhds (x:=B)).mul (hlog.mul ((tendsto_const_nhds (x:=(1:ℝ))).add hinv))
    convert hm using 1
    · funext n
      push_cast
      field_simp [show (n:ℝ)+1≠0 by positivity,show 1+((n:ℝ)+1)≠0 by positivity]
      <;> ring
    · ring
  have hs : Tendsto (fun n=>singularApprox A n^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n=>sq_nonneg _) hterm
  have hr := (Real.continuous_sqrt.tendsto 0).comp hs
  simpa [Function.comp_def,Real.sqrt_sq (singularApprox_nonneg A _)] using hr

/-- Compactness is proved by norm closure of actual finite-rank operators. -/
theorem compact_of_approximation_prefix (A:E→L[ℂ] F) (B:ℝ) (hB:0≤B)
    (hpre:∀ N:ℕ,∑ i∈range N,singularApprox A i ^2≤B*Real.log (1+(N:ℝ))) :
    IsCompactOperator A := by
  have hlim := singularApprox_tendsto_zero A B hB hpre
  have hc : A∈closure {T:E→L[ℂ] F|IsCompactOperator T} := by
    apply Metric.mem_closure_iff.2
    intro ε hε
    have hf : ∀ᶠ n in atTop,singularApprox A n<ε := hlim.eventually (gt_mem_nhds hε)
    obtain ⟨n,hn⟩ := hf.exists
    obtain ⟨r,hr,hrε⟩ := exists_lt_of_csInf_lt (approximationSet_nonempty A n) hn
    obtain ⟨T,hT,rfl⟩ := hr
    exact ⟨T,finite_rank_compact hT,by simpa [dist_eq_norm] using hrε⟩
  rwa [isClosed_setOf_isCompactOperator.closure_eq] at hc

/-- Literal Schatten q conclusion, using the actual singular approximation
numbers, and the already proved majorization of decreasing sequences. -/
theorem actual_schatten_q_of_approximation_prefix (A:E→L[ℂ] F) (K:ℝ) (hK:0≤K)
    (hpre:∀ N:ℕ,1≤N→∑ i∈range N,singularApprox A i ^2≤K^2*Real.log (1+(N:ℝ)))
    (q:ℝ) (hq2:2<q) (hq3:q≤3) :
    (∑' i:ℕ,ENNReal.ofReal ((singularApprox A i)^q))^(1/q:ℝ)≤
      ENNReal.ofReal (Real.sqrt 3*K*(q-2)^(-(1/2:ℝ))) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  have h (N:ℕ) := schatten_q_bound hK hq2 hq3 (singularApprox_nonneg A)
    (singularApprox_antitone A) hpre N
  have hq : 0<q := by linarith
  have hroot (N:ℕ) : (∑ i∈range N,ENNReal.ofReal (singularApprox A i^q))^(1/q:ℝ) ≤
      ENNReal.ofReal (Real.sqrt 3*K*(q-2)^(-(1/2:ℝ))) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>Real.rpow_nonneg (singularApprox_nonneg A i) _),
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _=>Real.rpow_nonneg (singularApprox_nonneg A i) _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h N)
  rw [show (1/q:ℝ)=q⁻¹ by ring]
  apply (ENNReal.rpow_inv_le_iff hq).2
  apply iSup_le
  intro N
  exact (ENNReal.rpow_inv_le_iff hq).1 (by simpa [one_div] using hroot N)

end
end R367

namespace R367
open Set Finset
open scoped Classical
noncomputable section
universe u v
variable {E:Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F:Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Exact equivalence of the finite-span rank predicate with the standard
finite-dimensional range and its dimension. -/
theorem rankAtMost_iff_finrank (B:E→L[ℂ] F) (n:ℕ) :
    rankAtMost B n ↔ Module.Finite ℂ (LinearMap.range B.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range B.toLinearMap)≤n := by
  constructor
  · rintro ⟨s,hs,hB⟩
    have hle : LinearMap.range B.toLinearMap≤Submodule.span ℂ (s:Set F) := by
      rintro x ⟨y,rfl⟩
      exact hB y
    refine ⟨Submodule.finiteDimensional_of_le hle,?_⟩
    exact (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card s).trans hs)
  · intro h
    let R := LinearMap.range B.toLinearMap
    haveI : Module.Finite ℂ R := h.1
    let b := Module.finBasis ℂ R
    let s := Finset.univ.image (fun i=>(b i).val)
    refine ⟨s,(Finset.card_image_le.trans (by simpa [R] using h.2)),?_⟩
    intro x
    let y : R := ⟨B x,⟨x,rfl⟩⟩
    have hy : ∑ i,b.repr y i • ((b i).val:F)=B x := by
      have hh := congrArg (fun z:R=>z.val) (b.sum_repr y)
      simpa [y] using hh
    rw [← hy]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩

end
end R367

-- FILE ActualCrossTensor
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
universe u v
variable {X:Type u} [MeasurableSpace X] (σ:Measure X) [SFinite σ]

def crossTensor (g f:X→ℂ) : X×X→ℂ := fun z=>g z.1*star (f z.2)

lemma crossTensor_measurable (g f:X→ℂ) (hg:Measurable g) (hf:Measurable f) :
    Measurable (crossTensor g f) :=
  (hg.comp measurable_fst).mul (continuous_star.measurable.comp (hf.comp measurable_snd))

lemma crossTensor_mem (g f:X→ℂ) (hg:Measurable g) (hf:Measurable f)
    (h2g:MemLp g 2 σ) (h2f:MemLp f 2 σ) :
    MemLp (crossTensor g f) 2 (σ.prod σ) := by
  refine (lp_sq_mem_iff _ _ (crossTensor_measurable g f hg hf).aestronglyMeasurable).2 ?_
  have hfinG := (lp_sq_mem_iff σ g hg.aestronglyMeasurable).1 h2g
  have hfinF := (lp_sq_mem_iff σ f hf.aestronglyMeasurable).1 h2f
  simp only [crossTensor,enorm_mul]
  simp_rw [show ∀ z:ℂ,‖star z‖ₑ=‖z‖ₑ by intro z; rw [← ofReal_norm,norm_star,ofReal_norm],mul_pow]
  have hm : Measurable (fun z:X×X=>‖g z.1‖ₑ^2*‖f z.2‖ₑ^2) := ((hg.comp measurable_fst).enorm.pow_const 2).mul ((hf.comp measurable_snd).enorm.pow_const 2)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_const_mul _ (hf.enorm.pow_const 2)]
  rw [lintegral_mul_const _ (hg.enorm.pow_const 2)]
  exact ENNReal.mul_ne_top hfinG hfinF

/-- Orthogonal in the second tensor factor, with only unit norm (not
orthogonality) in the first, suffices for true product L² Bessel. -/
theorem crossTensor_orthonormal {ι:Type v}
    (g f:ι→X→ℂ) (hg:∀ i,Measurable (g i)) (hf:∀ i,Measurable (f i))
    (h2g:∀ i,MemLp (g i) 2 σ) (h2f:∀ i,MemLp (f i) 2 σ)
    (hgn:∀ i,‖(h2g i).toLp (g i)‖=1)
    (hON:Orthonormal ℂ (fun i=>(h2f i).toLp (f i))) :
    Orthonormal ℂ (fun i=>(crossTensor_mem σ _ _ (hg i) (hf i) (h2g i) (h2f i)).toLp (crossTensor (g i) (f i))) := by
  rw [orthonormal_iff_ite] at hON ⊢
  intro i j
  rw [lp_inner_integral]
  have he : (fun z:X×X=>crossTensor (g j) (f j) z*star (crossTensor (g i) (f i) z)) =
      (fun z=> (g j z.1*star (g i z.1))*star (f j z.2*star (f i z.2))) := by
    funext z
    simp only [crossTensor,star_mul,star_star]
    ring
  rw [he,integral_prod_mul (μ:=σ) (ν:=σ) (fun x=>g j x*star (g i x)) (fun y=>star (f j y*star (f i y)))]
  change (∫ x,g j x*star (g i x) ∂σ)*(∫ y,(starRingEnd ℂ) (f j y*star (f i y)) ∂σ)=_
  rw [integral_conj,← lp_inner_integral σ _ _ (h2g i) (h2g j),
    ← lp_inner_integral σ _ _ (h2f i) (h2f j),hON i j]
  split_ifs with h
  · subst j; rw [inner_self_eq_norm_sq_to_K,hgn]; norm_num
  · simp

theorem actual_cross_kernel_bessel {ι:Type v} (s:Finset ι)
    (g f:ι→X→ℂ) (hg:∀ i,Measurable (g i)) (hf:∀ i,Measurable (f i))
    (h2g:∀ i,MemLp (g i) 2 σ) (h2f:∀ i,MemLp (f i) 2 σ)
    (hgn:∀ i,‖(h2g i).toLp (g i)‖=1)
    (hON:Orthonormal ℂ (fun i=>(h2f i).toLp (f i)))
    (H:X×X→ℂ) (hH:MemLp H 2 (σ.prod σ)) :
    ∑ i∈s,‖∫ z,H z*(star (g i z.1)*f i z.2) ∂σ.prod σ‖^2 ≤
      (∫⁻ z,‖H z‖ₑ^2 ∂σ.prod σ).toReal := by
  have ht := crossTensor_orthonormal σ g f hg hf h2g h2f hgn hON
  have h := ht.sum_inner_products_le (hH.toLp H) (s:=s)
  simp_rw [lp_inner_integral,crossTensor,star_mul,star_star] at h
  rw [lp_sq_norm] at h
  have he (i:ι) (z:X×X) : H z*(f i z.2*star (g i z.1))=H z*(star (g i z.1)*f i z.2) := by ring
  simp_rw [he] at h
  exact h

end
end R367

-- FILE ActualKernelWeight
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

abbrev PlanarL2 := Lp ℂ 2 planarVol

/-- Actual admissible general weight: no finite time mass assumption.
The marginal is its genuine extended integral and the only hypothesis
is its square integrability in time, as in manuscript Lemma 2.1. -/
structure GeneralKernelWeight where
  W : SpaceTime→ℝ
  hW : Measurable W
  hW0 : ∀ z,0≤W z
  finiteEnergy : (∫⁻ t:ℝ,(∫⁻ x:ℝ,ENNReal.ofReal (W (t,x)^2))^2)≠⊤

def GeneralKernelWeight.V (G:GeneralKernelWeight) : SpaceTime→ℝ≥0∞ :=
  fun z=>ENNReal.ofReal (G.W z^2)

lemma GeneralKernelWeight.hV (G:GeneralKernelWeight) : Measurable G.V :=
  (G.hW.pow_const 2).ennreal_ofReal

def GeneralKernelWeight.measure (G:GeneralKernelWeight) : Measure SpaceTime :=
  planarVol.withDensity G.V

instance (G:GeneralKernelWeight) : SigmaFinite G.measure := by
  unfold GeneralKernelWeight.measure GeneralKernelWeight.V
  infer_instance

def GeneralKernelWeight.wExtended (G:GeneralKernelWeight) (t:ℝ) : ℝ≥0∞ :=
  ∫⁻ x:ℝ,G.V (t,x)

lemma GeneralKernelWeight.hwExtended (G:GeneralKernelWeight) : Measurable G.wExtended :=
  by
  have hm : Measurable (Function.uncurry (fun t x:ℝ=>G.V (t,x))) := G.hV
  exact hm.lintegral_prod_right

lemma GeneralKernelWeight.wExtended_ae_finite (G:GeneralKernelWeight) :
    ∀ᵐ t ∂(volume:Measure ℝ),G.wExtended t≠⊤ := by
  have h := ae_lt_top (G.hwExtended.pow_const 2) G.finiteEnergy
  filter_upwards [h] with t ht
  intro hz
  simp [hz] at ht

def GeneralKernelWeight.w (G:GeneralKernelWeight) (t:ℝ) : ℝ := (G.wExtended t).toReal
lemma GeneralKernelWeight.hw (G:GeneralKernelWeight) : Measurable G.w :=
  G.hwExtended.ennreal_toReal
lemma GeneralKernelWeight.hw0 (G:GeneralKernelWeight) (t:ℝ) : 0≤G.w t :=
  ENNReal.toReal_nonneg

lemma GeneralKernelWeight.marginal (G:GeneralKernelWeight) :
    ∀ᵐ t ∂(volume:Measure ℝ),G.wExtended t=ENNReal.ofReal (G.w t) :=
  G.wExtended_ae_finite.mono fun t ht=>(ENNReal.ofReal_toReal ht).symm

instance (G:GeneralKernelWeight) : IsFiniteMeasure (timeEnergy G.w) := ⟨by
  rw [timeEnergy,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have he : (fun t=>ENNReal.ofReal (G.w t^2))=ᵐ[volume] fun t=>G.wExtended t^2 := by
    filter_upwards [G.marginal] with t ht
    rw [ENNReal.ofReal_pow (G.hw0 t),ht]
  rw [lintegral_congr_ae he]
  exact lt_top_iff_ne_top.2 G.finiteEnergy⟩

lemma GeneralKernelWeight.timeMarginal (G:GeneralKernelWeight) :
    Measure.map Prod.fst G.measure=timeWeight G.w := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS,GeneralKernelWeight.measure,timeWeight,
    withDensity_apply _ (hS.preimage measurable_fst),withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage measurable_fst),← lintegral_indicator hS,
    lintegral_prod _ (G.hV.indicator (hS.preimage measurable_fst)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [G.marginal] with t hm
  by_cases ht:t∈S
  · have he:(fun x:ℝ=>(Prod.fst ⁻¹' S).indicator G.V (t,x))=(fun x=>G.V (t,x)) := by funext x; simp [ht]
    rw [he,indicator_of_mem ht]
    exact hm
  · have he:(fun x:ℝ=>(Prod.fst ⁻¹' S).indicator G.V (t,x))=(fun _=>0) := by funext x; simp [ht]
    rw [he,lintegral_zero,indicator_of_notMem ht]

lemma GeneralKernelWeight.prod_measure (G:GeneralKernelWeight) :
    G.measure.prod G.measure=(planarVol.prod planarVol).withDensity (fun z=>G.V z.1*G.V z.2) :=
  prod_withDensity G.hV G.hV

/-- The genuine unweighted dispersive majorant before multiplying W. -/
def majorantKernel (D:ℝ) (z:SpaceTime×SpaceTime) : ℂ :=
  (D* (Real.sqrt |z.2.1-z.1.1|)⁻¹:ℝ)

lemma majorantKernel_measurable (D:ℝ) : Measurable (majorantKernel D) := by
  unfold majorantKernel
  fun_prop

lemma majorantKernel_norm (D:ℝ) (hD:0≤D) (z:SpaceTime×SpaceTime) :
    ‖majorantKernel D z‖=D*(Real.sqrt |z.2.1-z.1.1|)⁻¹ := by
  unfold majorantKernel
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

lemma majorantKernel_sq (D:ℝ) (hD:0≤D) (z:SpaceTime×SpaceTime) :
    ‖majorantKernel D z‖^2=D^2*|z.2.1-z.1.1|⁻¹ := by
  rw [majorantKernel_norm D hD,mul_pow,inv_pow,Real.sq_sqrt (abs_nonneg _)]

/-- Measurable actual kernel A dominated almost everywhere by the stated
weighted dispersive envelope, not an assumed operator form. -/
structure DispersiveKernel where
  weight : GeneralKernelWeight
  D : ℝ
  hD : 0≤D
  A : SpaceTime×SpaceTime→ℂ
  hA : Measurable A
  dominates : ∀ᵐ z ∂(planarVol.prod planarVol),
    ‖A z‖ ≤ weight.W z.1*‖majorantKernel D z‖*weight.W z.2

def DispersiveKernel.early (A:DispersiveKernel) (m:ℕ) : SpaceTime×SpaceTime→ℂ :=
  earlyKernel Prod.fst (w:=A.weight.w) A.A m

def DispersiveKernel.late (A:DispersiveKernel) (m:ℕ) : SpaceTime×SpaceTime→ℂ :=
  lateKernel Prod.fst (w:=A.weight.w) A.A m

lemma DispersiveKernel.early_measurable (A:DispersiveKernel) (m:ℕ) :
    Measurable (A.early m) :=
  earlyKernel_measurable Prod.fst A.A measurable_fst A.hA m

lemma DispersiveKernel.late_measurable (A:DispersiveKernel) (m:ℕ) :
    Measurable (A.late m) :=
  A.hA.indicator (same_measurable _ Prod.fst measurable_fst m)

/-- Real unweighted early kernels have actual finite Hilbert-Schmidt
energy, via Tonelli and the weighted cross-cut theorem. -/
theorem DispersiveKernel.early_energy (A:DispersiveKernel) (m:ℕ) :
    (∫⁻ z,‖A.early m z‖ₑ^2 ∂(planarVol.prod planarVol))≤
      (m:ℝ≥0∞)*hsBudget (w:=A.weight.w) A.D := by
  let G := A.weight
  let K := majorantKernel A.D
  let H := earlyKernel Prod.fst (w:=G.w) K m
  have hh := early_kernel_hs G.measure Prod.fst A.D K measurable_fst G.hw G.hw0 G.timeMarginal
    (majorantKernel_measurable _) (fun z _=>(majorantKernel_sq A.D A.hD z).le) m
  have hmeas : Measurable (fun z=>‖H z‖ₑ^2) :=
    (earlyKernel_measurable Prod.fst K measurable_fst (majorantKernel_measurable _) m).enorm.pow_const 2
  have hVP : Measurable (fun z:SpaceTime×SpaceTime=>G.V z.1*G.V z.2) := (G.hV.comp measurable_fst).mul (G.hV.comp measurable_snd)
  change (∫⁻ z,‖H z‖ₑ^2 ∂G.measure.prod G.measure)≤_ at hh
  rw [G.prod_measure,lintegral_withDensity_eq_lintegral_mul _ hVP hmeas] at hh
  refine le_trans (lintegral_mono_ae ?_) hh
  filter_upwards [A.dominates] with z hz
  by_cases h:z∈pairSame (timeEnergy G.w) Prod.fst m
  · simp [DispersiveKernel.early,earlyKernel,H,G,h]
  · have hp := pow_le_pow_left₀ (norm_nonneg _) hz 2
    change ‖A.early m z‖ₑ^2 ≤ G.V z.1*G.V z.2*‖H z‖ₑ^2
    have hA0 : z∈(pairSame (timeEnergy A.weight.w) Prod.fst m)ᶜ := h
    simp only [DispersiveKernel.early,earlyKernel,H,indicator_of_mem hA0,indicator_of_mem (mem_compl h)]
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_pow (norm_nonneg _)]
    unfold GeneralKernelWeight.V
    rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    dsimp [G] at *
    simpa [mul_pow,mul_assoc,mul_comm,mul_left_comm] using hp

end
end R367

namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical ENNReal NNReal Topology
noncomputable section

lemma GeneralKernelWeight.w_memLp (G:GeneralKernelWeight) :
    MemLp (fun t:ℝ=>(G.w t:ℂ)) 2 volume := by
  apply (lp_sq_mem_iff volume _ (Complex.continuous_ofReal.measurable.comp G.hw).aestronglyMeasurable).2
  have h : (∫⁻ t:ℝ,‖(G.w t:ℂ)‖ₑ^2)=timeEnergy G.w univ := by
    rw [timeEnergy,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply lintegral_congr
    intro t
    rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (G.hw0 t),← ENNReal.ofReal_pow (G.hw0 t)]
  change (∫⁻ t:ℝ,‖(G.w t:ℂ)‖ₑ^2)≠⊤
  rw [h]
  exact measure_ne_top _ _

def GeneralKernelWeight.w_L2 (G:GeneralKernelWeight) : Lp ℂ 2 (volume:Measure ℝ) :=
  G.w_memLp.toLp (fun t=>(G.w t:ℂ))

theorem GeneralKernelWeight.w_L2_energy (G:GeneralKernelWeight) :
    ‖G.w_L2‖^2=((timeEnergy G.w) univ).toReal := by
  rw [GeneralKernelWeight.w_L2,lp_sq_norm,timeEnergy,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  congr 1
  apply lintegral_congr
  intro t
  rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (G.hw0 t),← ENNReal.ofReal_pow (G.hw0 t)]

end
end R367

-- FILE ActualKernelTailWeight
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1400000

def GeneralKernelWeight.divide (G:GeneralKernelWeight) (f:SpaceTime→ℂ) (z:SpaceTime) : ℂ :=
  f z / (G.W z:ℂ)

lemma GeneralKernelWeight.divide_measurable (G:GeneralKernelWeight) {f:SpaceTime→ℂ} (hf:Measurable f) :
    Measurable (G.divide f) :=
  hf.div (Complex.continuous_ofReal.measurable.comp G.hW)

lemma GeneralKernelWeight.density_divide_norm (G:GeneralKernelWeight) (f:SpaceTime→ℂ) (z:SpaceTime) :
    G.V z*‖G.divide f z‖ₑ = ENNReal.ofReal (G.W z)*‖f z‖ₑ := by
  unfold GeneralKernelWeight.V GeneralKernelWeight.divide
  rw [← ofReal_norm,← ofReal_norm,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (G.hW0 z)]
  by_cases hz:G.W z=0
  · simp [hz]
  · rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (G.hW0 z)]
    congr 1
    field_simp [hz]; ring

lemma GeneralKernelWeight.density_divide_sq_le (G:GeneralKernelWeight) (f:SpaceTime→ℂ) (z:SpaceTime) :
    G.V z*‖G.divide f z‖ₑ^2 ≤ ‖f z‖ₑ^2 := by
  unfold GeneralKernelWeight.V GeneralKernelWeight.divide
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _),norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (G.hW0 z)]
  by_cases hz:G.W z=0
  · simp [hz]
  · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    field_simp [hz] <;> ring_nf <;> positivity

lemma GeneralKernelWeight.divide_energy (G:GeneralKernelWeight) {f:SpaceTime→ℂ} (hf:Measurable f) :
    (∫⁻ z,‖G.divide f z‖ₑ^2 ∂G.measure)≤∫⁻ z,‖f z‖ₑ^2 ∂planarVol := by
  rw [GeneralKernelWeight.measure,lintegral_withDensity_eq_lintegral_mul _ G.hV ((G.divide_measurable hf).enorm.pow_const 2)]
  exact lintegral_mono (G.density_divide_sq_le f)

/-- True absolute diagonal remainder bound on unweighted physical L²,
for every measurable finite-energy input. -/
theorem DispersiveKernel.late_abs_diagonal (A:DispersiveKernel) (f:SpaceTime→ℂ)
    (hf:Measurable f) (hE:(∫⁻ z,‖f z‖ₑ^2 ∂planarVol)≠⊤) (m:ℕ) :
    (∫⁻ z,‖A.late m z‖ₑ*(‖f z.1‖ₑ*‖f z.2‖ₑ) ∂(planarVol.prod planarVol)) ≤
      tailBudget (w:=A.weight.w) A.D m*(∫⁻ z,‖f z‖ₑ^2 ∂planarVol) := by
  let G := A.weight
  let K := majorantKernel A.D
  let U := G.divide f
  let S : Set (SpaceTime×SpaceTime) := pairSame (timeEnergy G.w) Prod.fst m
  have hU := G.divide_measurable hf
  have hUF := ne_top_of_le_ne_top hE (G.divide_energy hf)
  have hh := tail_pairing_bound G.measure Prod.fst A.D K measurable_fst G.hw G.hw0 G.timeMarginal
    (majorantKernel_measurable _) (fun z _=>(majorantKernel_sq A.D A.hD z).le) U hU hUF m
  have hS : MeasurableSet S := same_measurable _ Prod.fst measurable_fst m
  have hVP : Measurable (fun z:SpaceTime×SpaceTime=>G.V z.1*G.V z.2) := (G.hV.comp measurable_fst).mul (G.hV.comp measurable_snd)
  have hI : Measurable (S.indicator (fun z=>‖K z‖ₑ*(‖U z.1‖ₑ*‖U z.2‖ₑ))) :=
    (((majorantKernel_measurable _).enorm).mul (((hU.comp measurable_fst).enorm).mul ((hU.comp measurable_snd).enorm))).indicator hS
  change (∫⁻ z in S,‖K z‖ₑ*(‖U z.1‖ₑ*‖U z.2‖ₑ) ∂G.measure.prod G.measure)≤_ at hh
  rw [← lintegral_indicator hS,G.prod_measure,lintegral_withDensity_eq_lintegral_mul _ hVP hI] at hh
  refine (lintegral_mono_ae ?_).trans (hh.trans (mul_le_mul_left' (G.divide_energy hf) _))
  filter_upwards [A.dominates] with z hz
  change ‖A.late m z‖ₑ*(‖f z.1‖ₑ*‖f z.2‖ₑ) ≤
    G.V z.1*G.V z.2*S.indicator (fun z=>‖K z‖ₑ*(‖U z.1‖ₑ*‖U z.2‖ₑ)) z
  by_cases h:z∈S
  · have hA0 : z∈pairSame (timeEnergy A.weight.w) Prod.fst m := h
    simp only [DispersiveKernel.late,lateKernel,indicator_of_mem hA0,indicator_of_mem h]
    have he : G.V z.1*G.V z.2*(‖K z‖ₑ*(‖U z.1‖ₑ*‖U z.2‖ₑ)) =
        (G.V z.1*‖U z.1‖ₑ)*(G.V z.2*‖U z.2‖ₑ)*‖K z‖ₑ := by ac_rfl
    rw [he,G.density_divide_norm f z.1,G.density_divide_norm f z.2]
    have hd : ‖A.A z‖ₑ ≤ ENNReal.ofReal (G.W z.1)*‖K z‖ₑ*ENNReal.ofReal (G.W z.2) := by
      rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (G.hW0 z.1),
        ← ENNReal.ofReal_mul (mul_nonneg (G.hW0 z.1) (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hz
    calc
      _ ≤ (ENNReal.ofReal (G.W z.1)*‖K z‖ₑ*ENNReal.ofReal (G.W z.2))*(‖f z.1‖ₑ*‖f z.2‖ₑ) :=
        mul_le_mul_right' hd _
      _ = (ENNReal.ofReal (G.W z.1)*‖f z.1‖ₑ)*(ENNReal.ofReal (G.W z.2)*‖f z.2‖ₑ)*‖K z‖ₑ := by ac_rfl
  · simp [DispersiveKernel.late,lateKernel,S,G,h]

lemma DispersiveKernel.late_zero (A:DispersiveKernel) : A.late 0=A.A := by
  unfold DispersiveKernel.late lateKernel
  rw [same_zero,Set.indicator_univ]

end
end R367

-- FILE ActualKernelPair
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def pairMajor (g f:SpaceTime→ℂ) (z:SpaceTime) : ℂ :=
  (‖g z‖:ℝ)+Complex.I*(‖f z‖:ℝ)

lemma pairMajor_measurable {g f:SpaceTime→ℂ} (hg:Measurable g) (hf:Measurable f) :
    Measurable (pairMajor g f) := by unfold pairMajor; fun_prop

lemma pairMajor_sq (g f:SpaceTime→ℂ) (z:SpaceTime) :
    ‖pairMajor g f z‖^2=‖g z‖^2+‖f z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [pairMajor,pow_two]

lemma pairMajor_ge_left (g f:SpaceTime→ℂ) (z:SpaceTime) :
    ‖g z‖ ≤ ‖pairMajor g f z‖ :=
  le_of_pow_le_pow_left₀ (by norm_num : 2≠0) (norm_nonneg _) (by rw [pairMajor_sq]; exact le_add_of_nonneg_right (sq_nonneg _))

lemma pairMajor_ge_right (g f:SpaceTime→ℂ) (z:SpaceTime) :
    ‖f z‖ ≤ ‖pairMajor g f z‖ :=
  le_of_pow_le_pow_left₀ (by norm_num : 2≠0) (norm_nonneg _) (by rw [pairMajor_sq]; exact le_add_of_nonneg_left (sq_nonneg _))

lemma pairMajor_energy {g f:SpaceTime→ℂ} (hg:Measurable g) (hf:Measurable f) :
    (∫⁻ z,‖pairMajor g f z‖ₑ^2 ∂planarVol)=
      (∫⁻ z,‖g z‖ₑ^2 ∂planarVol)+(∫⁻ z,‖f z‖ₑ^2 ∂planarVol) := by
  have he (z:SpaceTime) : ‖pairMajor g f z‖ₑ^2=‖g z‖ₑ^2+‖f z‖ₑ^2 := by
    simp_rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [pairMajor_sq,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  simp_rw [he]
  rw [lintegral_add_left (hg.enorm.pow_const 2)]

def kernelAbsPair (K:SpaceTime×SpaceTime→ℂ) (g f:SpaceTime→ℂ) : ℝ≥0∞ :=
  ∫⁻ z,‖K z‖ₑ*(‖g z.1‖ₑ*‖f z.2‖ₑ) ∂(planarVol.prod planarVol)

lemma DispersiveKernel.late_abs_cross_energy (A:DispersiveKernel) (g f:SpaceTime→ℂ)
    (hg:Measurable g) (hf:Measurable f)
    (hgE:(∫⁻ z,‖g z‖ₑ^2 ∂planarVol)≠⊤) (hfE:(∫⁻ z,‖f z‖ₑ^2 ∂planarVol)≠⊤) (m:ℕ) :
    kernelAbsPair (A.late m) g f≤tailBudget (w:=A.weight.w) A.D m*
      ((∫⁻ z,‖g z‖ₑ^2 ∂planarVol)+(∫⁻ z,‖f z‖ₑ^2 ∂planarVol)) := by
  have hfin : (∫⁻ z,‖pairMajor g f z‖ₑ^2 ∂planarVol)≠⊤ := by
    rw [pairMajor_energy hg hf]
    exact ENNReal.add_ne_top.2 ⟨hgE,hfE⟩
  have h := A.late_abs_diagonal (pairMajor g f) (pairMajor_measurable hg hf) hfin m
  rw [pairMajor_energy hg hf] at h
  refine (lintegral_mono fun z=>?_).trans h
  apply mul_le_mul_left'
  apply mul_le_mul'
  · rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (pairMajor_ge_left g f _)
  · rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (pairMajor_ge_right g f _)

def planarRep (f:PlanarL2) : SpaceTime→ℂ :=
  (Lp.aestronglyMeasurable f).mk f

lemma planarRep_measurable (f:PlanarL2) : Measurable (planarRep f) :=
  (Lp.aestronglyMeasurable f).measurable_mk

lemma planarRep_ae (f:PlanarL2) : planarRep f=ᵐ[planarVol]f :=
  (Lp.aestronglyMeasurable f).ae_eq_mk.symm

lemma planarRep_mem (f:PlanarL2) : MemLp (planarRep f) 2 planarVol :=
  (memLp_congr_ae (planarRep_ae f)).2 (Lp.memLp f)

lemma planarRep_toLp (f:PlanarL2) : (planarRep_mem f).toLp (planarRep f)=f := by
  apply Lp.ext
  exact (planarRep_mem f).coeFn_toLp.trans (planarRep_ae f)

lemma planarRep_energy (f:PlanarL2) :
    (∫⁻ z,‖planarRep f z‖ₑ^2 ∂planarVol)=ENNReal.ofReal ‖f‖^2 := by
  have hh := lp_sq_norm planarVol _ (planarRep_mem f)
  rw [planarRep_toLp] at hh
  have hfin := (lp_sq_mem_iff planarVol _ (planarRep_measurable f).aestronglyMeasurable).1 (planarRep_mem f)
  rw [← ENNReal.ofReal_toReal hfin,← hh,ENNReal.ofReal_pow (norm_nonneg _)]

def unitPlanarRep (f:PlanarL2) (z:SpaceTime) : ℂ :=
  ((‖f‖⁻¹:ℝ):ℂ)*planarRep f z

lemma unitPlanarRep_measurable (f:PlanarL2) : Measurable (unitPlanarRep f) :=
  measurable_const.mul (planarRep_measurable f)

lemma unitPlanarRep_energy {f:PlanarL2} (hf:f≠0) :
    (∫⁻ z,‖unitPlanarRep f z‖ₑ^2 ∂planarVol)=1 := by
  have he (z:SpaceTime) : ‖unitPlanarRep f z‖ₑ^2 = ENNReal.ofReal (‖f‖⁻¹)^2 * ‖planarRep f z‖ₑ^2 := by
    unfold unitPlanarRep
    rw [enorm_mul,mul_pow,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  simp_rw [he]
  rw [lintegral_const_mul _ ((planarRep_measurable f).enorm.pow_const 2),planarRep_energy,
    ← mul_pow,← ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.2 hf)]
  simp

lemma planarRep_scale_unit {f:PlanarL2} (hf:f≠0) (z:SpaceTime) :
    ‖planarRep f z‖ₑ=ENNReal.ofReal ‖f‖*‖unitPlanarRep f z‖ₑ := by
  unfold unitPlanarRep
  rw [enorm_mul,← ofReal_norm (((‖f‖⁻¹:ℝ):ℂ)),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    ← mul_assoc,← ENNReal.ofReal_mul (norm_nonneg _),mul_inv_cancel₀ (norm_ne_zero_iff.2 hf),ENNReal.ofReal_one,one_mul]

lemma kernelAbsPair_congr {K:SpaceTime×SpaceTime→ℂ} {g g' f f':SpaceTime→ℂ}
    (hg:g=ᵐ[planarVol]g') (hf:f=ᵐ[planarVol]f') :
    kernelAbsPair K g f=kernelAbsPair K g' f' := by
  apply lintegral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=planarVol) (ν:=planarVol)).ae_eq hg,
    (Measure.quasiMeasurePreserving_snd (μ:=planarVol) (ν:=planarVol)).ae_eq hf] with z h1 h2
  change g z.1=g' z.1 at h1
  change f z.2=f' z.2 at h2
  rw [h1,h2]

/-- The genuine two-input absolute remainder bound, homogeneous in both
unweighted L² norms. -/
theorem DispersiveKernel.late_abs_bound (A:DispersiveKernel) (g f:PlanarL2) (m:ℕ) :
    kernelAbsPair (A.late m) g f ≤
      2*tailBudget (w:=A.weight.w) A.D m*ENNReal.ofReal ‖g‖*ENNReal.ofReal ‖f‖ := by
  by_cases hg:g=0
  · subst g
    rw [kernelAbsPair_congr (Lp.coeFn_zero ℂ 2 planarVol) (Filter.EventuallyEq.rfl)]
    simp [kernelAbsPair]
  by_cases hf:f=0
  · subst f
    rw [kernelAbsPair_congr (Filter.EventuallyEq.rfl) (Lp.coeFn_zero ℂ 2 planarVol)]
    simp [kernelAbsPair]
  rw [← kernelAbsPair_congr (planarRep_ae g) (planarRep_ae f)]
  have hgE := unitPlanarRep_energy hg
  have hfE := unitPlanarRep_energy hf
  have h := A.late_abs_cross_energy (unitPlanarRep g) (unitPlanarRep f)
    (unitPlanarRep_measurable g) (unitPlanarRep_measurable f) (by rw [hgE]; norm_num)
    (by rw [hfE]; norm_num) m
  rw [hgE,hfE] at h
  have htwo : (1:ℝ≥0∞)+1=2 := by norm_num
  rw [htwo] at h
  have he (z:SpaceTime×SpaceTime) :
      ‖A.late m z‖ₑ*(‖planarRep g z.1‖ₑ*‖planarRep f z.2‖ₑ)=
      (ENNReal.ofReal ‖g‖*ENNReal.ofReal ‖f‖)*(‖A.late m z‖ₑ*(‖unitPlanarRep g z.1‖ₑ*‖unitPlanarRep f z.2‖ₑ)) := by
    rw [planarRep_scale_unit hg z.1,planarRep_scale_unit hf z.2]
    ac_rfl
  unfold kernelAbsPair
  simp_rw [he]
  have hm : Measurable (fun z:SpaceTime×SpaceTime=>‖A.late m z‖ₑ*(‖unitPlanarRep g z.1‖ₑ*‖unitPlanarRep f z.2‖ₑ)) :=
    (A.late_measurable m).enorm.mul ((((unitPlanarRep_measurable g).comp measurable_fst).enorm).mul (((unitPlanarRep_measurable f).comp measurable_snd).enorm))
  rw [lintegral_const_mul _ hm]
  change _ * kernelAbsPair (A.late m) (unitPlanarRep g) (unitPlanarRep f)≤_
  calc
    _ ≤ (ENNReal.ofReal ‖g‖*ENNReal.ofReal ‖f‖)*(tailBudget (w:=A.weight.w) A.D m*2) :=
      mul_le_mul_left' h _
    _ = _ := by ac_rfl

def kernelForm (K:SpaceTime×SpaceTime→ℂ) (g f:PlanarL2) : ℂ :=
  ∫ z,K z*(star (g z.1)*f z.2) ∂(planarVol.prod planarVol)

lemma kernelForm_measurable_ae (K:SpaceTime×SpaceTime→ℂ) (hK:Measurable K) (g f:PlanarL2) :
    AEStronglyMeasurable (fun z=>K z*(star (g z.1)*f z.2)) (planarVol.prod planarVol) :=
  hK.aestronglyMeasurable.mul
    ((continuous_star.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

lemma kernelAbsPair_lt_top_of_bound {K:SpaceTime×SpaceTime→ℂ} (hK:Measurable K)
    (B:ℝ≥0∞) (hB:B≠⊤) (g f:PlanarL2)
    (h:kernelAbsPair K g f ≤ B*ENNReal.ofReal ‖g‖*ENNReal.ofReal ‖f‖) :
    Integrable (fun z=>K z*(star (g z.1)*f z.2)) (planarVol.prod planarVol) := by
  refine ⟨kernelForm_measurable_ae K hK g f,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [enorm_mul]
  simp_rw [show ∀ z:ℂ,‖star z‖ₑ=‖z‖ₑ by intro z; rw [← ofReal_norm,norm_star,ofReal_norm]]
  exact lt_of_le_of_lt h (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hB) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)

lemma DispersiveKernel.late_integrable (A:DispersiveKernel) (m:ℕ) (g f:PlanarL2) :
    Integrable (fun z=>A.late m z*(star (g z.1)*f z.2)) (planarVol.prod planarVol) :=
  kernelAbsPair_lt_top_of_bound (A.late_measurable m) _ (ENNReal.mul_ne_top (by norm_num) (tailBudget_ne_top (w:=A.weight.w) A.D m))
    g f (A.late_abs_bound g f m)

lemma DispersiveKernel.integrable (A:DispersiveKernel) (g f:PlanarL2) :
    Integrable (fun z=>A.A z*(star (g z.1)*f z.2)) (planarVol.prod planarVol) := by
  simpa only [A.late_zero] using A.late_integrable 0 g f

lemma DispersiveKernel.late_form_bound (A:DispersiveKernel) (m:ℕ) (g f:PlanarL2) :
    ‖kernelForm (A.late m) g f‖≤2*(tailBudget (w:=A.weight.w) A.D m).toReal*‖g‖*‖f‖ := by
  have h := A.late_abs_bound g f m
  have hfin : 2*tailBudget (w:=A.weight.w) A.D m*ENNReal.ofReal ‖g‖*ENNReal.ofReal ‖f‖≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (tailBudget_ne_top A.D m)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hh := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] at hh
  unfold kernelForm
  refine (norm_integral_le_lintegral_norm _).trans ?_
  unfold kernelAbsPair at hh
  simp only [ofReal_norm,enorm_mul]
  simp_rw [show ∀ z:ℂ,‖star z‖ₑ=‖z‖ₑ by intro z; rw [← ofReal_norm,norm_star,ofReal_norm]]
  exact hh

lemma DispersiveKernel.form_bound (A:DispersiveKernel) (g f:PlanarL2) :
    ‖kernelForm A.A g f‖≤2*(tailBudget (w:=A.weight.w) A.D 0).toReal*‖g‖*‖f‖ := by
  simpa only [A.late_zero] using A.late_form_bound 0 g f

end
end R367

-- FILE ActualDispersiveOperator
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

lemma DispersiveKernel.form_add_right (A:DispersiveKernel) (g f h:PlanarL2) :
    kernelForm A.A g (f+h)=kernelForm A.A g f+kernelForm A.A g h := by
  unfold kernelForm
  rw [← integral_add (A.integrable g f) (A.integrable g h)]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=planarVol) (ν:=planarVol)).ae_eq (Lp.coeFn_add f h)] with z hz
  change (f+h) z.2=f z.2+h z.2 at hz
  rw [hz]; ring

lemma DispersiveKernel.form_smul_right (A:DispersiveKernel) (g f:PlanarL2) (c:ℂ) :
    kernelForm A.A g (c•f)=c*kernelForm A.A g f := by
  unfold kernelForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=planarVol) (ν:=planarVol)).ae_eq (Lp.coeFn_smul c f)] with z hz
  change (c•f) z.2=c*f z.2 at hz
  rw [hz]; ring

lemma DispersiveKernel.form_add_left (A:DispersiveKernel) (g h f:PlanarL2) :
    kernelForm A.A (g+h) f=kernelForm A.A g f+kernelForm A.A h f := by
  unfold kernelForm
  rw [← integral_add (A.integrable g f) (A.integrable h f)]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=planarVol) (ν:=planarVol)).ae_eq (Lp.coeFn_add g h)] with z hz
  change (g+h) z.1=g z.1+h z.1 at hz
  rw [hz,star_add]; ring

lemma DispersiveKernel.form_smul_left (A:DispersiveKernel) (g f:PlanarL2) (c:ℂ) :
    kernelForm A.A (c•g) f=star c*kernelForm A.A g f := by
  unfold kernelForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=planarVol) (ν:=planarVol)).ae_eq (Lp.coeFn_smul c g)] with z hz
  change (c•g) z.1=c*g z.1 at hz
  rw [hz,star_mul]; ring

def DispersiveKernel.formBound (A:DispersiveKernel) : ℝ :=
  2*(tailBudget (w:=A.weight.w) A.D 0).toReal

lemma DispersiveKernel.formBound_nonneg (A:DispersiveKernel) : 0≤A.formBound := by unfold DispersiveKernel.formBound; positivity

def DispersiveKernel.dualLinear (A:DispersiveKernel) (f:PlanarL2) : PlanarL2→ₗ[ℂ] ℂ where
  toFun g := star (kernelForm A.A g f)
  map_add' g h := by rw [A.form_add_left,star_add]
  map_smul' c g := by rw [A.form_smul_left,star_mul,star_star]; simp [mul_comm]

def DispersiveKernel.dualCLM (A:DispersiveKernel) (f:PlanarL2) : PlanarL2→L[ℂ] ℂ :=
  (A.dualLinear f).mkContinuous (A.formBound*‖f‖) (fun g=>by
    change ‖star (kernelForm A.A g f)‖≤A.formBound*‖f‖*‖g‖
    rw [norm_star,mul_comm (A.formBound*‖f‖),← mul_assoc,mul_comm ‖g‖ A.formBound]
    exact A.form_bound g f)

def DispersiveKernel.opFun (A:DispersiveKernel) (f:PlanarL2) : PlanarL2 :=
  (InnerProductSpace.toDual ℂ PlanarL2).symm (A.dualCLM f)

lemma DispersiveKernel.opFun_pair (A:DispersiveKernel) (g f:PlanarL2) :
    inner ℂ g (A.opFun f)=kernelForm A.A g f := by
  have hh := congrArg (fun l:PlanarL2→L[ℂ] ℂ=>l g)
    ((InnerProductSpace.toDual ℂ PlanarL2).apply_symm_apply (A.dualCLM f))
  change inner ℂ (A.opFun f) g=star (kernelForm A.A g f) at hh
  rw [← inner_conj_symm,hh]
  change star (star (kernelForm A.A g f))=kernelForm A.A g f
  exact star_star _

def DispersiveKernel.opLinear (A:DispersiveKernel) : PlanarL2→ₗ[ℂ] PlanarL2 where
  toFun := A.opFun
  map_add' f h := by
    apply ext_inner_left ℂ
    intro g
    rw [inner_add_right,A.opFun_pair,A.opFun_pair,A.opFun_pair,A.form_add_right]
  map_smul' c f := by
    apply ext_inner_left ℂ
    intro g
    rw [inner_smul_right,A.opFun_pair,A.opFun_pair,A.form_smul_right]
    rfl

lemma DispersiveKernel.opFun_bound (A:DispersiveKernel) (f:PlanarL2) :
    ‖A.opFun f‖≤A.formBound*‖f‖ := by
  unfold DispersiveKernel.opFun
  rw [LinearIsometryEquiv.norm_map]
  exact (A.dualCLM f).opNorm_le_bound (mul_nonneg A.formBound_nonneg (norm_nonneg _))
    (fun g=>by
      change ‖star (kernelForm A.A g f)‖≤A.formBound*‖f‖*‖g‖
      rw [norm_star,mul_comm (A.formBound*‖f‖),← mul_assoc,mul_comm ‖g‖ A.formBound]
      exact A.form_bound g f)

/-- Actual bounded operator associated with the kernel by Riesz
representation. All integrability and boundedness are proved above. -/
def DispersiveKernel.operator (A:DispersiveKernel) : PlanarL2→L[ℂ] PlanarL2 :=
  A.opLinear.mkContinuous _ A.opFun_bound

theorem DispersiveKernel.operator_pair (A:DispersiveKernel) (g f:PlanarL2) :
    inner ℂ g (A.operator f)=kernelForm A.A g f :=
  A.opFun_pair g f

lemma DispersiveKernel.form_split (A:DispersiveKernel) (m:ℕ) (g f:PlanarL2) :
    kernelForm A.A g f=kernelForm (A.early m) g f+kernelForm (A.late m) g f := by
  let S : Set (SpaceTime×SpaceTime) := pairSame (timeEnergy A.weight.w) Prod.fst m
  let H := fun z:SpaceTime×SpaceTime=>A.A z*(star (g z.1)*f z.2)
  have he (s:Set (SpaceTime×SpaceTime)) : (fun z=>s.indicator A.A z*(star (g z.1)*f z.2))=s.indicator H := by
    funext z; by_cases hz:z∈s <;> simp [H,hz]
  unfold kernelForm DispersiveKernel.early DispersiveKernel.late earlyKernel lateKernel
  rw [he,he,integral_indicator (same_measurable _ Prod.fst measurable_fst m).compl,
    integral_indicator (same_measurable _ Prod.fst measurable_fst m)]
  rw [add_comm,integral_add_compl (same_measurable _ Prod.fst measurable_fst m) (A.integrable g f)]

lemma kernelForm_rep (K:SpaceTime×SpaceTime→ℂ) (g f:PlanarL2) :
    kernelForm K g f=∫ z,K z*(star (planarRep g z.1)*planarRep f z.2) ∂(planarVol.prod planarVol) := by
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=planarVol) (ν:=planarVol)).ae_eq (planarRep_ae g),
    (Measure.quasiMeasurePreserving_snd (μ:=planarVol) (ν:=planarVol)).ae_eq (planarRep_ae f)] with z hg hf
  change planarRep g z.1=g z.1 at hg
  change planarRep f z.2=f z.2 at hf
  rw [hg,hf]

def operatorPrefixScalar : ℝ := (4*Real.pi+4*Real.pi*tailScalar^2)/Real.log 2
lemma operatorPrefixScalar_pos : 0<operatorPrefixScalar := by unfold operatorPrefixScalar; positivity

/-- Genuine square-prefix bound of actual operator output norms on every
finite orthonormal family, including arbitrary non-selfadjoint kernels. -/
theorem DispersiveKernel.ON_prefix (A:DispersiveKernel) (s:Finset PlanarL2)
    (ho:Orthonormal ℂ (fun i:s=>(i:PlanarL2))) :
    ∑ f∈s,‖A.operator f‖^2≤operatorPrefixScalar*A.D^2*((timeEnergy A.weight.w) univ).toReal*Real.log (1+(s.card:ℝ)) := by
  by_cases hs:s.Nonempty
  · let n := s.card
    have hn : 1≤n := Finset.card_pos.2 hs
    let m := Nat.ceil (Real.log (1+(n:ℝ))/Real.log 2)
    let P : PlanarL2→L[ℂ] PlanarL2 := A.operator
    let f (i:s) : PlanarL2 := i.val
    obtain ⟨e,he⟩ := hs
    have en : ‖e‖=1 := ho.norm_eq_one ⟨e,he⟩
    let g (i:s) : PlanarL2 := if P (f i)=0 then e else ((‖P (f i)‖⁻¹:ℝ):ℂ)•P (f i)
    have gn (i:s) : ‖g i‖=1 := by
      unfold g
      split_ifs with hi
      · exact en
      · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.2 hi)]
    have hpair (i:s) : ‖kernelForm A.A (g i) (f i)‖=‖P (f i)‖ := by
      rw [← A.operator_pair]
      change ‖inner ℂ (g i) (P (f i))‖=_
      unfold g
      split_ifs with hi
      · simp [hi]
      · rw [inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),norm_pow,RCLike.norm_ofReal,abs_norm]
        field_simp [norm_ne_zero_iff.2 hi]
        ring
    have henergy := A.early_energy m
    have hfin : (∫⁻ z,‖A.early m z‖ₑ^2 ∂(planarVol.prod planarVol))≠⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (hsBudget_ne_top A.D)) henergy
    have hH := (lp_sq_mem_iff _ _ (A.early_measurable m).aestronglyMeasurable).2 hfin
    have hBessel := actual_cross_kernel_bessel planarVol (Finset.univ:Finset s)
      (fun i=>planarRep (g i)) (fun i=>planarRep (f i))
      (fun i=>planarRep_measurable _) (fun i=>planarRep_measurable _)
      (fun i=>planarRep_mem _) (fun i=>planarRep_mem _)
      (fun i=>by rw [planarRep_toLp,gn]) (by simpa only [planarRep_toLp,f] using ho) _ hH
    simp_rw [← kernelForm_rep] at hBessel
    have hB : ∑ i:s,‖kernelForm (A.early m) (g i) (f i)‖^2≤
        (m:ℝ)*A.D^2*Real.pi*((timeEnergy A.weight.w) univ).toReal := by
      refine hBessel.trans ?_
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (hsBudget_ne_top A.D)) henergy
      rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,hsBudget,ENNReal.toReal_mul,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal Real.pi_pos.le] at hr
      simpa only [mul_assoc] using hr
    have hterm (i:s) : ‖P (f i)‖^2≤2*‖kernelForm (A.early m) (g i) (f i)‖^2+
        8*(tailBudget (w:=A.weight.w) A.D m).toReal^2 := by
      rw [← hpair,A.form_split m]
      have hR := A.late_form_bound m (g i) (f i)
      rw [gn,show ‖f i‖=1 from ho.norm_eq_one i,mul_one,mul_one] at hR
      have hsum := (norm_add_le (kernelForm (A.early m) (g i) (f i)) (kernelForm (A.late m) (g i) (f i))).trans
        (add_le_add_left hR _)
      have hh := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      nlinarith [sq_nonneg (‖kernelForm (A.early m) (g i) (f i)‖-2*(tailBudget (w:=A.weight.w) A.D m).toReal)]
    have hsum : (∑ f∈s,‖A.operator f‖^2)=∑ i:s,‖P (f i)‖^2 := by
      rw [← Finset.sum_attach]
      rfl
    rw [hsum]
    calc
      _ ≤ ∑ i:s,(2*‖kernelForm (A.early m) (g i) (f i)‖^2+8*(tailBudget (w:=A.weight.w) A.D m).toReal^2) :=
        Finset.sum_le_sum fun i _=>hterm i
      _ = 2*(∑ i:s,‖kernelForm (A.early m) (g i) (f i)‖^2)+8*(n:ℝ)*(tailBudget (w:=A.weight.w) A.D m).toReal^2 := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]; ring
      _ ≤ 2*((m:ℝ)*A.D^2*Real.pi*((timeEnergy A.weight.w) univ).toReal)+
          8*(n:ℝ)*(tailBudget (w:=A.weight.w) A.D m).toReal^2 := by linarith
      _ ≤ _ := by
        rw [tailBudget_real_sq]
        obtain ⟨hp,hm⟩ := ceil_log2_bounds n
        change (1+(n:ℝ))≤(2:ℝ)^m at hp
        change (m:ℝ)≤Real.log (1+(n:ℝ))/Real.log 2+1 at hm
        have hlog := log_two_le_log_one_add hn
        have hlogp : 0<Real.log 2 := Real.log_pos (by norm_num)
        have hm' : (m:ℝ)≤2*Real.log (1+(n:ℝ))/Real.log 2 := by
          have h1:= (one_le_div hlogp).2 hlog
          calc (m:ℝ)≤Real.log (1+(n:ℝ))/Real.log 2+1 := hm
            _ ≤ Real.log (1+(n:ℝ))/Real.log 2+Real.log (1+(n:ℝ))/Real.log 2 := add_le_add_left h1 _
            _ = _ := by ring
        have hN : (n:ℝ)/(2:ℝ)^m≤1 := (div_le_one (by positivity)).2 (by linarith)
        let E := A.D^2*((timeEnergy A.weight.w) univ).toReal
        have hE : 0≤E := by positivity
        calc
          _ = 2*(m:ℝ)*Real.pi*E+4*((n:ℝ)/(2:ℝ)^m)*Real.pi*tailScalar^2*E := by dsimp [E]; ring
          _ ≤ 2*(2*Real.log (1+(n:ℝ))/Real.log 2)*Real.pi*E+4*1*Real.pi*tailScalar^2*E := by gcongr
          _ ≤ 2*(2*Real.log (1+(n:ℝ))/Real.log 2)*Real.pi*E+4*(Real.log (1+(n:ℝ))/Real.log 2)*Real.pi*tailScalar^2*E := by
            gcongr; exact (one_le_div hlogp).2 hlog
          _ = _ := by dsimp [operatorPrefixScalar,E,n]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs]
    simp

/-- Literal Lemma 2.1: compactness and standard singular-number prefix
for every actual weighted dispersive kernel. -/
theorem lemma_2_1 (A:DispersiveKernel) :
    IsCompactOperator A.operator ∧ ∀ N:ℕ,
      ∑ i∈range N,singularApprox A.operator i^2≤
      operatorPrefixScalar*A.D^2*((timeEnergy A.weight.w) univ).toReal*Real.log (1+(N:ℝ)) := by
  let B := operatorPrefixScalar*A.D^2*((timeEnergy A.weight.w) univ).toReal
  have hB : 0≤B := by dsimp [B]; have := operatorPrefixScalar_pos; positivity
  have hpre := approximation_prefix_of_ON A.operator B hB A.ON_prefix
  exact ⟨compact_of_approximation_prefix A.operator B hB hpre,hpre⟩

/-- Literal Corollary 2.2: the genuine Schatten approximation-number norm
for 2<q≤3, with explicit absolute factor. -/
theorem corollary_2_2 (A:DispersiveKernel) (q:ℝ) (hq2:2<q) (hq3:q≤3) :
    (∑' i:ℕ,ENNReal.ofReal (singularApprox A.operator i^q))^(1/q:ℝ)≤
      ENNReal.ofReal (Real.sqrt 3*Real.sqrt (operatorPrefixScalar*A.D^2*((timeEnergy A.weight.w) univ).toReal)*(q-2)^(-(1/2:ℝ))) := by
  let K := Real.sqrt (operatorPrefixScalar*A.D^2*((timeEnergy A.weight.w) univ).toReal)
  have hK : 0≤K := Real.sqrt_nonneg _
  have hK2 : K^2=operatorPrefixScalar*A.D^2*((timeEnergy A.weight.w) univ).toReal :=
    Real.sq_sqrt (by have := operatorPrefixScalar_pos; positivity)
  exact actual_schatten_q_of_approximation_prefix A.operator K hK
    (fun N _=>hK2.symm ▸ (lemma_2_1 A).2 N) q hq2 hq3

end
end R367

namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem GeneralKernelWeight.w_ae_integral (G:GeneralKernelWeight) :
    ∀ᵐ t ∂(volume:Measure ℝ), Integrable (fun x:ℝ=>G.W (t,x)^2) ∧
      G.w t=∫ x:ℝ,G.W (t,x)^2 := by
  filter_upwards [G.wExtended_ae_finite] with t ht
  have hm : Measurable (fun x:ℝ=>G.W (t,x)^2) := (G.hW.comp (measurable_const.prodMk measurable_id)).pow_const 2
  have hI : Integrable (fun x:ℝ=>G.W (t,x)^2) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have he (x:ℝ) : ‖G.W (t,x)^2‖ₑ=ENNReal.ofReal (G.W (t,x)^2) := by
      rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp_rw [he]
    exact lt_top_iff_ne_top.2 ht
  refine ⟨hI,?_⟩
  unfold GeneralKernelWeight.w GeneralKernelWeight.wExtended GeneralKernelWeight.V
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _=>sq_nonneg _)]

lemma majorantKernel_rpow (D:ℝ) (hD:0≤D) (z:SpaceTime×SpaceTime) :
    ‖majorantKernel D z‖=D*|z.2.1-z.1.1|^(-(1/2:ℝ)) := by
  rw [majorantKernel_norm D hD,Real.rpow_neg (abs_nonneg _),← Real.sqrt_eq_rpow]

/-- Direct input-to-operator statement matching the manuscript's weighted
dispersive bound and entire finite singular-value prefix, and its
Schatten-q corollary. The exact actual kernel form is part of the output. -/
theorem manuscript_lemma_2_1_corollary_2_2 (G:GeneralKernelWeight) (D:ℝ) (hD:0≤D)
    (K:SpaceTime×SpaceTime→ℂ) (hK:Measurable K)
    (hdom:∀ᵐ z ∂(planarVol.prod planarVol),
      ‖K z‖≤D*G.W z.1*|z.2.1-z.1.1|^(-(1/2:ℝ))*G.W z.2) :
    ∃ T:PlanarL2→L[ℂ] PlanarL2,
      (∀ g f:PlanarL2,inner ℂ g (T f)=kernelForm K g f) ∧
      IsCompactOperator T ∧
      (∀ N:ℕ,∑ i∈range N,singularApprox T i^2≤
        operatorPrefixScalar*D^2*((timeEnergy G.w) univ).toReal*Real.log (1+(N:ℝ))) ∧
      ∀ q:ℝ,2<q→q≤3→
        (∑' i:ℕ,ENNReal.ofReal (singularApprox T i^q))^(1/q:ℝ)≤
          ENNReal.ofReal (Real.sqrt 3*Real.sqrt (operatorPrefixScalar*D^2*((timeEnergy G.w) univ).toReal)*(q-2)^(-(1/2:ℝ))) := by
  let A:DispersiveKernel := ⟨G,D,hD,K,hK,by
    filter_upwards [hdom] with z hz
    rw [majorantKernel_rpow D hD]
    simpa [mul_assoc,mul_comm,mul_left_comm] using hz⟩
  exact ⟨A.operator,A.operator_pair,(lemma_2_1 A).1,(lemma_2_1 A).2,corollary_2_2 A⟩

end
end R367

#print axioms R367.lemma_2_1
#print axioms R367.corollary_2_2
#print axioms R367.manuscript_lemma_2_1_corollary_2_2
#print axioms R367.DispersiveKernel.operator_pair
#print axioms R367.DispersiveKernel.ON_prefix
#print axioms R367.DispersiveKernel.early_energy
#print axioms R367.DispersiveKernel.late_abs_bound
#print axioms R367.GeneralKernelWeight.w_ae_integral
#print axioms R367.GeneralKernelWeight.w_L2_energy
#print axioms R367.actual_cross_kernel_bessel
#print axioms R367.rankAtMost_iff_finrank
#print axioms R367.approximation_prefix_of_ON
#print axioms R367.compact_of_approximation_prefix
#print axioms R367.actual_schatten_q_of_approximation_prefix
