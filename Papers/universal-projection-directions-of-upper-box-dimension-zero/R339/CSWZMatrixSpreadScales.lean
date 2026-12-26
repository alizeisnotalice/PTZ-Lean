import R339.CSWZMatrixSpreadGeometry
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma dyScale_succ (q:ℕ):dyScale (q+1)=dyScale q/2 := by
  rw [dyScale_add_nat]
  norm_num [dyScale,div_eq_mul_inv]

lemma dyScale_pow_two_cancel (M:ℕ):((2:ℝ)^M)*dyScale M=1 := by
  unfold dyScale
  rw [←mul_pow,mul_inv_cancel₀ (by norm_num:(2:ℝ)≠0),one_pow]

/-- Exact dyadic size bin for a positive multiplier lambda,
uniform with respect to all the source scale indices. -/
theorem dyadic_multiplier_bin (M:ℕ)(lam:ℝ)(hlam:0 < lam)(hM:lam ≤ (2:ℝ)^M):
    ∃q:ℕ,(2:ℝ)^M*dyScale (q+1) < lam∧lam ≤ (2:ℝ)^M*dyScale q := by
  have hT:∀ᶠ j:ℕ in atTop,(2:ℝ)^M*dyScale j < lam := by
    simpa only [Real.rpow_one,mul_zero] using ((dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).const_mul ((2:ℝ)^M)).eventually (gt_mem_nhds (by simpa using hlam : ((2:ℝ)^M)*0<lam))
  obtain ⟨j,hj⟩ := eventually_atTop.mp hT
  have hE:∃n:ℕ,(2:ℝ)^M*dyScale n < lam := ⟨j,hj j le_rfl⟩
  let n := Nat.find hE
  have hN:(2:ℝ)^M*dyScale n < lam := Nat.find_spec hE
  have hn:0 < n := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he] at hN
    simp [dyScale] at hN
    exact (not_lt_of_ge hM) hN
  let q := n-1
  refine ⟨q,?_,?_⟩
  · have he:q+1=n := by unfold q;omega
    rwa [he]
  · have hq:q<n:=Nat.sub_lt hn (by norm_num)
    exact le_of_not_gt (Nat.find_min hE hq)

lemma multiplier_bin_log_bound {M j q:ℕ}{lam κ:ℝ}
    (h:dyScale j^κ ≤ lam)(hlam:lam ≤ (2:ℝ)^M*dyScale q):
    (q:ℝ) ≤ (M:ℝ)+κ*(j:ℝ) := by
  have H := Real.log_le_log (Real.rpow_pos_of_pos (dyScale_pos j) κ) (h.trans hlam)
  rw [dyScale_pow_exp,Real.log_exp,Real.log_mul (by positivity) (dyScale_pos _).ne',Real.log_pow] at H
  have he:Real.log (dyScale q)=-(q:ℝ)*Real.log 2 := by unfold dyScale;rw [Real.log_pow,Real.log_inv];ring
  rw [he] at H
  have hLog:0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_right hLog).mp
  nlinarith only [H]

lemma multiplier_scaled_radius {M C q i:ℕ}{lam:ℝ}(hqi:q ≤ i)
    (hL:(2:ℝ)^M*dyScale (q+1) < lam)(hU:lam ≤ (2:ℝ)^M*dyScale q):
    dyScale (C+1)*dyScale i < lam*dyScale (i-q+M+C)∧
      lam*dyScale (i-q+M+C) ≤ dyScale C*dyScale i := by
  let s := dyScale (i-q+M+C)
  have hs:0 < s := dyScale_pos _
  have hUpper:((2:ℝ)^M)*dyScale q*s=dyScale C*dyScale i := by
    unfold s
    rw [mul_assoc,←dyScale_add_nat,show q+(i-q+M+C)=M+(C+i) by omega,dyScale_add_nat,←mul_assoc,dyScale_pow_two_cancel]
    rw [one_mul,dyScale_add_nat]
  have hLower:((2:ℝ)^M)*dyScale (q+1)*s=dyScale (C+1)*dyScale i := by
    rw [dyScale_succ]
    calc
      _=((2:ℝ)^M*dyScale q*s)/2 := by ring
      _=(dyScale C*dyScale i)/2 := by rw [hUpper]
      _=_ := by rw [dyScale_succ];ring
  have hT1 := mul_lt_mul_of_pos_right hL hs
  have hT2 := mul_le_mul_of_nonneg_right hU hs.le
  rw [hLower] at hT1
  rw [hUpper] at hT2
  exact ⟨hT1,hT2⟩

lemma dyadic_bottom_loss {i J K:ℕ}(hi:i+K ≤ J):
    dyScale J ≤ dyScale K*dyScale i := by
  rw [←dyScale_add_nat]
  exact dyScale_le _ _ (by omega)

theorem singular_index_trim (S:Finset ℕ)(J q K:ℕ)(hS:S⊆Finset.range (J+1)):
    let G := S.filter fun i=>q ≤ i∧i+K ≤ J
    S.card ≤ G.card+q+K := by
  dsimp only
  let G := S.filter fun i=>q ≤ i∧i+K ≤ J
  let U := S.filter fun i=>i < q
  let V := S.filter fun i=>J < i+K
  have hSU:S⊆G∪U∪V := by
    intro i hi
    by_cases h1:q ≤ i
    · by_cases h2:i+K ≤ J
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,h1,h2⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,lt_of_not_ge h2⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,lt_of_not_ge h1⟩))))
  have hUc:U.card ≤ q := by
    rw [←Finset.card_range q]
    exact Finset.card_le_card fun i hi=>Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hVj:∀i∈V,i ≤ J := fun i hi=>Nat.le_of_lt_succ (Finset.mem_range.mp (hS (Finset.mem_filter.mp hi).1))
  have hInj:Set.InjOn (fun i:ℕ=>J-i) (V:Set ℕ) := by
    intro i hi l hl he
    have hI := hVj i hi
    have hL := hVj l hl
    change J-i=J-l at he
    omega
  have hVsub:V.image (fun i=>J-i)⊆Finset.range K := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    have H: J < l+K := (Finset.mem_filter.mp hl).2
    have H':l ≤ J := hVj l hl
    exact Finset.mem_range.mpr (by omega)
  have hVc := Finset.card_le_card hVsub
  rw [Finset.card_image_of_injOn hInj,Finset.card_range] at hVc
  have H1 := Finset.card_le_card hSU
  have H2 := Finset.card_union_le (G∪U) V
  have H3 := Finset.card_union_le G U
  change S.card ≤ G.card+q+K
  omega

/-- Actual geometric size requirements for all fine-scale
matrix normal pullbacks. K is fixed; only multiplier bin
q can depend on b and the finest resolution. -/
theorem matrix_scale_parameters (k m M:ℕ)(γ:ℝ)(hγ:0 < γ):
    ∃C K:ℕ,∃β:ℝ,0 < β∧β ≤ γ∧M+C ≤ K∧
      ∀lam:ℝ,0 < lam→lam ≤ (2:ℝ)^M→∀J q i:ℕ,q ≤ i→i+K ≤ J→
      (2:ℝ)^M*dyScale (q+1) < lam→lam ≤ (2:ℝ)^M*dyScale q→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(lam+1)*dyScale J+lam*s ≤ r/((k:ℝ)+1)∧
      β*r+(lam+1)*dyScale J < lam*(γ*s/(((k*m:ℕ):ℝ)+1)) := by
  have hT:∀ᶠ C:ℕ in atTop,dyScale C < 1/(4*((k:ℝ)+1)) := by
    simpa only [Real.rpow_one] using (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).eventually (gt_mem_nhds (by positivity:0 < (1:ℝ)/(4*((k:ℝ)+1))))
  obtain ⟨C,hC'⟩ := eventually_atTop.mp hT
  have hC:dyScale C ≤ 1/(4*((k:ℝ)+1)) := (hC' C le_rfl).le
  let β := γ*dyScale (C+1)/(4*(((k*m:ℕ):ℝ)+1))
  have hβ:0 < β := div_pos (mul_pos hγ (dyScale_pos _)) (by positivity)
  have hβγ:β ≤ γ := by
    unfold β
    apply (div_le_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left (dyScale_le_one (C+1)) hγ.le
    nlinarith [Nat.cast_nonneg (α := ℝ) (k*m)]
  let c:ℝ := 2*((2:ℝ)^M+1)
  have hc:0 < c := by unfold c;positivity
  have hMin:0 < min (1/(4*((k:ℝ)+1))) β := lt_min (by positivity) hβ
  have hLimit:c*0 < min (1/(4*((k:ℝ)+1))) β := by simpa using hMin
  have hT':∀ᶠ K:ℕ in atTop,c*dyScale K < min (1/(4*((k:ℝ)+1))) β := by
    simpa only [Real.rpow_one,mul_zero] using ((dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).const_mul c).eventually (gt_mem_nhds hLimit)
  obtain ⟨K0,hK0⟩ := eventually_atTop.mp hT'
  let K := max K0 (M+C)
  have hK := hK0 K (le_max_left _ _)
  have hK1:c*dyScale K ≤ 1/(4*((k:ℝ)+1)) := hK.le.trans (min_le_left _ _)
  have hK2:c*dyScale K ≤ β := hK.le.trans (min_le_right _ _)
  refine ⟨C,K,β,hβ,hβγ,le_max_right _ _,?_⟩
  intro lam hlam hlamM J q i hqi hiJ hBinL hBinU
  dsimp only
  let r := dyScale i
  let s := dyScale (i-q+M+C)
  have hr:0 < r := dyScale_pos _
  have hs:0 < s := dyScale_pos _
  obtain ⟨hRadL,hRadU⟩ := multiplier_scaled_radius (M := M) (C := C) hqi hBinL hBinU
  have hδ:dyScale J ≤ dyScale K*r := dyadic_bottom_loss hiJ
  have hF:(2*(lam+1))*dyScale J ≤ c*dyScale K*r := by
    calc
      _ ≤ (2*(lam+1))*(dyScale K*r) := mul_le_mul_of_nonneg_left hδ (by positivity)
      _=(2*(lam+1)) * dyScale K *r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold c;linarith only [hlamM]) (dyScale_pos _).le) hr.le
  have hNear:2*(lam+1)*dyScale J+lam*s ≤ r/((k:ℝ)+1) := by
    have H1 := mul_le_mul_of_nonneg_right hK1 hr.le
    have H2:lam*s ≤ (1/(4*((k:ℝ)+1)))*r := hRadU.trans (mul_le_mul_of_nonneg_right hC hr.le)
    have H3:((1:ℝ)/(4*((k:ℝ)+1)))*r=r/(4*((k:ℝ)+1)) := by ring
    rw [H3] at H1 H2
    have hBase:r/(4*((k:ℝ)+1))=r/((k:ℝ)+1)/4 := by field_simp [show ((k:ℝ)+1)≠0 by positivity] <;> ring <;> simp
    rw [hBase] at H1 H2
    have hP:0 ≤ r/((k:ℝ)+1) := by positivity
    linarith only [hF,H1,H2,hP]
  have hErr:(lam+1)*dyScale J ≤ β*r := by
    have H1 := mul_le_mul_of_nonneg_right hK2 hr.le
    have H2:0 ≤ (lam+1)*dyScale J := mul_nonneg (by linarith only [hlam]) (dyScale_pos J).le
    linarith only [hF,H1,H2]
  have hTgt:2*β*r < lam*(γ*s/(((k*m:ℕ):ℝ)+1)) := by
    have hD:0 < (((k*m:ℕ):ℝ)+1) := by positivity
    have H := mul_lt_mul_of_pos_right hRadL (div_pos hγ hD)
    have H1:dyScale (C+1)*r*(γ/(((k*m:ℕ):ℝ)+1))=4*β*r := by unfold β;field_simp [hD.ne'] <;> ring
    have H2:lam*s*(γ/(((k*m:ℕ):ℝ)+1))=lam*(γ*s/(((k*m:ℕ):ℝ)+1)) := by ring
    rw [H1,H2] at H
    linarith only [H,mul_pos hβ hr]
  exact ⟨hNear,by linarith only [hErr,hTgt]⟩
end
end R339.CSWZ
