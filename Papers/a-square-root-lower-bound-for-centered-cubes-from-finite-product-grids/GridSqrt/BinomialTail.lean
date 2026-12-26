import GridSqrt.ConditionalGrid
import GridSqrt.FiniteMoments
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual binomial tail, then uniform summation for the precise long
event of the public article. No tail estimate assumed. Draft only. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory ProbabilityTheory Set Filter Finset Real
open scoped ENNReal BigOperators Topology

def binWeight (N : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (N.choose k:ℝ)*q^k*(1-q)^(N-k)

theorem binWeight_nonneg {N k : ℕ} {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    0≤binWeight N q k := by unfold binWeight; positivity

theorem binomial_exp_sum (N : ℕ) (q t : ℝ) :
    (∑ k∈range (N+1),binWeight N q k*exp (t*(k:ℝ)))=
      (1-q+q*exp t)^N := by
  rw [add_comm (1-q), add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [binWeight,show t*(k:ℝ)=(k:ℝ)*t by ring,Real.exp_nat_mul,mul_pow]
  ring

theorem binomial_tail_bound (N h : ℕ) {q t : ℝ}
    (hq : 0≤q) (hq1 : q≤1) (ht : 0<t) :
    (∑ k∈range (N+1),if h≤k then binWeight N q k else 0) ≤
      exp (-t*(h:ℝ)+(N:ℝ)*q*(exp t-1)) := by
  have hstep (k : ℕ) :
      (if h≤k then binWeight N q k else 0)≤
        exp (-t*(h:ℝ))*(binWeight N q k*exp (t*(k:ℝ))) := by
    by_cases hk : h≤k
    · rw [if_pos hk]
      have hkn : (h:ℝ)≤k := by exact_mod_cast hk
      have hp : 1≤exp (-t*(h:ℝ)+t*(k:ℝ)) :=
        Real.one_le_exp_iff.mpr (by nlinarith)
      rw [show exp (-t*(h:ℝ))*(binWeight N q k*exp (t*(k:ℝ)))=
          binWeight N q k*exp (-t*(h:ℝ)+t*(k:ℝ)) by rw [Real.exp_add];ring]
      exact le_mul_of_one_le_right (binWeight_nonneg hq hq1) hp
    · rw [if_neg hk]
      positivity [binWeight_nonneg (N:=N) (k:=k) hq hq1]
  have hsum := Finset.sum_le_sum (s:=range (N+1)) (fun k _=>hstep k)
  rw [←Finset.mul_sum,binomial_exp_sum] at hsum
  have hx : 0≤q*(exp t-1) :=
    mul_nonneg hq (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le))
  have hp := Real.add_one_le_exp (q*(exp t-1))
  have hleft : 0≤1-q+q*exp t := add_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hq (Real.exp_pos _).le)
  have hpow : (1-q+q*exp t)^N≤(exp (q*(exp t-1)))^N :=
    pow_le_pow_left₀ hleft (by linarith) N
  refine hsum.trans ?_
  rw [Real.exp_add,show (N:ℝ)*q*(exp t-1)=(N:ℝ)*(q*(exp t-1)) by ring,
    Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

theorem binomial_tail_rho (N h : ℕ) {q ρ : ℝ} (hq : 0≤q) (hq1 : q≤1)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hmean : (N:ℝ)*q≤ρ*(h:ℝ)) :
    (∑ k∈range (N+1),if h≤k then binWeight N q k else 0)≤
      exp (-(h:ℝ)*(log (1/ρ)-1+ρ)) := by
  have ht : 0<log (1/ρ) := Real.log_pos ((one_lt_div hρ).2 (by simpa using hρ1))
  refine (binomial_tail_bound N h hq hq1 ht).trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log (by positivity : 0<1/ρ)]
  have hh : 0≤1/ρ-1 := by
    exact sub_nonneg.mpr ((le_div_iff₀ hρ).mpr (by linarith))
  have hmul := mul_le_mul_of_nonneg_right hmean hh
  have he : ρ*(h:ℝ)*(1/ρ-1)=(h:ℝ)*(1-ρ) := by field_simp [hρ.ne']
  rw [he] at hmul
  linarith

/-- The finite upper-tail set of an actual count, when its range is
bounded a.e. and every level has the literal binomial probability. -/
theorem actual_count_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω→ℕ)
    (hX : Measurable X) (N h : ℕ) (q : ℝ)
    (hN : ∀ᵐ w ∂μ,X w≤N) (hmass : ∀ k,μ.real {w | X w=k}=binWeight N q k) :
    μ.real {w | h≤X w}=
      ∑ k∈range (N+1),if h≤k then binWeight N q k else 0 := by
  let S := (range (N+1)).filter (fun k=>h≤k)
  have he : {w | h≤X w}=ᵐ[μ] ⋃ k∈S,{w | X w=k} := by
    filter_upwards [hN] with w hw
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,S,Finset.mem_filter,Finset.mem_range]
    constructor
    · intro hg
      exact ⟨X w,⟨by omega,hg⟩,rfl⟩
    · rintro ⟨k,hk,he⟩
      rw [he]; exact hk.2
  have hdisj : PairwiseDisjoint (↑S : Set ℕ) (fun k=>{w | X w=k}) := by
    intro a ha b hb hab
    change Disjoint {w | X w=a} {w | X w=b}
    rw [Set.disjoint_left]
    intro w hw hw'
    exact hab (hw.symm.trans hw')
  rw [measureReal_congr he,measureReal_biUnion_finset hdisj
    (fun k _=>hX (measurableSet_singleton k)),Finset.sum_congr rfl (fun k _=>hmass k)]
  unfold S
  rw [Finset.sum_filter]


/-- The actual number of fresh doubles, written as a finite sum of
measurable coordinate indicators. -/
theorem newCount_measurable (n m j h : ℕ) : Measurable (@newCount n m j h) := by
  have he : (@newCount n m j h) = fun w=>
      ∑ i : Fin n, if rawCapture (side n (j+h)) (w i)=2 ∧
        rawCapture (side n j) (w i)≠2 then (1:ℕ) else 0 := by
    funext w
    unfold newCount
    have he' : doubleCoords (j+h) w \ doubleCoords j w =
        Finset.univ.filter (fun i=>rawCapture (side n (j+h)) (w i)=2 ∧
          rawCapture (side n j) (w i)≠2) := by
      ext i
      simp [doubleCoords]
    rw [he',←Finset.sum_filter,Finset.sum_const]
    simp
  rw [he]
  apply Finset.measurable_sum
  intro i _
  have hproj : Measurable (fun w : RawGrid n m=>w i) := measurable_pi_apply i
  have ha := (rawCapture_measurable m (side n (j+h))).comp hproj
  have hb := (rawCapture_measurable m (side n j)).comp hproj
  exact Measurable.ite ((ha (measurableSet_singleton 2)).inter
    (hb (measurableSet_singleton 2)).compl) measurable_const measurable_const

theorem newCount_ae_le {n m j h : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) (hp : 0<pAt n j) (D : Finset (Fin n)) (hD : D.card=j) :
    ∀ᵐ w ∂conditionedLaw n m j D,newCount j h w≤n-j := by
  filter_upwards [newCount_ae_occurrence (h:=h) hn hm hj hp D] with w he
  rw [he]
  unfold occurrenceCount occurrencePattern
  exact (Finset.card_filter_le _ _).trans (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),Finset.card_univ,
        Fintype.card_fin,hD])

theorem pAt_lt_one {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) : pAt n j<1 :=
  (pAt_le_P hn hm hj).trans_lt (P_lt_one hm)

theorem conditional_mean_identity {n m j h : ℕ} (hn : 0<n) (hm : 4≤m)
    (hjh : j+h≤lastScale n m) :
    ((n-j:ℕ):ℝ)*(F (pAt n j) (pAt n h)/(1-pAt n j)) =
      (n:ℝ)*F (pAt n j) (pAt n h) := by
  have hj : j≤lastScale n m := by omega
  have hp1 := pAt_lt_one hn hm hj
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hjnR : (j:ℝ)<n := by simpa only [one_mul] using (div_lt_iff₀ hnr).mp (by simpa [pAt] using hp1 : (j:ℝ)/n<1)
  have hjn : j≤n := by exact_mod_cast hjnR.le
  rw [Nat.cast_sub hjn]
  have he : (n:ℝ)*(1-pAt n j)=(n:ℝ)-(j:ℝ) := by
    unfold pAt
    field_simp [hnr.ne']
  field_simp [sub_ne_zero.mpr hp1.ne']
  rw [←he]
  ring

theorem conditional_newCount_tail {n m j h : ℕ}
    (hn : 0<n) (hm : 4≤m) (hjh : j+h≤lastScale n m)
    (hp : 0<pAt n j) (D : Finset (Fin n)) (hD : D.card=j) :
    (conditionedLaw n m j D).real {w | h≤newCount j h w}≤
      exp (-(h:ℝ)*(log (1/rho m)-1+rho m)) := by
  have hj : j≤lastScale n m := by omega
  have hp1 := pAt_lt_one hn hm hj
  have hpP := pAt_le_P hn hm hj
  have hpu : pAt n j+pAt n h≤P m := by rw [←pAt_add]; exact pAt_le_P hn hm hjh
  let q := F (pAt n j) (pAt n h)/(1-pAt n j)
  let μ := conditionedLaw n m j D
  letI : IsProbabilityMeasure μ := conditioned_grid_probability hn hm hj hp D
  let ν := cond (coordLaw m (side n j)) (oldDouble m (pAt n j))ᶜ
  letI : IsProbabilityMeasure (coordLaw m (side n j)) :=
    coordLaw_probability hm (side_pos _ _)
  have hν : IsProbabilityMeasure ν := by
    unfold ν
    apply cond_isProbabilityMeasure
    have he := oldSingle_real hm hp.le hpP
    change (coordLaw m (side n j)).real _ = _ at he
    intro hzero
    rw [Measure.real,hzero,ENNReal.toReal_zero] at he
    linarith
  letI := hν
  have hqeq : ν.real (oldDouble m (pAt n j+pAt n h))=q :=
    conditional_single_future hm hp.le (pAt_nonneg _ _) hpu
  have hq : 0≤q := hqeq ▸ measureReal_nonneg
  have hq1 : q≤1 := hqeq ▸ (measureReal_le_one (μ:=ν) (s:=oldDouble m (pAt n j+pAt n h)))
  have hmean : ((n-j:ℕ):ℝ)*q≤rho m*(h:ℝ) := by
    change ((n-j:ℕ):ℝ)*(F (pAt n j) (pAt n h)/(1-pAt n j))≤_
    rw [conditional_mean_identity hn hm hjh]
    have hF := (F_upper hm hp.le (pAt_nonneg _ _) hpu).trans
      (secant_bound hm (pAt_nonneg _ _) (by linarith : pAt n h≤P m))
    have he := mul_le_mul_of_nonneg_left hF (show (0:ℝ)≤n by positivity)
    have hnr : (0:ℝ)<n := by exact_mod_cast hn
    have he' : (n:ℝ)*(rho m*pAt n h)=rho m*(h:ℝ) := by
      unfold pAt;field_simp [hnr.ne']
    rw [he'] at he
    exact he
  change μ.real _≤_
  rw [actual_count_tail μ (newCount j h) (newCount_measurable n m j h) (n-j) h q
    (newCount_ae_le hn hm hj hp D hD) (conditioned_newCount_binomial hn hm hjh hp D hD)]
  exact binomial_tail_rho _ _ hq hq1 (rho_bounds hm).1 (rho_bounds hm).2 hmean


/-- The uniform rate of Lemma 3.3 is a genuine scalar geometric tail. -/
def tailRate (m : ℕ) : ℝ := Real.exp (-(Real.log (1/rho m)-1+rho m))

theorem tailRate_bounds {m : ℕ} (hm : 4≤m) : 0<tailRate m ∧ tailRate m<1 := by
  refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr ?_⟩
  exact neg_neg_of_pos (chernoff_rate_pos (rho_bounds hm).1 (rho_bounds hm).2)

theorem tailRate_pow (m h : ℕ) : (tailRate m)^h=
    exp (-(h:ℝ)*(log (1/rho m)-1+rho m)) := by
  unfold tailRate
  rw [←Real.exp_nat_mul]
  congr 1
  ring

def tailBound (m n : ℕ) : ℝ := (tailRate m)^(halfWindow n)/(1-tailRate m)

theorem finite_geometric_tail (S : Finset ℕ) (H : ℕ)
    (hS : ∀ h∈S,H≤h) {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    (∑ h∈S,r^h)≤r^H/(1-r) := by
  let T := S.image (fun h=>h-H)
  have hi : Set.InjOn (fun h : ℕ=>h-H) S := by
    intro x hx y hy he
    have hx' := hS x hx
    have hy' := hS y hy
    change x-H=y-H at he
    omega
  have he : (∑ h∈S,r^h)=r^H*∑ k∈T,r^k := by
    unfold T
    rw [Finset.sum_image hi,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [←pow_add,show H+(h-H)=h by have hh' := hS h hh;omega]
  rw [he,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr H)
  exact ((summable_geometric_of_lt_one hr hr1).sum_le_tsum T
    (fun k _=>pow_nonneg hr k)).trans_eq (tsum_geometric_of_lt_one hr hr1)

theorem halfWindow_tendsto : Tendsto halfWindow atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem tailBound_tendsto {m : ℕ} (hm : 4≤m) :
    Tendsto (tailBound m) atTop (𝓝 0) := by
  have hb := tailRate_bounds hm
  unfold tailBound
  simpa [div_eq_mul_inv] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.1.le hb.2).comp halfWindow_tendsto).mul_const
      (1-tailRate m)⁻¹

/-- Actual long event at the same center and all later scales, with
explicit bound independent of j and D. -/
theorem conditional_long_bound {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hp : 0<pAt n j) (D : Finset (Fin n)) (hD : D.card=j) :
    (conditionedLaw n m j D).real (longEvent j)≤tailBound m n := by
  let S := (range (lastScale n m+1)).filter
    (fun h=>halfWindow n<h ∧ j+h≤lastScale n m)
  have he : longEvent (n:=n) (m:=m) j = ⋃ h∈S,{w | h≤newCount j h w} := by
    ext w
    simp only [longEvent,Set.mem_setOf_eq,Set.mem_iUnion,S,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨h,hh,hjh,hnew⟩
      exact ⟨h,⟨by omega,hh,hjh⟩,hnew⟩
    · rintro ⟨h,⟨_,hh,hjh⟩,hnew⟩
      exact ⟨h,hh,hjh,hnew⟩
  rw [he]
  refine (measureReal_biUnion_finset_le S _).trans ?_
  refine (Finset.sum_le_sum (g:=fun h=>tailRate m^h) ?_).trans ?_
  · intro h hh
    have hjh := (Finset.mem_filter.mp hh).2.2
    rw [tailRate_pow]
    exact conditional_newCount_tail hn hm hjh hp D hD
  · unfold tailBound
    exact finite_geometric_tail S (halfWindow n)
      (fun h hh=>(Finset.mem_filter.mp hh).2.1.le)
      (tailRate_bounds hm).1.le (tailRate_bounds hm).2

/-- Public Lemma 3.3, with exact quantifiers (stronger: every p>0). -/
theorem paper_lemma_3_3 {m : ℕ} (hm : 4≤m) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ (j : ℕ) (D : Finset (Fin n)), 0<pAt n j → D.card=j →
        (conditionedLaw n m j D).real (longEvent j)<ε := by
  intro ε hε
  have he : ∀ᶠ n : ℕ in atTop,tailBound m n<ε :=
    (tendsto_order.1 (tailBound_tendsto hm)).2 _ hε
  filter_upwards [he,eventually_gt_atTop 0] with n hnlim hn j D hp hD
  exact (conditional_long_bound hn hm hp D hD).trans_lt hnlim

end GridSqrt
