import R411.HonzikEvenMoment
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- The genuine translated interval average in a physical direction. -/
def honzikSlideAvg {n : ℕ} (h : DVec n→ℂ) (v : DVec n) (a : ℝ) (x : DVec n) : ℂ :=
  (∫ t in (0:ℝ)..a, h (x+t•v))/(a:ℂ)

def honzikSlideDiff {n : ℕ} (h : DVec n→ℂ) (v : DVec n) (a : ℝ) (x : DVec n) : ℂ :=
  (honzikSlideAvg h v a x-honzikSlideAvg h v a (x+a•v))/2

lemma honzikSlideAvg_continuous {n : ℕ} {h : DVec n→ℂ} (hh : Continuous h)
    (v : DVec n) (a : ℝ) : Continuous (honzikSlideAvg h v a) := by
  unfold honzikSlideAvg
  have H : Continuous (Function.uncurry (fun (x : DVec n) (t : ℝ)=>h (x+t•v))) := by
    exact hh.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' H 0 a).div_const _

lemma honzikSlideDiff_continuous {n : ℕ} {h : DVec n→ℂ} (hh : Continuous h)
    (v : DVec n) (a : ℝ) : Continuous (honzikSlideDiff h v a) := by
  unfold honzikSlideDiff
  exact ((honzikSlideAvg_continuous hh v a).sub
    ((honzikSlideAvg_continuous hh v a).comp (continuous_id.add continuous_const))).div_const _

/-- The parent average equals the mean of the true two child averages. -/
lemma honzikSlideAvg_split {n : ℕ} {h : DVec n→ℂ} (hh : Continuous h)
    (v : DVec n) (a : ℝ) (ha : 0 < a) (x : DVec n) :
    honzikSlideAvg h v (2*a) x =
      (honzikSlideAvg h v a x+honzikSlideAvg h v a (x+a•v))/2 := by
  have hC : Continuous (fun t : ℝ=>h (x+t•v)) :=
    hh.comp (continuous_const.add (continuous_id.smul continuous_const))
  have H := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ:=volume) 0 a) (hC.intervalIntegrable (μ:=volume) a (2*a))
  have hshift : (∫ t in (0:ℝ)..a, h (x+a•v+t•v)) =
      ∫ t in a..(2*a), h (x+t•v) := by
    simp_rw [add_assoc, ← add_smul, add_comm a]
    simpa only [zero_add,show a+a=2*a by ring] using
      (intervalIntegral.integral_comp_add_right (a:=0) (b:=a) (fun t=>h (x+t•v)) a)
  unfold honzikSlideAvg
  rw [hshift,← H]
  push_cast
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  left
  ring

def honzikSlidingTree {n : ℕ} {I : Type*} (h : I→DVec n→ℂ)
    (v : DVec n) (L : ℝ) (x : DVec n) (k j : ℕ) (i : I) : ℂ :=
  honzikSlideAvg (h i) v (L/(2:ℝ)^k) (x+((j:ℝ)*(L/(2:ℝ)^k))•v)

lemma honzikSliding_half (L : ℝ) (k : ℕ) :
    L/(2:ℝ)^k=2*(L/(2:ℝ)^(k+1)) := by
  rw [pow_succ]
  ring

lemma honzikSliding_left {n : ℕ} (v : DVec n) (L : ℝ) (x : DVec n) (k j : ℕ) :
    x+(((2*j:ℕ):ℝ)*(L/(2:ℝ)^(k+1)))•v =
      x+((j:ℝ)*(L/(2:ℝ)^k))•v := by
  push_cast
  rw [honzikSliding_half L k]
  ring_nf

lemma honzikSliding_right {n : ℕ} (v : DVec n) (L : ℝ) (x : DVec n) (k j : ℕ) :
    x+(((2*j+1:ℕ):ℝ)*(L/(2:ℝ)^(k+1)))•v =
      (x+((j:ℝ)*(L/(2:ℝ)^k))•v)+(L/(2:ℝ)^(k+1))•v := by
  push_cast
  rw [honzikSliding_half L k,add_assoc,← add_smul]
  ring_nf

lemma honzikSlidingTree_average {n : ℕ} {I : Type*}
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i))
    (v : DVec n) (L : ℝ) (hL : 0 < L) (x : DVec n) (k j : ℕ) (i : I) :
    honzikSlidingTree h v L x k j i =
      (honzikSlidingTree h v L x (k+1) (2*j) i+
       honzikSlidingTree h v L x (k+1) (2*j+1) i)/2 := by
  unfold honzikSlidingTree
  rw [honzikSliding_left,honzikSliding_right]
  conv_lhs => arg 3; rw [honzikSliding_half L k]
  exact honzikSlideAvg_split (hh i) v _ (by positivity) _

lemma honzikSlidingTree_diff {n : ℕ} {I : Type*} (h : I→DVec n→ℂ)
    (v : DVec n) (L : ℝ) (x : DVec n) (k j : ℕ) :
    honzikComplexTreeDiff (honzikSlidingTree h v L x) k j =
      fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)) (x+((j:ℝ)*(L/(2:ℝ)^k))•v) := by
  funext i
  unfold honzikComplexTreeDiff honzikSlidingTree honzikSlideDiff
  rw [honzikSliding_left,honzikSliding_right]

def honzikFamilyEnergy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>h i x))

lemma honzikFamilyMax_continuous {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) :
    Continuous (fun x=>honzikComplexMaxSq s hs (fun i=>h i x)) := by
  unfold honzikComplexMaxSq
  exact Continuous.finset_sup'_apply hs (fun i hi=>(hh i).norm.pow 2)

lemma honzikFamilyMax_measurable {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) :
    Measurable (fun x=>ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>h i x))) :=
  ENNReal.measurable_ofReal.comp (honzikFamilyMax_continuous s hs h hh).measurable

/-- Integrating over every possible root location removes all dyadic boundary
losses. Every child contributes the same translated integral. -/
lemma honzikShiftedSum_energy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) (k : ℕ)
    (z : ℕ→DVec n) :
    (∫⁻ x, ENNReal.ofReal
      ((∑ j∈ Finset.range (2^k), honzikComplexMaxSq s hs (fun i=>h i (x+z j)))/((2:ℝ)^k))) =
      honzikFamilyEnergy s hs h := by
  let F (x : DVec n) := ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>h i x))
  have hF : Measurable F := honzikFamilyMax_measurable s hs h hh
  have hM (j : ℕ) : Measurable (fun x=>F (x+z j)) := hF.comp (continuous_id.add continuous_const).measurable
  have HE (x : DVec n) :
      ENNReal.ofReal ((∑ j∈ Finset.range (2^k), honzikComplexMaxSq s hs (fun i=>h i (x+z j)))/((2:ℝ)^k))
      = (∑ j∈ Finset.range (2^k),F (x+z j))*(ENNReal.ofReal ((2:ℝ)^k))⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_sum_of_nonneg
      (fun j hj=>honzikComplexMaxSq_nonneg s hs _),div_eq_mul_inv]
  simp_rw [HE]
  rw [lintegral_mul_const _ (Finset.measurable_sum _ (fun j hj=>hM j)),
    lintegral_finset_sum _ (fun j hj=>hM j)]
  have hTrans (j : ℕ) : (∫⁻ (x : DVec n), F (x+z j)) = ∫⁻ x,F x :=
    (measurePreserving_add_right volume (z j)).lintegral_comp hF
  simp_rw [hTrans,Finset.sum_const,Finset.card_range,nsmul_eq_mul, Nat.cast_pow]
  rw [ENNReal.ofReal_pow (by norm_num),show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num]
  norm_num only [Nat.cast_ofNat]
  rw [mul_comm ((2:ℝ≥0∞)^k) _,← div_eq_mul_inv,ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]
  rfl

lemma honzikSlideRoot_zero {n : ℕ} {I : Type*} (h : I→DVec n→ℂ)
    (v : DVec n) (L : ℝ) (x : DVec n) :
    honzikSlidingTree h v L x 0 0 = fun i=>honzikSlideAvg (h i) v L x := by
  funext i
  simp [honzikSlidingTree]

/-- Finite physical sliding average maximum L² bound, with its actual
signed Haar interval increments; no square-function assumption. -/
theorem honzikSliding_logEnergy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) (v : DVec n)
    (L : ℝ) (hL : 0 < L) (K : ℕ) :
    honzikFamilyEnergy s hs (fun i=>honzikSlideAvg (h i) v (L/(2:ℝ)^K)) ≤
      ENNReal.ofReal ((24/Real.log 2)*Real.log (2+(s.card:ℝ)))*
        (honzikFamilyEnergy s hs (fun i=>honzikSlideAvg (h i) v L)+
          ∑ k∈ Finset.range K,honzikFamilyEnergy s hs
            (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)))) := by
  let C := (24/Real.log 2)*Real.log (2+(s.card:ℝ))
  have hC : 0 ≤ C := by
    have h0 := Real.log_pos (show 1 < (2:ℝ) by norm_num)
    have h1 := Real.log_nonneg (show 1 ≤ 2+(s.card:ℝ) by linarith [show 0≤(s.card:ℝ) by positivity])
    positivity
  let A (x : DVec n) := ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>honzikSlideAvg (h i) v L x))
  let B (k : ℕ) (x : DVec n) := ENNReal.ofReal
      ((∑ j∈ Finset.range (2^k), honzikComplexMaxSq s hs
        (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)) (x+((j:ℝ)*(L/(2:ℝ)^k))•v)))/((2:ℝ)^k))
  let T (x : DVec n) := ENNReal.ofReal
    ((∑ j∈ Finset.range (2^K), honzikComplexMaxSq s hs (fun i=>honzikSlideAvg (h i) v
      (L/(2:ℝ)^K) (x+((j:ℝ)*(L/(2:ℝ)^K))•v)))/((2:ℝ)^K))
  have hA : Measurable A := honzikFamilyMax_measurable s hs _ (fun i=>honzikSlideAvg_continuous (hh i) _ _)
  have hB (k : ℕ) : Measurable (B k) := by
    unfold B
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro j hj
    exact ((honzikFamilyMax_continuous s hs _ (fun i=>honzikSlideDiff_continuous (hh i) _ _)).comp
      (continuous_id.add continuous_const)).measurable
  have hP (x : DVec n) : T x ≤ ENNReal.ofReal C*(A x+∑ k∈ Finset.range K,B k x) := by
    have H := honzikComplexTree_logMax s hs (honzikSlidingTree h v L x) K
       (fun k hk j hj i=>honzikSlidingTree_average h hh v L hL x k j i)
    simp_rw [honzikSlidingTree_diff,honzikSlideRoot_zero] at H
    have h := ENNReal.ofReal_le_ofReal H
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add
      (honzikComplexMaxSq_nonneg s hs _) (Finset.sum_nonneg (fun k hk=>div_nonneg
        (Finset.sum_nonneg (fun j hj=>honzikComplexMaxSq_nonneg s hs _)) (by positivity))),
      ENNReal.ofReal_sum_of_nonneg (fun k hk=>div_nonneg
        (Finset.sum_nonneg (fun j hj=>honzikComplexMaxSq_nonneg s hs _)) (by positivity))] at h
    exact h
  have H := lintegral_mono (μ:=volume) hP
  rw [lintegral_const_mul _ (hA.add (Finset.measurable_sum _ (fun k hk=>hB k))),
      lintegral_add_left hA,lintegral_finset_sum _ (fun k hk=>hB k)] at H
  have hT : (∫⁻ x,T x) = honzikFamilyEnergy s hs (fun i=>honzikSlideAvg (h i) v (L/(2:ℝ)^K)) :=
    honzikShiftedSum_energy s hs _ (fun i=>honzikSlideAvg_continuous (hh i) _ _) _ _
  have hBk (k : ℕ) : (∫⁻ x,B k x) =
      honzikFamilyEnergy s hs (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1))) :=
    honzikShiftedSum_energy s hs _ (fun i=>honzikSlideDiff_continuous (hh i) _ _) _ _
  rw [hT] at H
  simp_rw [hBk] at H
  exact H

/-- Normalize the averaging interval to [0,1], so the zero-scale limit is
ordinary continuity (not a Lebesgue differentiation assumption). -/
lemma honzikSlideAvg_normalized {n : ℕ} (h : DVec n→ℂ)
    (v : DVec n) (a : ℝ) (ha : 0 < a) (x : DVec n) :
    honzikSlideAvg h v a x = ∫ t in (0:ℝ)..1, h (x+(a*t)•v) := by
  have H := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun t=>h (x+t•v)) ha.ne'
  simp only [mul_zero,mul_one] at H
  rw [H,honzikSlideAvg,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

lemma honzikSlideAvg_tendsto {n : ℕ} {h : DVec n→ℂ} (hh : Continuous h)
    (v : DVec n) (L : ℝ) (hL : 0 < L) (x : DVec n) :
    Tendsto (fun K : ℕ=>honzikSlideAvg h v (L/(2:ℝ)^K) x) atTop (nhds (h x)) := by
  let F (a : ℝ) := ∫ t in (0:ℝ)..1, h (x+(a*t)•v)
  have hFc : Continuous (Function.uncurry (fun a t : ℝ=>h (x+(a*t)•v))) :=
    hh.comp (continuous_const.add ((continuous_fst.mul continuous_snd).smul continuous_const))
  have hF : Continuous F :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 1
  have h0 : F 0 = h x := by simp [F]
  have H := (hF.tendsto 0).comp
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)) :
        Tendsto (fun K : ℕ=>L/(2:ℝ)^K) atTop (nhds 0))
  rw [h0] at H
  convert H using 1
  funext K
  exact honzikSlideAvg_normalized h v _ (by positivity) x

/-- Finite family energy is lower semicontinuous under pointwise convergence,
via genuine Fatou and the continuous finite complex maximum. -/
lemma honzikFamilyEnergy_liminf {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (g : ℕ→I→DVec n→ℂ) (hg : ∀ k i,Continuous (g k i)) (h : I→DVec n→ℂ)
    (hlim : ∀ i x,Tendsto (fun k=>g k i x) atTop (nhds (h i x))) :
    honzikFamilyEnergy s hs h ≤ liminf (fun k=>honzikFamilyEnergy s hs (g k)) atTop := by
  let G (k : ℕ) (x : DVec n) := ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>g k i x))
  have hG (k : ℕ) : Measurable (G k) := honzikFamilyMax_measurable s hs _ (hg k)
  have H := lintegral_liminf_le (μ:=volume) hG
  have hPt (x : DVec n) : liminf (fun k=>G k x) atTop =
      ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>h i x)) := by
    let M (z : I→ℂ) := ENNReal.ofReal (honzikComplexMaxSq s hs z)
    have hM : Continuous M := ENNReal.continuous_ofReal.comp
      (Continuous.finset_sup'_apply hs (fun i hi=>(continuous_apply i).norm.pow 2))
    have hT : Tendsto (fun k=>fun i=>g k i x) atTop (nhds (fun i=>h i x)) :=
      tendsto_pi_nhds.2 (fun i=>hlim i x)
    exact ((hM.tendsto _).comp hT).liminf_eq
  simpa only [hPt,honzikFamilyEnergy,G] using H

/-- Countably many exact dyadic sliding differences bound the true physical
family for any root length L, with log of the finite family size. -/
theorem honzikSliding_logEnergy_all {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) (v : DVec n)
    (L : ℝ) (hL : 0 < L) :
    honzikFamilyEnergy s hs h ≤
      ENNReal.ofReal ((24/Real.log 2)*Real.log (2+(s.card:ℝ)))*
        (honzikFamilyEnergy s hs (fun i=>honzikSlideAvg (h i) v L)+
          ∑' k : ℕ,honzikFamilyEnergy s hs
            (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)))) := by
  let g (K : ℕ) (i : I) := honzikSlideAvg (h i) v (L/(2:ℝ)^K)
  have H := honzikFamilyEnergy_liminf s hs g (fun k i=>honzikSlideAvg_continuous (hh i) _ _) h
    (fun i x=>honzikSlideAvg_tendsto (hh i) v L hL x)
  apply H.trans
  apply liminf_le_of_frequently_le (hu:=isBoundedUnder_of ⟨0,fun _=>zero_le _⟩)
  apply Filter.Eventually.frequently
  filter_upwards with K
  apply (honzikSliding_logEnergy s hs h hh v L hL K).trans
  gcongr
  exact ENNReal.sum_le_tsum _

/-- The actual product Haar square-energy, including one coarse term in each
coordinate. Recursive order explicitly tracks every mixed average/difference. -/
def honzikProductEnergy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty) :
    List (DVec n × ℝ)→(I→DVec n→ℂ)→ℝ≥0∞
  | [],h=>honzikFamilyEnergy s hs h
  | (v,L)::ds,h=>
      honzikProductEnergy s hs ds (fun i=>honzikSlideAvg (h i) v L)+
      ∑' k : ℕ,honzikProductEnergy s hs ds (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)))

/-- Physical multiparameter log^dimension energy receiver. Each recursive
factor is a genuine one-direction average/difference, regardless of direction
geometry. This does not yet assert the Fourier-side uniform energy budget. -/
theorem honzikProduct_logEnergy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (ds : List (DVec n × ℝ)) (hds : ∀ d ∈ ds,0 < d.2)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) :
    honzikFamilyEnergy s hs h ≤
      (ENNReal.ofReal ((24/Real.log 2)*Real.log (2+(s.card:ℝ))))^ds.length*
        honzikProductEnergy s hs ds h := by
  let C := ENNReal.ofReal ((24/Real.log 2)*Real.log (2+(s.card:ℝ)))
  induction ds generalizing h with
  | nil => simp [honzikProductEnergy]
  | cons d ds IH =>
    obtain ⟨v,L⟩ := d
    have hL := hds (v,L) (by simp)
    have hd (d : DVec n × ℝ) (hd : d ∈ ds) : 0 < d.2 := hds _ (by simp [hd])
    have H := honzikSliding_logEnergy_all s hs h hh v L hL
    have hA := IH hd (fun i=>honzikSlideAvg (h i) v L)
      (fun i=>honzikSlideAvg_continuous (hh i) _ _)
    have hB (k : ℕ) := IH hd (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)))
      (fun i=>honzikSlideDiff_continuous (hh i) _ _)
    change _ ≤ C^(ds.length+1)*_
    rw [honzikProductEnergy,pow_succ, mul_comm (C^ds.length) C,
      mul_assoc, mul_add, ← ENNReal.tsum_mul_left]
    exact H.trans (mul_le_mul_left' (add_le_add hA (ENNReal.tsum_le_tsum hB)) C)

end
end R411
