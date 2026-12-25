import R411.ChanDeterministicReweight
import Mathlib.Analysis.SumIntegralComparisons
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

lemma chanGrowth_log {b k : ℕ} (hb : 0<b) (hit : Bool) (ell : ℕ) :
    Real.log (chanGrowth b k hit ell)=
      ((ell:ℝ)-(if hit then (k:ℝ) else 0))*Real.log (1+(b:ℝ)⁻¹) := by
  have H : 0<1+(b:ℝ)⁻¹ := by positivity
  unfold chanGrowth
  cases hit
  · simp [Real.log_pow]
  · simp only [if_true]
    rw [Real.log_mul (pow_ne_zero _ H.ne') (inv_ne_zero (pow_ne_zero _ H.ne')),Real.log_inv,
      Real.log_pow,Real.log_pow]
    ring

lemma chanLog_lower {b : ℕ} (hb : 0<b) :
    (2*(b:ℝ))⁻¹≤Real.log (1+(b:ℝ)⁻¹) := by
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hb1 : 1≤(b:ℝ) := by exact_mod_cast hb
  have H := Real.le_log_one_add_of_nonneg (inv_nonneg.mpr hb'.le)
  refine le_trans ?_ H
  have hx0 : 0≤(b:ℝ)⁻¹ := inv_nonneg.mpr hb'.le
  have hx1 : (b:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hb1
  rw [show (2*(b:ℝ))⁻¹=(b:ℝ)⁻¹/2 by field_simp; ring,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx0 (show 0≤2-(b:ℝ)⁻¹ by linarith)]

/-- True finite deterministic crossing-count estimate from the local
cutting receiver. The penalty count and log factor are kept exactly. -/
theorem chanDeterministicCrossings {H I : Type} [Fintype H] [Nonempty H] {b k d : ℕ} {A : ℝ}
    (cross : I→H→Bool) (R : ChanLocalWeightedReceiver H I b k cross d A)
    (hb : 0<b) (hd : 0<d) (hA : 0≤A) (s : Finset I) :
    ∃ t : ∀ i : s,R.Result i.val,
      (∀ (i : s) h,cross i.val h=false→R.crossings i.val (t i) h=0) ∧
      ∀ h : H, (∑ i : s,(R.crossings i.val (t i) h:ℝ))≤
        (∑ i : s,if cross i.val h then (k:ℝ) else 0)+
        2*(b:ℝ)*(Real.log (Fintype.card H:ℝ)+
          ∑ j∈Finset.range s.card,A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)) := by
  obtain ⟨t,h0,hW⟩:=chanDeterministicWeightedRefinement cross R hb hd hA s (fun _=>1) (fun _=>by norm_num)
  refine ⟨t,h0,?_⟩
  intro h
  let p (h : H) := ∏ i : s,chanGrowth b k (cross i.val h) (R.crossings i.val (t i) h)
  have hp (h : H) : 0<p h :=
    Finset.prod_pos (fun i _=>chanGrowth_pos b k hb _ _)
  let f (j : ℕ) := 1+A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)
  have hf (j : ℕ) : 0<f j := by unfold f; positivity
  have hF := (Finset.single_le_sum (f:=p) (fun a _=>(hp a).le) (Finset.mem_univ h))
  have hM : p h≤(Fintype.card H:ℝ)*∏ j∈Finset.range s.card,f j := by
    refine hF.trans ?_
    simpa [p,f] using hW
  have hlog := Real.log_le_log (hp h) hM
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun j _=>(hf j).ne'))] at hlog
  unfold p at hlog
  rw [Real.log_prod _ _ (fun i _=>(chanGrowth_pos b k hb _ _).ne')] at hlog
  simp_rw [chanGrowth_log hb] at hlog
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Real.log_prod _ _ (fun j _=>(hf j).ne')] at hlog
  have hLF : (∑ j∈Finset.range s.card,Real.log (f j))≤
      ∑ j∈Finset.range s.card,A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹) := by
    apply Finset.sum_le_sum
    intro j hj
    have H := Real.log_le_sub_one_of_pos (hf j)
    unfold f at H
    linarith
  let B := Real.log (Fintype.card H:ℝ)+∑ j∈Finset.range s.card,A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)
  have hB : 0≤B := add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg (fun j _=>by positivity))
  have hlog' : ((∑ i : s,(R.crossings i.val (t i) h:ℝ))-(∑ i : s,if cross i.val h then (k:ℝ) else 0))*
      Real.log (1+(b:ℝ)⁻¹)≤B := hlog.trans (add_le_add_left hLF _)
  have hlower := chanLog_lower hb
  have hL0 : 0<Real.log (1+(b:ℝ)⁻¹) := (by positivity : 0<(2*(b:ℝ))⁻¹).trans_le hlower
  have hD := (le_div_iff₀ hL0).2 hlog'
  have hB' : B/Real.log (1+(b:ℝ)⁻¹)≤2*(b:ℝ)*B := by
    rw [div_eq_mul_inv,mul_comm (2*(b:ℝ))]
    apply mul_le_mul_of_nonneg_left _ hB
    have H := inv_le_inv₀ hL0 (by positivity : 0<(2*(b:ℝ))⁻¹)
    rw [inv_inv] at H
    exact H.mpr hlower
  have H := hD.trans hB'
  linarith

/-- Elementary exact integral comparison for the deterministic
vertex-count cost. In the application d≥2 the denominator is at least
one half, yielding the desired t^(1−1/d). -/
lemma chanReciprocalPower_sum (d n : ℕ) (hd : 2≤d) :
    (∑ j∈Finset.range n,((j+1:ℕ):ℝ)^(-(d:ℝ)⁻¹))≤
      2*(n:ℝ)^(1-(d:ℝ)⁻¹) := by
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  let s := (d:ℝ)⁻¹
  have hs0 : 0≤s := by unfold s; positivity
  have hs1 : s≤1/2 := by
    unfold s
    have hh : 0<(d:ℝ) := by linarith
    simpa using (inv_le_inv₀ hh (by norm_num : 0<(2:ℝ))).2 hd'
  have hs : 0<1-s := by linarith
  rcases n with _|n
  · simp
    positivity
  · rw [Finset.sum_range_succ']
    simp only [zero_add,Nat.cast_one,Real.one_rpow]
    have hAnti : AntitoneOn (fun x : ℝ=>x^(-s)) (Icc 1 (1+(n:ℝ))) := by
      intro a ha b hb hab
      exact Real.rpow_le_rpow_of_exponent_nonpos (by linarith [ha.1]) hab (by linarith)
    have H := hAnti.sum_le_integral (a:=n)
    have HI : (∑ j∈Finset.range n,((j+1+1:ℕ):ℝ)^(-s))≤∫ x in (1:ℝ)..1+n,x^(-s) := by
      convert H using 2 <;> push_cast <;> ring_nf
    rw [integral_rpow (Or.inl (by linarith : -1 < -s))] at HI
    rw [Real.one_rpow,show -s+1=1-s by ring] at HI
    have hP : 0≤(1+(n:ℝ))^(1-s) := Real.rpow_nonneg (by positivity) _
    have HS : 1+(∑ j∈Finset.range n,((j+1+1:ℕ):ℝ)^(-s))≤2*(1+(n:ℝ))^(1-s) := by
      have H0 := (le_div_iff₀ hs).mp HI
      nlinarith [mul_nonneg (show 0≤1-2*s by linarith) hP]
    convert HS using 1 <;> dsimp [s] <;> push_cast <;> ring_nf

end
end R411
