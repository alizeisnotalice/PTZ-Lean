import R256.ActualBinaryInterpolation

/-! The actual arbitrary deterministic window tail for the linearly
interpolated predictable-energy clock. A window need not begin/end at
an actual martingale jump. The first and last fractional jumps cost at
most square-root window length; the central actual binary subtree has
the exact preceding cosh hitting estimate. -/
namespace R256.Actual
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem binaryProbability_mono (n:ℕ) (E F : List Bool→Prop)
    (h:∀ p,p.length=n→E p→F p) : binaryProbability n E≤binaryProbability n F := by
  apply binaryAverage_mono
  intro p hp
  by_cases hE:E p
  · simp [hE,h p hp hE]
  · simp [hE]
    split <;> norm_num

def binaryWindowEvent (v:List Bool→H) (w:List Bool) (a B R:ℝ)
    (p:List Bool) : Prop :=
  ∃ s t:ℝ, a≤s ∧ s≤t ∧ t≤a+B ∧
    R<‖binaryInterp v w p t-binaryInterp v w p s‖

theorem binaryWindowEvent_shift (v:List Bool→H) (w p:List Bool) (b:Bool)
    {a B R:ℝ} (ha:‖v w‖^2≤a) :
    binaryWindowEvent v w a B R (b::p) →
      binaryWindowEvent v (w++[b]) (a-‖v w‖^2) B R p := by
  rintro ⟨s,t,hs,hst,ht,hR⟩
  refine ⟨s-‖v w‖^2,t-‖v w‖^2,by linarith,by linarith,by linarith,?_⟩
  rw [binaryInterp_after _ _ _ _ (ha.trans (hs.trans hst)),
    binaryInterp_after _ _ _ _ (ha.trans hs)] at hR
  simpa only [add_sub_add_left_eq_sub] using hR

theorem binaryWindowEvent_boundary_to_hit (v:List Bool→H) (w p:List Bool) (b:Bool)
    {a B R:ℝ} (ha:0≤a) (hB:0<B) (hR:4*Real.sqrt B≤R) (hc:a<‖v w‖^2) :
    binaryWindowEvent v w a B R (b::p) →
      ∃ d e:List Bool,p=d++e ∧ binaryEnergy v (w++[b]) d≤B ∧
        R/4≤‖binaryWalk v (w++[b]) 0 d‖ := by
  rintro ⟨s,t,hs,hst,ht,hr⟩
  let x:=binaryStep (v w) b
  have Hdist : ‖binaryInterp v w (b::p) t-binaryInterp v w (b::p) s‖≤
      ‖binaryInterp v w (b::p) t-x‖+‖binaryInterp v w (b::p) s-x‖ := by
    calc
      _=‖(binaryInterp v w (b::p) t-x)-(binaryInterp v w (b::p) s-x)‖ := by congr 1; abel
      _≤_ := norm_sub_le _ _
  have hchoice : ∃ q:ℝ,a≤q ∧ q≤a+B ∧ R/2<‖binaryInterp v w (b::p) q-x‖ := by
    by_cases H:R/2<‖binaryInterp v w (b::p) t-x‖
    · exact ⟨t,hs.trans hst,ht,H⟩
    · exact ⟨s,hs,hst.trans ht,by linarith⟩
  obtain ⟨q,hq,hqB,hqx⟩ := hchoice
  have hqc : ‖v w‖^2≤q := by
    by_contra! h
    by_cases hcB : ‖v w‖^2≤a+B
    · have hstep : binaryInterp v w (b::p) (‖v w‖^2)=x := by
        rw [binaryInterp_after _ _ _ _ le_rfl,sub_self,binaryInterp_nonpos _ _ _ le_rfl,add_zero]
      have H := binaryInterp_short_first_dist v w p b (s:=q) (t:=‖v w‖^2)
        (ha.trans hq) h.le le_rfl
      rw [hstep,norm_sub_rev] at H
      have H' := H.trans (Real.sqrt_le_sqrt (show ‖v w‖^2-q≤B by linarith))
      linarith [Real.sqrt_nonneg B]
    · -- If the first jump extends past the window, use its own slope
      -- from s to t rather than comparing to the distant endpoint.
      have H := binaryInterp_short_first_dist v w p b (s:=s) (t:=t)
        (ha.trans hs) hst (by linarith)
      have H' := H.trans (Real.sqrt_le_sqrt (show t-s≤B by linarith))
      linarith [Real.sqrt_nonneg B]
  have hqd : 0≤q-‖v w‖^2 := sub_nonneg.mpr hqc
  have hqD : q-‖v w‖^2≤B := by linarith
  rw [binaryInterp_after _ _ _ _ hqc] at hqx
  have hex : binaryStep (v w) b+binaryInterp v (w++[b]) p (q-‖v w‖^2)-x=
      binaryInterp v (w++[b]) p (q-‖v w‖^2) := by dsimp [x]; abel
  rw [hex] at hqx
  obtain ⟨d,e,hde,hen,hdist⟩ := binaryInterp_prefix_approx v (w++[b]) p hqd
  refine ⟨d,e,hde,hen.trans hqD,?_⟩
  have hnorm : ‖binaryInterp v (w++[b]) p (q-‖v w‖^2)‖≤
      ‖binaryInterp v (w++[b]) p (q-‖v w‖^2)-binaryWalk v (w++[b]) 0 d‖+
       ‖binaryWalk v (w++[b]) 0 d‖ := by
    convert norm_add_le (binaryInterp v (w++[b]) p (q-‖v w‖^2)-binaryWalk v (w++[b]) 0 d)
      (binaryWalk v (w++[b]) 0 d) using 2 <;> abel
  have hh := hdist.trans (Real.sqrt_le_sqrt hqD)
  linarith

theorem actual_binary_window_tail_large (n:ℕ) (v:List Bool→H) (w:List Bool)
    {a B R:ℝ} (ha:0≤a) (hB:0<B) (hR:4*Real.sqrt B≤R) :
    binaryProbability n (binaryWindowEvent v w a B R)≤2*Real.exp (-R^2/(32*B)) := by
  have hR0 : 0≤R := by linarith [Real.sqrt_nonneg B]
  induction n generalizing w a with
  |zero =>
    have h : ¬binaryWindowEvent v w a B R [] := by
      rintro ⟨s,t,hs,hst,ht,H⟩
      simp [binaryInterp] at H
      linarith
    simp [binaryProbability,binaryAverage,h]
    positivity
  |succ n ih =>
    rw [binaryProbability_succ]
    by_cases hc:‖v w‖^2≤a
    · have h (b:Bool) : binaryProbability n (fun p=>binaryWindowEvent v w a B R (b::p))≤
          2*Real.exp (-R^2/(32*B)) :=
        (binaryProbability_mono n _ _ (fun p hp=>binaryWindowEvent_shift v w p b hc)).trans
          (ih (w++[b]) (sub_nonneg.mpr hc))
      linarith [h false,h true]
    · have h (b:Bool) : binaryProbability n (fun p=>binaryWindowEvent v w a B R (b::p))≤
          2*Real.exp (-R^2/(32*B)) := by
        apply (binaryProbability_mono n _ _ (fun p hp=>
          binaryWindowEvent_boundary_to_hit v w p b ha hB hR (lt_of_not_ge hc))).trans
        have H:=actual_binary_clock_tail n v (w++[b]) (r:=R/4) (B:=B) (by positivity) hB
        convert H using 3 <;> ring
      linarith [h false,h true]

theorem actual_binary_window_tail (n:ℕ) (v:List Bool→H) (w:List Bool)
    {a B R:ℝ} (ha:0≤a) (hB:0<B) (hR:0≤R) :
    binaryProbability n (binaryWindowEvent v w a B R)≤
      (2*Real.exp 1)*Real.exp (-R^2/(32*B)) := by
  by_cases h:4*Real.sqrt B≤R
  · refine (actual_binary_window_tail_large n v w ha hB h).trans ?_
    have hh : 1≤Real.exp 1 := by norm_num
    nlinarith [Real.exp_pos (-R^2/(32*B))]
  · apply (binaryProbability_le_one n _).trans
    have hr : R^2≤16*B := by
      have H := mul_self_le_mul_self hR (le_of_not_ge h)
      have H' : (4*Real.sqrt B)^2=16*B := by rw [mul_pow,Real.sq_sqrt hB.le]; ring
      simpa only [←pow_two,H'] using H
    have H : 0≤1-R^2/(32*B) := by
      have hh : R^2/(32*B)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have H' : 1≤Real.exp (1-R^2/(32*B)) := by simpa using Real.exp_le_exp.mpr H
    rw [sub_eq_add_neg,Real.exp_add] at H'
    rw [show -(R^2/(32*B))=-R^2/(32*B) by ring] at H'
    nlinarith [Real.exp_pos 1,Real.exp_pos (-R^2/(32*B))]

end
end R256.Actual
