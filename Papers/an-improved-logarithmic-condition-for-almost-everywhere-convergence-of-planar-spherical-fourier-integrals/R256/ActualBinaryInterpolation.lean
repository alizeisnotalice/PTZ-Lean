import R256.ActualBinaryHitting

/-! A continuous piecewise-linear interpolation of the ACTUAL finite
symmetric martingale path, parameterized by its predictable squared
increment clock. Zero-energy steps are constant; no division-by-zero
or inserted auxiliary stochastic process. -/
namespace R256.Actual
noncomputable section
set_option maxHeartbeats 1500000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def binaryClockClip (c t:ℝ) : ℝ := min 1 (max 0 (t/c))

def binaryInterp (v:List Bool→H) (w:List Bool) : List Bool→ℝ→H
  | [] => fun _=>0
  | b::p => fun t=>binaryClockClip (‖v w‖^2) t • binaryStep (v w) b+
      binaryInterp v (w++[b]) p (t-‖v w‖^2)

theorem binaryStep_norm (x:H) (b:Bool) : ‖binaryStep x b‖=‖x‖ := by cases b <;> simp [binaryStep]

theorem binaryWalk_translate (v:List Bool→H) (w p:List Bool) (x:H) :
    binaryWalk v w x p=x+binaryWalk v w 0 p := by
  induction p generalizing w x with
  |nil => simp [binaryWalk]
  |cons b p ih =>
    simp only [binaryWalk]
    rw [ih _ (x+binaryStep (v w) b),zero_add,ih _ (binaryStep (v w) b)]
    abel

theorem binaryClockClip_nonpos {c t:ℝ} (hc:0≤c) (ht:t≤0) :
    binaryClockClip c t=0 := by
  unfold binaryClockClip
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg ht hc)]
  norm_num

theorem binaryClockClip_before {c t:ℝ} (hc:0≤c) (ht:0≤t) (htc:t≤c) :
    binaryClockClip c t=t/c := by
  unfold binaryClockClip
  rw [max_eq_right (div_nonneg ht hc)]
  by_cases hz:c=0
  · simp [hz]
  · rw [min_eq_right ((div_le_iff₀ (lt_of_le_of_ne hc (Ne.symm hz))).mpr (by simpa using htc))]

theorem binaryClockClip_after {c t:ℝ} (hc:0<c) (ht:c≤t) :
    binaryClockClip c t=1 := by
  unfold binaryClockClip
  have H : 1≤t/c := (le_div_iff₀ hc).mpr (by simpa using ht)
  exact min_eq_left (H.trans (le_max_right _ _))

theorem binaryInterp_continuous (v:List Bool→H) (w p:List Bool) :
    Continuous (binaryInterp v w p) := by
  induction p generalizing w with
  |nil => exact continuous_const
  |cons b p ih =>
    simp only [binaryInterp,binaryClockClip]
    exact ((continuous_const.min (continuous_const.max (continuous_id.div_const _))).smul continuous_const).add
      ((ih _).comp (continuous_id.sub continuous_const))

theorem binaryInterp_nonpos (v:List Bool→H) (w p:List Bool) {t:ℝ} (ht:t≤0) :
    binaryInterp v w p t=0 := by
  induction p generalizing w t with
  |nil => rfl
  |cons b p ih =>
    simp only [binaryInterp,binaryClockClip_nonpos (sq_nonneg _) ht,zero_smul,zero_add]
    exact ih _ (by linarith [sq_nonneg ‖v w‖])

theorem binaryInterp_before (v:List Bool→H) (w p:List Bool) (b:Bool)
    {t:ℝ} (ht:0≤t) (hc:t≤‖v w‖^2) :
    binaryInterp v w (b::p) t=(t/‖v w‖^2)•binaryStep (v w) b := by
  simp only [binaryInterp,binaryClockClip_before (sq_nonneg _) ht hc,
    binaryInterp_nonpos v (w++[b]) p (sub_nonpos.mpr hc),add_zero]

theorem binaryInterp_after (v:List Bool→H) (w p:List Bool) (b:Bool)
    {t:ℝ} (hc:‖v w‖^2≤t) :
    binaryInterp v w (b::p) t=binaryStep (v w) b+binaryInterp v (w++[b]) p (t-‖v w‖^2) := by
  by_cases h:v w=0
  · simp [binaryInterp,binaryStep,h]
  · simp only [binaryInterp,binaryClockClip_after (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) hc,one_smul]

theorem binaryInterp_endpoint (v:List Bool→H) (w a b:List Bool) :
    binaryInterp v w (a++b) (binaryEnergy v w a)=binaryWalk v w 0 a := by
  induction a generalizing w with
  |nil => simp only [List.nil_append,binaryEnergy,binaryWalk]; exact binaryInterp_nonpos _ _ _ le_rfl
  |cons c a ih =>
    simp only [List.cons_append,binaryEnergy]
    rw [binaryInterp_after _ _ _ _ (by linarith [binaryEnergy_nonneg v (w++[c]) a]),
      show ‖v w‖^2+binaryEnergy v (w++[c]) a-‖v w‖^2=binaryEnergy v (w++[c]) a by ring,
      ih]
    simp only [binaryWalk,zero_add]
    exact (binaryWalk_translate v (w++[c]) a (binaryStep (v w) c)).symm

theorem binaryInterp_short_first_dist (v:List Bool→H) (w p:List Bool) (b:Bool)
    {s t:ℝ} (hs:0≤s) (hst:s≤t) (ht:t≤‖v w‖^2) :
    ‖binaryInterp v w (b::p) t-binaryInterp v w (b::p) s‖≤Real.sqrt (t-s) := by
  rw [binaryInterp_before _ _ _ _ (hs.trans hst) ht,binaryInterp_before _ _ _ _ hs (hst.trans ht),
    ←sub_smul,norm_smul,Real.norm_eq_abs,binaryStep_norm]
  by_cases h:v w=0
  · simp [h]
  have hv : 0<‖v w‖ := norm_pos_iff.mpr h
  have hv2 : 0<‖v w‖^2 := sq_pos_of_ne_zero hv.ne'
  rw [←sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) hv2.le)]
  have hd : 0≤t-s := sub_nonneg.mpr hst
  have hh : Real.sqrt (t-s)≤‖v w‖ := by
    rw [←Real.sqrt_sq hv.le]
    exact Real.sqrt_le_sqrt (by linarith)
  calc
    _=(t-s)/‖v w‖ := by field_simp [hv.ne'] <;> ring
    _=(Real.sqrt (t-s))^2/‖v w‖ := by rw [Real.sq_sqrt hd]
    _≤(Real.sqrt (t-s)*‖v w‖)/‖v w‖ :=
      div_le_div_of_nonneg_right (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (t-s))) hv.le
    _=_ := by field_simp [hv.ne']

/-- At any nonnegative physical clock time, choose the genuine prefix
whose left endpoint is reached. Its actual endpoint value differs by
at most √time from the interpolated value. -/
theorem binaryInterp_prefix_approx (v:List Bool→H) (w p:List Bool) {t:ℝ} (ht:0≤t) :
    ∃ a b : List Bool,p=a++b ∧ binaryEnergy v w a≤t ∧
      ‖binaryInterp v w p t-binaryWalk v w 0 a‖≤Real.sqrt t := by
  induction p generalizing w t with
  |nil => exact ⟨[],[],rfl,ht,by simp [binaryInterp,binaryWalk,Real.sqrt_nonneg]⟩
  |cons c p ih =>
    by_cases h:t≤‖v w‖^2
    · refine ⟨[],c::p,rfl,ht,?_⟩
      have H := binaryInterp_short_first_dist v w p c (s:=0) (t:=t) le_rfl ht h
      simpa [binaryWalk,binaryInterp_nonpos v w (c::p) (t:=0) le_rfl] using H
    · have hc : ‖v w‖^2≤t := le_of_not_ge h
      obtain ⟨a,b,hab,hen,hdist⟩ := ih (w++[c]) (sub_nonneg.mpr hc)
      refine ⟨c::a,b,by simp [hab], by simp only [binaryEnergy]; linarith,?_⟩
      rw [binaryInterp_after _ _ _ _ hc]
      simp only [binaryWalk,zero_add]
      rw [binaryWalk_translate]
      have he : binaryStep (v w) c+binaryInterp v (w++[c]) p (t-‖v w‖^2)-
        (binaryStep (v w) c+binaryWalk v (w++[c]) 0 a)=
        binaryInterp v (w++[c]) p (t-‖v w‖^2)-binaryWalk v (w++[c]) 0 a := by abel
      rw [he]
      exact hdist.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v w‖]))

end
end R256.Actual
