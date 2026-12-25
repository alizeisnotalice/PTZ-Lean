import R407.ActualSpectralSupport
import R407.ActualProjectionContract
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000

/-- The continuous high-pass cutoff and its lower-threshold positive
support carrier. The latter is exactly one wherever the former is nonzero. -/
def traceHighPass (n:ℕ)(t:ℝ):ℝ:=min 1 (max 0 (((n:ℝ)+1)*t-1))
def traceHighCarrier (n:ℕ)(t:ℝ):ℝ:=min 1 (max 0 (2*((n:ℝ)+1)*t-1))
lemma traceHighPass_cont (n:ℕ):Continuous (traceHighPass n):=by unfold traceHighPass;fun_prop
lemma traceHighCarrier_cont (n:ℕ):Continuous (traceHighCarrier n):=by unfold traceHighCarrier;fun_prop
lemma traceHighPass_nonneg (n:ℕ)(t:ℝ):0≤traceHighPass n t:=le_min (by norm_num) (le_max_left _ _)
lemma traceHighPass_le_one (n:ℕ)(t:ℝ):traceHighPass n t≤1:=min_le_left _ _
lemma traceHighCarrier_nonneg (n:ℕ)(t:ℝ):0≤traceHighCarrier n t:=le_min (by norm_num) (le_max_left _ _)
lemma traceHighCarrier_le_one (n:ℕ)(t:ℝ):traceHighCarrier n t≤1:=min_le_left _ _
lemma traceHighPass_zero (n:ℕ):traceHighPass n 0=0:=by simp [traceHighPass]
lemma traceHighCarrier_zero (n:ℕ):traceHighCarrier n 0=0:=by simp [traceHighCarrier]
lemma traceHighPass_mono (t:ℝ)(ht:0≤t):Monotone (fun n=>traceHighPass n t) := by
  intro i j hij
  unfold traceHighPass
  apply min_le_min_left
  apply max_le_max_left
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_right _ ht
  exact add_le_add_right (Nat.cast_le.mpr hij) _

lemma traceHighPass_eventually_one {t:ℝ}(ht:0<t):∀ᶠ n:ℕ in atTop,traceHighPass n t=1 := by
  filter_upwards [eventually_ge_atTop ⌈(2/t:ℝ)⌉₊] with n hn
  have hn':2/t≤(n:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hmul:= (div_le_iff₀ ht).mp hn'
  unfold traceHighPass
  exact min_eq_left ((by linarith [mul_nonneg ht.le (show 0≤(1:ℝ) by norm_num)]:1≤((n:ℝ)+1)*t-1).trans (le_max_right _ _))

lemma traceHighCarrier_mul_pass (n:ℕ)(t:ℝ):
    traceHighCarrier n t*traceHighPass n t=traceHighPass n t := by
  by_cases h:((n:ℝ)+1)*t≤1
  · have he:traceHighPass n t=0:=by unfold traceHighPass;rw [max_eq_left (by linarith)];norm_num
    rw [he,mul_zero]
  · have he:traceHighCarrier n t=1:=by
      unfold traceHighCarrier
      exact min_eq_left ((by nlinarith:1≤2*((n:ℝ)+1)*t-1).trans (le_max_right _ _))
    rw [he,one_mul]

lemma traceHighCarrier_bound {r:ℝ}(hr:0<r)(n:ℕ){t:ℝ}(ht:0≤t):
    traceHighCarrier n t≤(2*((n:ℝ)+1))^r*t^r := by
  let L:ℝ:=2*((n:ℝ)+1)
  have hL:0<L:=by unfold L;positivity
  by_cases h:L*t≤1
  · have he:traceHighCarrier n t=0:=by change min 1 (max 0 (L*t-1))=0;rw [max_eq_left (by linarith)];norm_num
    rw [he]
    exact mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg ht _)
  · apply (traceHighCarrier_le_one n t).trans
    change 1≤L^r*t^r
    rw [←Real.mul_rpow hL.le ht]
    exact (Real.one_rpow r).symm.le.trans (Real.rpow_le_rpow zero_le_one (le_of_lt (lt_of_not_ge h)) hr.le)

section Operators
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- Exact spectral formula for composition of a true operator with
a continuous function of its actual T*T. Handles all real p>0. -/
theorem traceMoment_mul_right_cfc (T:OrbitOp (Γ:=Γ) D)(g:ℝ→ℝ)(hg:Continuous g){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (T*cfc g (star T*T))=
      localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)*|g t|^p) (star T*T)) := by
  let B:=star T*T
  let Q:=cfc g B
  have hB:0≤B:=star_mul_self_nonneg T
  have hQs:IsSelfAdjoint Q:=cfc_predicate _ _
  have hComm:Commute Q B:=(commute_real_cfc B B (IsSelfAdjoint.of_nonneg hB) (Commute.refl B) g hg).symm
  have hprod:star (T*Q)*(T*Q)=cfc (fun t:ℝ=>t*g t*g t) B:=by
    rw [StarMul.star_mul,hQs.star_eq,←mul_assoc (Q*star T),mul_assoc Q (star T) T]
    change (Q*B)*Q=_
    rw [hComm.eq]
    unfold Q
    calc
      B*cfc g B*cfc g B=cfc (fun t:ℝ=>t) B*cfc g B*cfc g B:=by rw [cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB)]
      _=cfc (fun t:ℝ=>t*g t) B*cfc g B:=by rw [cfc_mul (fun t:ℝ=>t) g B continuous_id.continuousOn hg.continuousOn]
      _=_:= (cfc_mul (fun t:ℝ=>t*g t) g B (continuous_id.mul hg).continuousOn hg.continuousOn).symm
  unfold actualTraceMoment
  change localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star (T*Q)*(T*Q)))=_
  rw [hprod,←cfc_comp' (fun t:ℝ=>t^(p/2)) (fun t:ℝ=>t*g t*g t) B
    (Real.continuous_rpow_const (by positivity)).continuousOn ((continuous_id.mul hg).mul hg).continuousOn
    (IsSelfAdjoint.of_nonneg hB)]
  congr 1
  apply cfc_congr
  intro t ht
  have ht0:=spectrum_nonneg_of_nonneg hB ht
  change (t*g t*g t)^(p/2)=t^(p/2)*|g t|^p
  rw [show t*g t*g t=t*(g t)^2 by ring,←sq_abs,Real.mul_rpow ht0 (sq_nonneg _),
    ←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
  congr 1
  norm_num <;> ring

lemma cutoffTraceMoment_finite (T:OrbitOp (Γ:=Γ) D)
    {p:ℝ}(hp:0<p)(ht:actualTraceMoment D hD p T≠∞)(n:ℕ):
    actualTraceMoment D hD p (T*cfc (traceHighPass n) (star T*T))≠∞ := by
  rw [traceMoment_mul_right_cfc D hD T _ (traceHighPass_cont n) hp]
  apply ne_of_lt
  apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr ht)
  apply actual_trace_mono_order D hD
  have hf:Continuous (fun t:ℝ=>t^(p/2)*|traceHighPass n t|^p):=
    (Real.continuous_rpow_const (by positivity)).mul ((Real.continuous_rpow_const hp.le).comp
      (continuous_abs.comp (traceHighPass_cont n)))
  apply (cfc_le_iff _ _ _ hf.continuousOn (Real.continuous_rpow_const (by positivity)).continuousOn
    (IsSelfAdjoint.star_mul_self T)).mpr
  intro t ht'
  have ht0:=spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) ht'
  have hg:|traceHighPass n t|^p≤1:=by
    rw [←Real.one_rpow p,abs_of_nonneg (traceHighPass_nonneg n t)]
    exact Real.rpow_le_rpow (traceHighPass_nonneg n t) (traceHighPass_le_one n t) hp.le
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 _) hg

/-- A sequence of genuine continuous high-pass cutoffs tends to the
original T in actual trace-p norm, all p>0 whenever the original trace
moment is finite. This does not assume a Borel projection calculus. -/
theorem cutoffTraceMoment_error_tendsto (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:0<p)(ht:actualTraceMoment D hD p T≠∞):
    Tendsto (fun n:ℕ=>actualTraceMoment D hD p (T-T*cfc (traceHighPass n) (star T*T))) atTop (𝓝 0) := by
  let B:=star T*T
  have hB:0≤B:=star_mul_self_nonneg T
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  let g(n:ℕ)(t:ℝ):ℝ:=1-traceHighPass n t
  let k(n:ℕ)(t:ℝ):ℝ:=f t*|g n t|^p
  let h(n:ℕ)(t:ℝ):ℝ:=f t-k n t
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hg(n:ℕ):Continuous (g n):=continuous_const.sub (traceHighPass_cont n)
  have hk(n:ℕ):Continuous (k n):=hf.mul ((Real.continuous_rpow_const hp.le).comp (continuous_abs.comp (hg n)))
  have hh(n:ℕ):Continuous (h n):=hf.sub (hk n)
  have hg0(n:ℕ)(t:ℝ):0≤g n t:=sub_nonneg.mpr (traceHighPass_le_one n t)
  have hg1(n:ℕ)(t:ℝ):g n t≤1:=sub_le_self _ (traceHighPass_nonneg n t)
  have hm(i j:ℕ)(hij:i≤j)(t:ℝ)(ht':t∈spectrum ℝ B):h i t≤h j t:=by
    unfold h k
    have ht0:=spectrum_nonneg_of_nonneg hB ht'
    have hsub:g j t≤g i t:=sub_le_sub_left (traceHighPass_mono t ht0 hij) _
    rw [abs_of_nonneg (hg0 j t),abs_of_nonneg (hg0 i t)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hg0 j t) hsub hp.le) (Real.rpow_nonneg ht0 _)) _
  have hpoint(t:ℝ)(ht':t∈spectrum ℝ B):Tendsto (fun n=>h n t) atTop (𝓝 (f t)) := by
    have ht0:=spectrum_nonneg_of_nonneg hB ht'
    by_cases hz:t=0
    · subst t
      simp [h,k,f,Real.zero_rpow (show p/2≠0 by positivity),tendsto_const_nhds]
    · apply tendsto_const_nhds.congr'
      filter_upwards [traceHighPass_eventually_one (lt_of_le_of_ne ht0 (Ne.symm hz))] with n hn
      simp [h,k,g,hn,Real.zero_rpow hp.ne']
  have hlim:=actual_trace_cfc_monotone_limit D hD B (IsSelfAdjoint.of_nonneg hB) h f hh hf hm hpoint
  have hBm:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT
  have heq(n:ℕ):actualTraceMoment D hD p (T-T*cfc (traceHighPass n) B)=localizedTraceWeight D hD (cfc (k n) B) := by
    have he:T-T*cfc (traceHighPass n) B=T*cfc (g n) B:=by
      unfold g
      rw [cfc_sub (fun _:ℝ=>1) (traceHighPass n) B continuous_const.continuousOn (traceHighPass_cont n).continuousOn,
        cfc_const 1 B (IsSelfAdjoint.of_nonneg hB),map_one,mul_sub,mul_one]
    rw [he]
    exact traceMoment_mul_right_cfc D hD T (g n) (hg n) hp
  have hposK(n:ℕ):0≤cfc (k n) B:=cfc_nonneg (fun t ht'=>mul_nonneg
    (Real.rpow_nonneg (spectrum_nonneg_of_nonneg hB ht') _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hposH(n:ℕ):0≤cfc (h n) B:=by
    apply cfc_nonneg
    intro t ht'
    unfold h k f
    rw [abs_of_nonneg (hg0 n t)]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (Real.rpow_nonneg (spectrum_nonneg_of_nonneg hB ht') _)
      (by rw [←Real.one_rpow p];exact Real.rpow_le_rpow (hg0 n t) (hg1 n t) hp.le))
  have hEq(n:ℕ):localizedTraceWeight D hD (cfc f B)=
      localizedTraceWeight D hD (cfc (h n) B)+localizedTraceWeight D hD (cfc (k n) B) := by
    have he:cfc (h n) B+cfc (k n) B=cfc f B:=by
      rw [←cfc_add B (h n) (k n) (hh n).continuousOn (hk n).continuousOn]
      apply cfc_congr
      intro t ht'
      change (f t-k n t)+k n t=f t
      ring
    rw [←he]
    exact localizedTraceWeight_add D hD _ _
      (tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) _ (hh n))
      (tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) _ (hk n))
      (fun v=>actual_positive_quad _ (hposH n) v) (fun v=>actual_positive_quad _ (hposK n) v)
  have he(n:ℕ):localizedTraceWeight D hD (cfc (k n) B)=localizedTraceWeight D hD (cfc f B)-localizedTraceWeight D hD (cfc (h n) B) := by
    rw [hEq n]
    have hfin:localizedTraceWeight D hD (cfc (h n) B)≠∞:=by
      intro htop
      have ht':localizedTraceWeight D hD (cfc f B)≠∞:=ht
      rw [hEq n,htop,top_add] at ht'
      exact ht' rfl
    exact (ENNReal.add_sub_cancel_left hfin).symm
  change Tendsto (fun n:ℕ=>actualTraceMoment D hD p (T-T*cfc (traceHighPass n) B)) atTop (𝓝 0)
  simp_rw [heq,he]
  have ht':localizedTraceWeight D hD (cfc f B)≠∞:=ht
  have hfinal:=ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl ht')
  simpa only [tsub_self] using hfinal

end Operators
end
end R407
