import R407.ActualSupportedMoments
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
local instance : Encodable Γ := Encodable.ofCountable Γ

lemma orbitExhaustionLabels_mono (n m : ℕ) (h : n ≤ m) :
    orbitExhaustionLabels (Γ:=Γ) n⊆orbitExhaustionLabels (Γ:=Γ) m := by
  intro t ht
  obtain ⟨k,hk,he⟩:=(Finset.mem_filterMap (Encodable.decode₂ Γ)).mp ht
  exact (Finset.mem_filterMap (Encodable.decode₂ Γ)).mpr ⟨k,
    Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le h),he⟩

lemma orbitFiniteP_mul_of_le (n m : ℕ) (h : n ≤ m) :
    orbitFiniteP (Γ:=Γ) D hD m*orbitFiniteP D hD n=orbitFiniteP D hD n := by
  ext f
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  let Q:=orbitFiniteP (Γ:=Γ) D hD m
  have hS:orbitExhaustionSet D n⊆orbitExhaustionSet D m:=fun _ hx=>⟨hx.1,spanningSets_mono h hx.2⟩
  have hF:=orbitExhaustionLabels_mono (Γ:=Γ) n m h
  filter_upwards [finiteOrbitProjection_ae D _ (orbitExhaustionSet_measurable D hD m) (orbitExhaustionLabels (Γ:=Γ) m) (P f),
    finiteOrbitProjection_ae D _ (orbitExhaustionSet_measurable D hD n) (orbitExhaustionLabels (Γ:=Γ) n) f] with p h1 h2
  change Q (P f) p=P f p
  change Q (P f) p=(if _ then _ else _) at h1
  change P f p=(if _ then _ else _) at h2
  rw [h1,h2]
  by_cases hn:p.1.1.val∈orbitExhaustionSet D n∧p.1.2∈orbitExhaustionLabels (Γ:=Γ) n
  · have hm:p.1.1.val∈orbitExhaustionSet D m∧p.1.2∈orbitExhaustionLabels (Γ:=Γ) m:=⟨hS hn.1,hF hn.2⟩
    simp [hm,hn]
  · simp [hn]

lemma orbitFiniteP_mono_order (n m : ℕ) (h : n ≤ m) :
    orbitFiniteP (Γ:=Γ) D hD n≤orbitFiniteP D hD m := by
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  let Q:=orbitFiniteP (Γ:=Γ) D hD m
  have hPs:IsSelfAdjoint P:=(orbitFiniteP_proj D hD n).2
  have hQs:IsSelfAdjoint Q:=(orbitFiniteP_proj D hD m).2
  have hP2:P*P=P:=by rw [←pow_two];exact (orbitFiniteP_proj D hD n).1
  have hQ2:Q*Q=Q:=by rw [←pow_two];exact (orbitFiniteP_proj D hD m).1
  have hQP:Q*P=P:=orbitFiniteP_mul_of_le D hD n m h
  have hPQ:P*Q=P:=by
    have hh:=congrArg star hQP
    rw [StarMul.star_mul,hPs.star_eq,hQs.star_eq] at hh
    exact hh
  apply sub_nonneg.mp
  have he:star (Q-P)*(Q-P)=Q-P:=by
    rw [star_sub,hQs.star_eq,hPs.star_eq]
    calc
      (Q-P)*(Q-P)=Q*Q-Q*P-P*Q+P*P:=by noncomm_ring
      _=Q-P:=by rw [hQP,hPQ,hP2,hQ2];abel
  rw [←he]
  exact star_mul_self_nonneg _

lemma orbitFiniteP_le_one (n:ℕ):
    orbitFiniteP (Γ:=Γ) D hD n≤1 := by
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  have hp:IsSelfAdjoint P:=(orbitFiniteP_proj D hD n).2
  have hp2:P*P=P:=by rw [←pow_two];exact (orbitFiniteP_proj D hD n).1
  have he:star (1-P)*(1-P)=1-P:=by
    rw [star_sub,star_one,hp.star_eq]
    calc
      (1-P)*(1-P)=1-P-P+P*P:=by noncomm_ring
      _=1-P:=by rw [hp2];abel
  apply sub_nonneg.mp
  rw [←he]
  exact star_mul_self_nonneg _

lemma orbitFiniteP_nonneg (n:ℕ):0≤orbitFiniteP (Γ:=Γ) D hD n:=by
  have he:star (orbitFiniteP (Γ:=Γ) D hD n)*orbitFiniteP D hD n=orbitFiniteP D hD n:=by
    rw [(orbitFiniteP_proj D hD n).2.star_eq,←pow_two,(orbitFiniteP_proj D hD n).1]
  rw [←he]
  exact star_mul_self_nonneg _

lemma trueOrbitVN_sub (T U:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)(hU:U∈TrueOrbitVNSet D hD):
    T-U∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  rw [mul_sub,sub_mul,Set.mem_centralizer_iff.mp hT B hB,Set.mem_centralizer_iff.mp hU B hB]

lemma actualMoment_two (Y:OrbitOp (Γ:=Γ) D):
    actualTraceMoment D hD 2 Y=localizedTraceWeight D hD (star Y*Y) := by
  unfold actualTraceMoment
  rw [show (2:ℝ)/2=1 by norm_num]
  simp_rw [Real.rpow_one]
  rw [cfc_id' ℝ _ (IsSelfAdjoint.star_mul_self Y)]

/-- A genuine finite trace-square operator has vanishing left and right
L2 tails under the actual finite-trace orbit projection exhaustion. -/
theorem actualTraceMoment_two_left_tail (X:OrbitOp (Γ:=Γ) D)
    (hX:X∈TrueOrbitVNSet D hD)(hXf:actualTraceMoment D hD 2 X≠∞):
    Tendsto (fun n:ℕ=>actualTraceMoment D hD 2 ((1-orbitFiniteP D hD n)*X)) atTop (𝓝 0) := by
  let P (n:ℕ):=orbitFiniteP (Γ:=Γ) D hD n
  let T (n:ℕ):=star X*P n*X
  let B:=star X*X
  have hBf:localizedTraceWeight D hD B≠∞:=by simpa only [actualMoment_two,B] using hXf
  have hTpos (n:ℕ):0≤T n:=conjugate_nonneg (orbitFiniteP_nonneg D hD n) X
  let V (n:ℕ):=star X*(1-P n)*X
  have hVpos (n:ℕ):0≤V n:=conjugate_nonneg (sub_nonneg.mpr (orbitFiniteP_le_one D hD n)) X
  have hEq (n:ℕ):B=T n+V n:=by unfold B T V;noncomm_ring
  have hTLe (n:ℕ):T n≤B:=by rw [hEq n];exact le_add_of_nonneg_right (hVpos n)
  have hMono:Monotone (fun n=>localizedTraceWeight D hD (T n)):=by
    intro n m hnm
    apply actual_trace_mono_order D hD
    apply sub_nonneg.mp
    have he:T m-T n=star X*(P m-P n)*X:=by unfold T;noncomm_ring
    rw [he]
    exact conjugate_nonneg (sub_nonneg.mpr (orbitFiniteP_mono_order D hD n m hnm)) X
  have hStrong (v:orbitHilbert (Γ:=Γ) D):
      Tendsto (fun n=>T n v) atTop (𝓝 (B v)):=by
    change Tendsto (fun n=>star X (P n (X v))) atTop (𝓝 (star X (X v)))
    exact (star X : OrbitOp (Γ:=Γ) D).continuous.continuousAt.tendsto.comp (orbitFiniteP_strong D hD (X v))
  have hsup:localizedTraceWeight D hD B=⨆n,localizedTraceWeight D hD (T n):=
    le_antisymm (localizedTraceWeight_le_iSup_strong atTop D hD T B hStrong)
      (iSup_le (fun n=>actual_trace_mono_order D hD _ _ (hTLe n)))
  have hlim:Tendsto (fun n=>localizedTraceWeight D hD (T n)) atTop (𝓝 (localizedTraceWeight D hD B)):=by
    rw [hsup]
    exact tendsto_atTop_iSup hMono
  have hTm (n:ℕ):T n∈TrueOrbitVNSet D hD:=
    actual_bicomm_mul _ (actual_bicomm_mul _ (tensorVN_star_mem_general D hD X hX) (orbitFiniteP_mem D hD n)) hX
  have hVm (n:ℕ):V n∈TrueOrbitVNSet D hD:=
    actual_bicomm_mul _ (actual_bicomm_mul _ (tensorVN_star_mem_general D hD X hX)
      (trueOrbitVN_sub D hD _ _ (trueOrbitVN_one D hD) (orbitFiniteP_mem D hD n))) hX
  have htrace (n:ℕ):localizedTraceWeight D hD B=localizedTraceWeight D hD (T n)+localizedTraceWeight D hD (V n):=by
    rw [hEq n]
    exact localizedTraceWeight_add D hD _ _ (hTm n) (hVm n)
      (fun v=>actual_positive_quad _ (hTpos n) v) (fun v=>actual_positive_quad _ (hVpos n) v)
  have hdiff (n:ℕ):localizedTraceWeight D hD (V n)=localizedTraceWeight D hD B-localizedTraceWeight D hD (T n):=by
    rw [htrace n]
    exact (ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top hBf (actual_trace_mono_order D hD _ _ (hTLe n)))).symm
  have hp (n:ℕ):star (1-P n)*(1-P n)=1-P n:=by
    rw [star_sub,star_one,(orbitFiniteP_proj D hD n).2.star_eq]
    calc
      _=1-P n-P n+P n*P n:=by noncomm_ring
      _=1-P n:=by rw [←pow_two,(orbitFiniteP_proj D hD n).1];abel
  have hV (n:ℕ):actualTraceMoment D hD 2 ((1-P n)*X)=localizedTraceWeight D hD (V n):=by
    rw [actualMoment_two,StarMul.star_mul,←mul_assoc (star X*star (1-P n)),mul_assoc (star X) (star (1-P n)) (1-P n),hp]
  change Tendsto (fun n=>actualTraceMoment D hD 2 ((1-P n)*X)) atTop (𝓝 0)
  simp_rw [hV,hdiff]
  simpa only [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl hBf)

theorem actualTraceMoment_two_right_tail (X:OrbitOp (Γ:=Γ) D)
    (hX:X∈TrueOrbitVNSet D hD)(hXf:actualTraceMoment D hD 2 X≠∞):
    Tendsto (fun n:ℕ=>actualTraceMoment D hD 2 (X*(1-orbitFiniteP D hD n))) atTop (𝓝 0) := by
  have hstar:=tensorVN_star_mem_general D hD X hX
  have hf:actualTraceMoment D hD 2 (star X)≠∞:=by rw [actualTraceMoment_star D hD X hX (by norm_num)];exact hXf
  have h:=actualTraceMoment_two_left_tail D hD (star X) hstar hf
  have he (n:ℕ):actualTraceMoment D hD 2 ((1-orbitFiniteP D hD n)*star X)=
      actualTraceMoment D hD 2 (X*(1-orbitFiniteP D hD n)) := by
    have hm:X*(1-orbitFiniteP D hD n)∈TrueOrbitVNSet D hD:=
      actual_bicomm_mul _ hX (trueOrbitVN_sub D hD _ _ (trueOrbitVN_one D hD) (orbitFiniteP_mem D hD n))
    have hh:=actualTraceMoment_star D hD (X*(1-orbitFiniteP D hD n)) hm (show 0<(2:ℝ) by norm_num)
    rwa [StarMul.star_mul,star_sub,star_one,(orbitFiniteP_proj D hD n).2.star_eq] at hh
  simpa only [he] using h
end
end R407
