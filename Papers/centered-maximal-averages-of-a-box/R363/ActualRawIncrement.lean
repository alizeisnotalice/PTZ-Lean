import R363.ActualRawDerivative
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000

lemma rawVRight_ae_eq (s x:ℝ):rawVRight s x=ᵐ[volume] rawV s x:=by
  have hz:∀ᵐ r:ℝ ∂volume,r≠s-|x|:=by rw [ae_iff];simp
  filter_upwards [hz] with r hr
  simp [rawVRight,hr]

lemma rawV_integrable_Icc {s x a b:ℝ} (ha:0<a):IntegrableOn (rawV s x) (Icc a b):=by
  apply (integrableOn_const (C:=1/a) (measure_Icc_lt_top (a:=a) (b:=b)).ne).mono'
      (rawV_measurable s x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hR:0<r:=ha.trans_le hr.1
  rw [Real.norm_eq_abs,abs_of_nonneg (rawV_bounds hR).1]
  exact (rawV_bounds hR).2.trans (one_div_le_one_div_of_le ha hr.1)

lemma rawT_increment_le {s x a b:ℝ} (hs:0<s) (ha:0<a) (hb:a≤b) (hp:|x|<s+a):
    rawT s x b-rawT s x a≤∫ r in a..b,rawV s x r:=by
  have hI:IntegrableOn (rawV s x) (Icc a b):=rawV_integrable_Icc ha
  have hIR:IntegrableOn (rawVRight s x) (Icc a b):=hI.congr (ae_restrict_of_ae (rawVRight_ae_eq s x).symm)
  have hD (r:ℝ) (hr:r∈Ioo a b):∃ v,HasDerivWithinAt (rawT s x) v (Ioi r) r ∧ v≤rawVRight s x r:=
    rawT_right_deriv_bound hs (ha.trans hr.1) (by linarith [hr.1])
  let v:=fun r:ℝ=>if h:r∈Ioo a b then (hD r h).choose else 0
  have H:=intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hb
    (rawT_continuousOn hs ha hp) (g':=v)
    (fun r hr=>by rw [show v r=(hD r hr).choose by unfold v;rw [dif_pos hr]];exact (hD r hr).choose_spec.1) hIR
    (fun r hr=>by rw [show v r=(hD r hr).choose by unfold v;rw [dif_pos hr]];exact (hD r hr).choose_spec.2)
  exact H.trans_eq (intervalIntegral.integral_congr_ae ((rawVRight_ae_eq s x).mono (fun _ hx _=>hx)))

lemma VCoord_raw {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l xi:ℝ):
    VCoord C.toChain i l xi=rawRate C i l*rawV (C.s i) xi (C.r i l):=by
  unfold VCoord rawV
  change (if C.r i l<C.s i then logRate C i l*BFun (C.s i) (C.r i l) xi/2
    else logRate C i l*(1-BFun (C.s i) (C.r i l) xi/2))=_
  unfold logRate
  split_ifs <;> ring

lemma actual_coordinate_increment {d:ℕ} (C:ActualBoxChain d) (i:Fin d) {u v x:ℝ}
    (huv:u≤v) (hx:|x|<C.s i+C.r i u):
    IntervalIntegrable (fun l=>VCoord C.toChain i l x) volume u v ∧
    rawT (C.s i) x (C.r i v)-rawT (C.s i) x (C.r i u)≤∫ l in u..v,VCoord C.toChain i l x:=by
  let a:=C.r i u
  let b:=C.r i v
  have hI:= (rawV_integrable_Icc (s:=C.s i) (x:=x) (b:=b) (C.hr_pos i u)).mono_set Ioc_subset_Icc_self
  have hS:=(rawRate_primitive C i).monotone_substitution (C.hr_mono i) (rawRate_nonneg C i)
    (rawV_measurable (C.s i) x) huv hI
  simp_rw [←VCoord_raw C i] at hS
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr hS.1,
    (rawT_increment_le (C.hs_pos i) (C.hr_pos i u) (C.hr_mono i huv) hx).trans_eq hS.2.symm⟩

lemma negLogAvg_sum_rawT {d:ℕ} (C:ActualBoxChain d) (l:ℝ) (x:Fin d→ℝ)
    (h:0<avgFun C.toChain l x):negLogAvg C.toChain l x=∑ i:Fin d,rawT (C.s i) (x i) (C.r i l):=by
  unfold negLogAvg avgFun rawT
  rw [Real.log_prod (s:=univ) (f:=fun i:Fin d=>hFun (C.toChain.s i) (C.toChain.r i l) (x i))
    (fun i _=>((hFun_pos_iff (C.hs_pos i) (C.hr_pos i l)).mpr ((avgFun_pos_iff C.toChain l x).mp h i)).ne'),sum_neg_distrib]
  rfl

lemma actual_path_increment {d:ℕ} (C:ActualBoxChain d) {u v:ℝ} (huv:u≤v) {x:Fin d→ℝ}
    (hx:0<avgFun C.toChain u x):
    IntervalIntegrable (fun l=>VFun C.toChain l x) volume u v ∧
    negLogAvg C.toChain v x-negLogAvg C.toChain u x≤∫ l in u..v,VFun C.toChain l x:=by
  have h (i:Fin d):=actual_coordinate_increment C i huv ((avgFun_pos_iff C.toChain u x).mp hx i)
  have hI:IntervalIntegrable (∑ i:Fin d,fun l=>VCoord C.toChain i l (x i)) volume u v:=
    IntervalIntegrable.sum _ (fun i _=>(h i).1)
  simp_rw [VFun_eq_sum_VCoord]
  have he:(∑ i:Fin d,fun l=>VCoord C.toChain i l (x i))=(fun l=>∑ i:Fin d,VCoord C.toChain i l (x i)):=funext (fun l=>Finset.sum_apply l _ _)
  rw [he] at hI
  refine ⟨hI,?_⟩
  rw [negLogAvg_sum_rawT C v x (avgFun_pos_of_le C.toChain huv hx),negLogAvg_sum_rawT C u x hx,
    ←sum_sub_distrib,intervalIntegral.integral_finset_sum (fun i _=>(h i).1)]
  exact sum_le_sum (fun i _=>(h i).2)

end
end R363
