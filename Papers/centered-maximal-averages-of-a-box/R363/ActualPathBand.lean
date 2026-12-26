import R363.ActualRawIncrement
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000

/-- Last crossing of L before first crossing of L+h, obtained solely
from continuity on a compact interval and the intermediate value theorem. -/
theorem exists_strict_crossing {T:ℝ→ℝ} {a b L h:ℝ} (hab:a≤b) (hh:0<h)
    (hT:ContinuousOn T (Icc a b)) (ha:T a<L) (hb:L+h<T b):
    ∃ u v, a≤u ∧ u<v ∧ v≤b ∧ T u=L ∧ T v=L+h ∧ ∀ t∈Ioo u v,L<T t ∧ T t<L+h:=by
  let E:=Icc a b ∩ T ⁻¹' {L+h}
  have hE:IsCompact E:=isCompact_Icc.of_isClosed_subset
    (hT.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hEn:E.Nonempty:=by
    obtain ⟨v,hv,hTv⟩:=intermediate_value_Icc hab hT (show L+h∈Icc (T a) (T b) from ⟨by linarith,hb.le⟩)
    exact ⟨v,hv,hTv⟩
  obtain ⟨v,hv⟩:=hE.exists_isLeast hEn
  have hva:a≤v:=hv.1.1.1
  have hvb:v≤b:=hv.1.1.2
  have hTv:T v=L+h:=hv.1.2
  have hTvlt (t:ℝ) (ht:t∈Ico a v):T t<L+h:=by
    by_contra! hn
    obtain ⟨q,hq,hTq⟩:=intermediate_value_Icc ht.1 (hT.mono (Icc_subset_Icc le_rfl (ht.2.le.trans hvb)))
      (show L+h∈Icc (T a) (T t) from ⟨by linarith,hn⟩)
    have hqE:q∈E:=⟨⟨hq.1,hq.2.trans (ht.2.le.trans hvb)⟩,hTq⟩
    exact not_lt.mpr (hv.2 hqE) (hq.2.trans_lt ht.2)
  let F:=Icc a v ∩ T ⁻¹' {L}
  have hTc:ContinuousOn T (Icc a v):=hT.mono (Icc_subset_Icc_right hvb)
  have hF:IsCompact F:=isCompact_Icc.of_isClosed_subset
    (hTc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hFn:F.Nonempty:=by
    obtain ⟨u,hu,hTu⟩:=intermediate_value_Icc hva hTc (show L∈Icc (T a) (T v) from ⟨ha.le,by linarith⟩)
    exact ⟨u,hu,hTu⟩
  obtain ⟨u,hu⟩:=hF.exists_isGreatest hFn
  have hua:a≤u:=hu.1.1.1
  have huv:u≤v:=hu.1.1.2
  have hTu:T u=L:=hu.1.2
  have huv':u<v:=lt_of_le_of_ne huv (by intro he;rw [he,hTv] at hTu;linarith)
  refine ⟨u,v,hua,huv',hvb,hTu,hTv,?_⟩
  intro t ht
  refine ⟨?_,hTvlt t ⟨hua.trans ht.1.le,ht.2⟩⟩
  by_contra! hn
  obtain ⟨q,hq,hTq⟩:=intermediate_value_Icc ht.2.le (hTc.mono (Icc_subset_Icc (hua.trans ht.1.le) le_rfl))
    (show L∈Icc (T t) (T v) from ⟨hn,by linarith⟩)
  have hqF:q∈F:=⟨⟨hua.trans (ht.1.le.trans hq.1),hq.2⟩,hTq⟩
  exact not_lt.mpr (hu.2 hqF) (ht.1.trans_le hq.1)

lemma avgFun_time_continuous {d:ℕ} (C:BoxChain d) (x:Fin d→ℝ):Continuous (fun l=>avgFun C l x):=by
  unfold avgFun
  apply continuous_finset_prod
  intro i _
  unfold hFun overlapLen
  apply Continuous.div
  · exact continuous_const.max ((continuous_const.min (continuous_const.add (C.hr_cont i))).sub (continuous_const.max (continuous_const.sub (C.hr_cont i))))
  · exact continuous_const.mul (C.hr_cont i)
  · intro l
    exact mul_ne_zero (by norm_num) (C.hr_pos i l).ne'

lemma negLogAvg_continuousOn {d:ℕ} (C:BoxChain d) {a b:ℝ} {x:Fin d→ℝ}
    (h:0<avgFun C a x):ContinuousOn (fun l=>negLogAvg C l x) (Icc a b):=
  ((avgFun_time_continuous C x).continuousOn.log (fun _ hl=>(avgFun_pos_of_le C hl.1 h).ne')).neg

theorem actual_pointwise_band {d:ℕ} (C:ActualBoxChain d):PointwiseBandHyp C.toChain:=by
  constructor
  intro L h hh x hM
  let B:=C.toChain
  obtain ⟨a,ha⟩:∃ a:ℝ,Real.exp (-L)<avgFun B a x:=(lt_ciSup_iff (avgFun_bddAbove B x)).mp hM
  have hA:0<avgFun B a x:=(Real.exp_pos _).trans ha
  have hT:negLogAvg B a x<L:=by
    have h:=Real.log_lt_log (Real.exp_pos _) ha
    rw [Real.log_exp] at h
    unfold negLogAvg;linarith
  obtain ⟨b0,hb0⟩:=exists_negLogAvg_gt B x (L+h)
  let b:=max (a+1) b0
  have hab:a≤b:=by dsimp [b];linarith [le_max_left (a+1) b0]
  have hb: L+h<negLogAvg B b x:=hb0 b (le_max_right _ _) (avgFun_pos_of_le B hab hA)
  obtain ⟨u,v,hau,huv,hvb,hu,hv,hband⟩:=exists_strict_crossing hab hh (negLogAvg_continuousOn B hA) hT hb
  have hU:0<avgFun B u x:=avgFun_pos_of_le B hau hA
  have H:=actual_path_increment C huv.le hU
  have hI:IntegrableOn (fun l=>VFun B l x) (Ioo u v):=H.1.1.mono_set Ioo_subset_Ioc_self
  have hInc:h≤∫ l in Ioo u v,VFun B l x:=by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le huv.le]
    linarith [H.2]
  have hNN:=fun l=>VFun_nonneg B l x
  calc ENNReal.ofReal h≤ENNReal.ofReal (∫ l in Ioo u v,VFun B l x):=ENNReal.ofReal_le_ofReal hInc
    _=∫⁻ l in Ioo u v,ENNReal.ofReal (VFun B l x):=
      ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hNN)
    _≤_:=by
      rw [←lintegral_indicator measurableSet_Ioo]
      apply lintegral_mono
      intro t
      by_cases ht:t∈Ioo u v
      · have hp:=avgFun_pos_of_le B (hau.trans ht.1.le) hA
        change (Ioo u v).indicator (fun l=>ENNReal.ofReal (VFun B l x)) t ≤ ENNReal.ofReal (if L<negLogAvg B t x ∧ negLogAvg B t x<L+h ∧ 0<avgFun B t x then VFun B t x else 0)
        simp [ht,(hband t ht).1,(hband t ht).2,hp]
      · simp [ht]

end
end R363
