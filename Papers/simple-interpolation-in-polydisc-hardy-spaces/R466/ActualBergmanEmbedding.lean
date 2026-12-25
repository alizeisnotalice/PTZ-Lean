import R466.ActualBergmanPacking
namespace R466
open MeasureTheory Set Metric Complex Filter TopologicalSpace
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
universe u

def bergmanPowerIntegral (d:ℕ) (s:ℝ) (f:(Fin d→ℂ)→ℂ):ℝ≥0∞:=
  ∫⁻ x,ENNReal.ofReal (‖f x‖^s) ∂bergmanDiskMeasure d

def analyticZeroExt {d:ℕ} (f:(Fin d→ℂ)→ℂ):=(polydisc d 1).indicator f

theorem analyticZeroExt_analytic {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    PolydiscAnalytic (analyticZeroExt f):=by
  refine ⟨hf.1.congr (fun x hx=>indicator_of_mem hx f),?_⟩
  intro z hz j
  apply (hf.2 z hz j).congr
  intro w hw
  unfold analyticZeroExt
  apply indicator_of_mem
  intro k
  by_cases h:k=j
  · subst k
    simpa [dist_zero_right] using hw
  · simpa [Function.update_of_ne h] using hz k

theorem analyticZeroExt_zero {d:ℕ} (f:(Fin d→ℂ)→ℂ):
    ∀ x∉polydisc d 1,analyticZeroExt f x=0:=fun x hx=>indicator_of_notMem hx f

theorem analyticZeroExt_measurable {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    Measurable (analyticZeroExt f):=polydiscAnalytic_measurable_zero _ (analyticZeroExt_analytic f hf) (analyticZeroExt_zero f)

theorem analyticZeroExt_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) (s:ℝ) (hs:0<s):
    (∫⁻ x,ENNReal.ofReal (‖analyticZeroExt f x‖^s) ∂bergmanMeasure d)=bergmanPowerIntegral d s f:=by
  unfold bergmanPowerIntegral bergmanDiskMeasure
  rw [←lintegral_indicator (polydisc_isOpen d 1).measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx:x∈polydisc d 1
  · simp [analyticZeroExt,hx]
  · simp [analyticZeroExt,hx,Real.zero_rpow hs.ne']

def smallBergmanRadius (z:ℂ):ℝ:=(1-‖z‖)/2
def bigBergmanRadius (N:ℕ) (z:ℂ):ℝ:=(2:ℝ)^N*(1-‖z‖)

theorem smallBergmanRadius_pos (z:ℂ) (hz:‖z‖<1):0<smallBergmanRadius z:=by
  unfold smallBergmanRadius;linarith

theorem bigBergmanRadius_pos (N:ℕ) (z:ℂ) (hz:‖z‖<1):0<bigBergmanRadius N z:=by
  unfold bigBergmanRadius; exact mul_pos (pow_pos (by norm_num) _) (sub_pos.mpr hz)

theorem small_big_Bergman (N:ℕ) (z:ℂ) (hz:‖z‖<1):
    smallBergmanRadius z≤bigBergmanRadius N z:=by
  unfold bigBergmanRadius smallBergmanRadius
  have H:1≤(2:ℝ)^N:=one_le_pow₀ (by norm_num)
  nlinarith

theorem bergman_volume_ratio {d:ℕ} (N:ℕ) (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    (∏ j,areaMeasure (closedBall (z j) (bigBergmanRadius N (z j))))=
       (ENNReal.ofReal ((2*(2:ℝ)^N)^2))^d*
       (∏ j,areaMeasure (closedBall (z j) (smallBergmanRadius (z j)))) :=by
  have he:∀ j,areaMeasure (closedBall (z j) (bigBergmanRadius N (z j)))=
      ENNReal.ofReal ((2*(2:ℝ)^N)^2)*areaMeasure (closedBall (z j) (smallBergmanRadius (z j))) :=by
    intro j
    rw [area_volume _ _ (bigBergmanRadius_pos N _ (hz j)).le,
        area_volume _ _ (smallBergmanRadius_pos _ (hz j)).le,←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold bigBergmanRadius smallBergmanRadius
    ring
  simp_rw [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def areaProductMax (d:ℕ) (F:(Fin d→ℂ)→ℝ≥0∞): (Fin d→ℂ)→ℝ≥0∞ :=
   productBallMax areaMeasure (denseBallCenter (X:=ℂ)) denseBallRadius d F

def bergmanMaxFactor (N d:ℕ):ℝ≥0∞:=((16:ℝ≥0∞)^2)^d*(ENNReal.ofReal ((2*(2:ℝ)^N)^2))^d

/-- True full area pointwise receiver. On a fixed chosen compact submean
rectangle the truncation equals the original s/2 power exactly. -/
theorem bergman_point_receiver {d:ℕ} (N:ℕ) (z:Fin d→ℂ) (hz:z∈polydisc d 1)
    (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f) (hm:Measurable f) (s:ℝ) (hs:0<s)
    (F:(Fin d→ℂ)→ℝ≥0∞) (hF:Measurable F)
    (hEq:∀ x∈univ.pi (fun j=>closedBall (z j) (smallBergmanRadius (z j))),
      F x=ENNReal.ofReal (‖f x‖^(s/2))) :
    ∀ w∈bergmanReceiver N z,ENNReal.ofReal (‖f z‖^s)≤
      (bergmanMaxFactor N d*areaProductMax d F w)^2 :=by
  intro w hw
  let r:=fun j=>smallBergmanRadius (z j)
  let R:=fun j=>bigBergmanRadius N (z j)
  let V:=∏ j,areaMeasure (closedBall (z j) (r j))
  let Q:=univ.pi (fun j=>closedBall (z j) (r j))
  let Q':=univ.pi (fun j=>closedBall (z j) (R j))
  have hr:∀ j,0<r j:=fun j=>smallBergmanRadius_pos _ (hz j)
  have hR:∀ j,0<R j:=fun j=>bigBergmanRadius_pos N _ (hz j)
  have hrz:∀ j,‖z j‖+r j<1:=fun j=>by dsimp [r,smallBergmanRadius];linarith [hz j]
  have hV:V≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>disk_area_pos _ _ (hr j))
  have hVfin:V≠∞:=ENNReal.prod_ne_top (fun j _=>disk_area_fin _ _ (hr j))
  have hsub:=product_disk_submean f hf hm z r hr hrz (s/2) (by positivity)
  have hQ:MeasurableSet Q:=MeasurableSet.pi (Set.to_countable univ) (fun _ _=>measurableSet_closedBall)
  have heq:(∫⁻ x in Q,ENNReal.ofReal (‖f x‖^(s/2)) ∂bergmanMeasure d)=∫⁻ x in Q,F x ∂bergmanMeasure d:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hQ] with x hx
    exact (hEq x hx).symm
  rw [heq] at hsub
  have hQQ':Q⊆Q':=fun x hx=>Set.mem_pi.mpr (fun j hj=>closedBall_subset_closedBall (small_big_Bergman N _ (hz j)) (Set.mem_pi.mp hx j hj))
  have hmax:=arbitrary_rectangle_integral_bound areaMeasure 16 (fun a b hb=>(area_volume_doubling a b hb).le)
    disk_area_pos disk_area_fin d F hF z R hR w (fun j=>Set.mem_pi.mp hw j (mem_univ j))
  have H:V*ENNReal.ofReal (‖f z‖^(s/2))≤V*(bergmanMaxFactor N d*areaProductMax d F w):=by
    calc
      _≤∫⁻ x in Q,F x ∂bergmanMeasure d:=hsub
      _≤∫⁻ x in Q',F x ∂bergmanMeasure d:=lintegral_mono' (Measure.restrict_mono hQQ' le_rfl) le_rfl
      _≤((16:ℝ≥0∞)^2)^d*(∏ j,areaMeasure (closedBall (z j) (R j)))*areaProductMax d F w:=hmax
      _=_:=by
        unfold R areaProductMax bergmanMaxFactor V r
        rw [bergman_volume_ratio N z hz]
        ac_rfl
  have H':ENNReal.ofReal (‖f z‖^(s/2))≤bergmanMaxFactor N d*areaProductMax d F w:=
    (ENNReal.mul_le_mul_left hV hVfin).mp H
  have HH:=pow_le_pow_left₀ (zero_le _) H' 2
  rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),
    show s/2*(↑(2:ℕ):ℝ)=s by push_cast;ring] at HH
  exact HH

/-- For each finite family, choose a single finite truncation above every
compact submean rectangle, then use the actual bounded product maximal.
Uniform constant is independent of chosen truncation and finite family. -/
theorem bergman_embedding_from_packing {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (N:ℕ) (P:ℝ≥0∞) (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,bergmanWeight (z i))≤
      P*bergmanMeasure d (⋃ i∈J,bergmanReceiver N (z i)))
    (s:ℝ) (hs:0<s) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
      P*(bergmanMaxFactor N d)^2*(128:ℝ≥0∞)^d*bergmanPowerIntegral d s f:=by
  let a:=fun i=>ENNReal.ofReal (bergmanWeight (z i))
  have hPack':∀ J:Finset ι,∑ i∈J,a i≤P*bergmanMeasure d (⋃ i∈J,bergmanReceiver N (z i)):=
    packing_real_to_ennreal _ _ (fun i=>(bergmanWeight_pos _ (hz i)).le) _ P hPack
  let g:=analyticZeroExt f
  have hg:=analyticZeroExt_analytic f hf
  have hgm:=analyticZeroExt_measurable f hf
  let U:=(fun x=>ENNReal.ofReal (‖g x‖^(s/2)))
  have hU:Measurable U:=(hgm.norm.pow_const (s/2)).ennreal_ofReal
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  obtain ⟨t,ht0,ht1,ht⟩:=finite_nodes_radius (fun i:↥J=>z i.val) (fun i j=>hz i.val j)
  let R:ℝ:=(1+t)/2
  have hR:R<1:=by dsimp [R];linarith
  have hR0:0<R:=by dsimp [R];linarith
  let V:=closedPolydisc d R
  have hVsub:V⊆polydisc d 1:=fun x hx j=>(hx j).trans_lt hR
  have hVc:ContinuousOn (fun x=>‖g x‖^(s/2)) V:=
    (hg.1.mono hVsub).norm.rpow_const
      (fun _ _=>Or.inr (by positivity))
  obtain ⟨B,hB⟩:=(closedPolydisc_compact d R).exists_bound_of_continuousOn hVc
  let K:=ENNReal.ofReal (|B|+1)
  let F:=fun x=>min (U x) K
  have hF:Measurable F:=hU.min measurable_const
  have hK:K≠∞:=ENNReal.ofReal_ne_top
  have hFK:∀ x,F x≤K:=fun _=>min_le_right _ _
  have hSmall:∀ i∈J,univ.pi (fun j=>closedBall (z i j) (smallBergmanRadius (z i j)))⊆V:=by
    intro i hi x hx j
    have hdist:‖x j-z i j‖≤smallBergmanRadius (z i j):=by simpa [dist_eq_norm] using (Set.mem_pi.mp hx j (mem_univ j))
    have htri:‖x j‖≤‖z i j‖+‖x j-z i j‖:=norm_le_norm_add_norm_sub' _ _
    have H:=ht ⟨i,hi⟩ j
    unfold smallBergmanRadius at hdist
    dsimp [R]
    linarith
  have hEq:∀ i∈J,∀ x∈univ.pi (fun j=>closedBall (z i j) (smallBergmanRadius (z i j))),F x=U x:=by
    intro i hi x hx
    have H:=hB x (hSmall i hi hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at H
    exact min_eq_left (ENNReal.ofReal_le_ofReal (H.trans (by linarith [le_abs_self B])))
  let M:=areaProductMax d F
  have hM:Measurable M:=productBallMax_measurable areaMeasure denseBallCenter denseBallRadius d F hF
  have hMcap:∀ x,M x≤K:=productBallMax_bound areaMeasure denseBallCenter denseBallRadius
    (fun i=>disk_area_pos _ _ (denseBallRadius_pos i))
    (fun i=>disk_area_fin _ _ (denseBallRadius_pos i)) d F K hFK
  let D:=bergmanMaxFactor N d
  have hD:D≠∞:=by
    unfold D bergmanMaxFactor
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  let G:=fun x=>(D*M x)^2
  have hG:Measurable G:=(measurable_const.mul hM).pow_const _
  have hGfin:∀ x,G x≠∞:=fun x=>ENNReal.pow_ne_top (ENNReal.mul_ne_top hD (ne_of_lt ((hMcap x).trans_lt (lt_top_iff_ne_top.mpr hK))))
  let b:ι→ℝ:=fun i=>if i∈J then ‖f (z i)‖^s else 0
  have hb:∀ i,0≤b i:=fun i=>by unfold b;split<;>positivity
  have hDom:∀ i x,x∈bergmanReceiver N (z i)→ENNReal.ofReal (b i)≤G x:=by
    intro i x hx
    by_cases hi:i∈J
    · simp only [b,if_pos hi]
      have H:=bergman_point_receiver N (z i) (hz i) g hg hgm s hs F hF (hEq i hi) x hx
      simpa [g,analyticZeroExt,hz i] using H
    · simp [b,hi]
  have hTrans:=packing_layercake_transfer (bergmanMeasure d) a (fun i=>bergmanReceiver N (z i)) P
    hPack' b hb G hG hGfin hDom
  rw [tsum_eq_sum (s:=J) (fun i hi=>by simp [b,hi])] at hTrans
  have hStrong:=productBallMax_strong_bounded areaMeasure 16
    (fun c r hr=>(area_volume_doubling c r hr).le) denseBallCenter denseBallRadius
    (fun i=>(denseBallRadius_pos i).le) (fun i=>disk_area_pos _ _ (denseBallRadius_pos i))
    (fun i=>disk_area_fin _ _ (denseBallRadius_pos i)) (p:=2) (by norm_num) d F hF K hK hFK
  have hStrong':(∫⁻ x,(M x)^2 ∂bergmanMeasure d)≤(128:ℝ≥0∞)^d*(∫⁻ x,(F x)^2 ∂bergmanMeasure d):=by
    simp only [ENNReal.rpow_natCast] at hStrong
    norm_num at hStrong
    exact hStrong
  have hForce:(∫⁻ x,(F x)^2 ∂bergmanMeasure d)≤bergmanPowerIntegral d s f:=by
    calc
      _≤∫⁻ x,(U x)^2 ∂bergmanMeasure d:=lintegral_mono (fun x=>pow_le_pow_left₀ (zero_le _) (min_le_left _ _) _)
      _=∫⁻ x,ENNReal.ofReal (‖g x‖^s) ∂bergmanMeasure d:=by
        apply lintegral_congr
        intro x
        unfold U
        rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),
          show s/2*(↑(2:ℕ):ℝ)=s by push_cast;ring]
      _=_:=analyticZeroExt_power f s hs
  have hEqSum:(∑ i∈J,a i*ENNReal.ofReal (‖f (z i)‖^s))=∑ i∈J,a i*ENNReal.ofReal (b i):=by
    apply Finset.sum_congr rfl
    intro i hi
    simp [b,hi]
  rw [hEqSum]
  calc
    _≤P*(∫⁻ x,G x ∂bergmanMeasure d):=hTrans
    _=P*(D^2*(∫⁻ x,(M x)^2 ∂bergmanMeasure d)):=by
      unfold G
      simp_rw [mul_pow]
      rw [lintegral_const_mul _ (hM.pow_const _)]
    _≤P*(D^2*((128:ℝ≥0∞)^d*(∫⁻ x,(F x)^2 ∂bergmanMeasure d))):=
      mul_le_mul_left' (mul_le_mul_left' hStrong' _) _
    _≤_:=by
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_left' hForce _

end
end R466
