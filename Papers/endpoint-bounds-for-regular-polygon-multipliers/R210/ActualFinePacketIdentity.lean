import R210.ActualFinePacketKernel
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def bandPatchSymbol (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1) (j:ℕ):Symbol:=
  ⟨fun ξ=>↑(bandFn j ξ*Q ξ),by
    unfold bandFn
    exact Complex.continuous_ofReal.measurable.comp (((bandProfile_smooth.continuous.comp (by unfold radialDeficit;fun_prop)).mul hQ).measurable),
  ⟨1,fun ξ=>by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (bandProfile_bound _) (hQb ξ) (abs_nonneg _) (by norm_num:0≤(1:ℝ))).trans_eq (by ring)⟩⟩

def bandSpectrum (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1) (j:ℕ):Spectrum:=
  s.apply (bandPatchSymbol Q hQ hQb j)

lemma bandSpectrum_nonzero (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1) (j:ℕ) (ξ:Plane)
    (h:bandSpectrum s Q hQ hQb j ξ≠0):
    bandFn j ξ≠0∧Q ξ≠0:=by
  constructor
  · intro H;apply h;simp [bandSpectrum,bandPatchSymbol,Spectrum.apply,H]
  · intro H;apply h;simp [bandSpectrum,bandPatchSymbol,Spectrum.apply,H]

lemma bandSpectrum_arc (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) (j:ℕ) (ξ:Plane) (h:bandSpectrum s Q hQ hQb j ξ≠0):
    (ξ 0)^2<1∧|ξ 1-R210.upperArc (ξ 0)|≤272*(coarseH j)^2:=by
  obtain ⟨hB,hP⟩:=bandSpectrum_nonzero s Q hQ hQb j ξ h
  have H:=band_actual_support hB
  have hy:=hQsup _ hP
  have hS:ξ 0^2+ξ 1^2≤1:=by
    unfold radialDeficit at H
    nlinarith [H.2.1,sq_nonneg (coarseH j)]
  have hx:(ξ 0)^2<1:=by nlinarith
  refine ⟨hx,?_⟩
  let b:=R210.upperArc (ξ 0)
  have hb:0≤b:=Real.sqrt_nonneg _
  have hB:b^2=1-(ξ 0)^2:=Real.sq_sqrt (by linarith)
  have H1:|ξ 1-b| * (ξ 1+b)≤68*(coarseH j)^2:=by
    rw [←abs_of_nonneg (show 0≤ξ 1+b by linarith),←abs_mul,show (ξ 1-b)*(ξ 1+b)= -(radialDeficit ξ) by unfold radialDeficit;nlinarith [hB],abs_neg]
    rw [abs_of_pos (by linarith [H.2.1] :0<radialDeficit ξ)]
    exact H.2.2.le
  have H2:=mul_le_mul_of_nonneg_left (show 1/4≤ξ 1+b by linarith) (abs_nonneg (ξ 1-b))
  change |ξ 1-b|≤_
  linarith [H2.trans H1]

lemma coarseH_small {j:ℕ} (hj:7 ≤ j):coarseH j≤1/128:=by
  rw [coarseH_eq,←one_div]
  apply (div_le_div_iff₀ (pow_pos (by norm_num:0<(2:ℝ)) _) (by norm_num:0<(128:ℝ))).mpr
  simpa only [one_mul] using (show (128:ℝ)≤2^j from (show (128:ℝ)=(2:ℝ)^7 by norm_num).le.trans
    (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hj))

lemma fineCell_active_of_band (Q:Plane→ℝ) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1)
    {j:ℕ} (hj:7 ≤ j) (m:ScaleLabel j) (i:FineLabel j) (hi:fineValid m i) (ξ:Plane)
    (hB:bandFn j ξ≠0) (hP:Q ξ≠0) (hx:ξ 0∈gridCell (fineH m) (fineIndex m i)):
    activeFine m i:=by
  refine ⟨hi,?_⟩
  have H:=band_actual_support hB
  have hy:=hQsup _ hP
  have hS:(ξ 0)^2+(ξ 1)^2≤1:=by unfold radialDeficit at H;nlinarith [H.2.1,sq_nonneg (coarseH j)]
  have hx0:|ξ 0|≤98/100:=by nlinarith [sq_abs (ξ 0),abs_nonneg (ξ 0)]
  have hh:fineH m≤coarseH j:=by rw [fineH_eq];exact div_le_self (coarseH_pos j).le (dyadicD_one m)
  have H1:=fineCenter_close m i hx
  rw [abs_sub_comm] at H1
  have HH:|fineCenter m i|≤|fineCenter m i-ξ 0|+|ξ 0|:=by simpa using abs_sub_le (fineCenter m i) (ξ 0) 0
  exact HH.trans (by linarith [H1,hx0,coarseH_small hj])

lemma finePacket_equals_band_on_cell (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1)
    {j:ℕ} (hj:7 ≤ j) (m:ScaleLabel j) (i:FineLabel j) (hi:fineValid m i) (ξ:Plane)
    (hB:bandFn j ξ≠0) (hP:Q ξ≠0) (hx:ξ 0∈gridCell (fineH m) (fineIndex m i)):
    finePacket Q hQ m (blockIndex m i) i ξ=(↑(bandFn j ξ*Q ξ):ℂ):=by
  have hAct:=fineCell_active_of_band Q hQsup hj m i hi ξ hB hP hx
  have hGrp:i∈groupActive m (blockIndex m i):=⟨hAct,rfl⟩
  rw [finePacket_fn,if_pos hGrp]
  have hW:fineBump ((ξ 0-fineCenter m i)/fineH m)=1:=fineBump.one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos (fineH_pos m)]
    change _≤1
    exact (div_le_one (fineH_pos m)).mpr ((fineCenter_close m i hx).trans (by linarith [fineH_pos m])))
  have H:=band_actual_support hB
  have hy:=hQsup _ hP
  have hS:(ξ 0)^2+(ξ 1)^2≤1:=by unfold radialDeficit at H;nlinarith [H.2.1,sq_nonneg (coarseH j)]
  have hx0:|ξ 0|≤1:=by nlinarith [sq_abs (ξ 0),abs_nonneg (ξ 0)]
  have hRad:|(ξ 0)^2+(ξ 1)^2-1|≤68*(coarseH j)^2:=by
    rw [show (ξ 0)^2+(ξ 1)^2-1= -(radialDeficit ξ) by unfold radialDeficit;ring,abs_neg,abs_of_pos (by linarith [H.2.1] :0<radialDeficit ξ)]
    exact H.2.2.le
  have hh:fineH m≤coarseH j:=by rw [fineH_eq];exact div_le_self (coarseH_pos j).le (dyadicD_one m)
  have hHD:fineH m*dyadicD m=coarseH j:=by rw [fineH_eq];exact div_mul_cancel₀ _ (dyadicD_pos m).ne'
  have Hgeo:=actual_arc_packet_geometry (coarseH_pos j) (coarseH_le_one j) (fineH_pos m) hh (dyadicD_pos m) hHD.le
    (C:=68) (c:=1/10) (L:=1010) (by norm_num) (by norm_num) (by norm_num)
    (t:=fineCenter m i) (t0:=0) (slope:=groupSlope m (blockIndex m i)) (x:=ξ 0) (y:=ξ 1)
    (hAct.2.trans (by norm_num)) hx0 (by linarith) (upperArc_large hAct.2) hRad
    ((fineCenter_close m i hx).trans (by linarith [fineH_pos m])) (groupSlope_error m _ i hGrp)
  have hV:verticalBump ((ξ 1-R210.upperArc (fineCenter m i)-groupSlope m (blockIndex m i)*(ξ 0-fineCenter m i))/(coarseH j)^2)=1:=
    verticalBump.one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (sq_nonneg (coarseH j))]
      change _≤3000000
      apply (div_le_iff₀ (sq_pos_of_pos (coarseH_pos j))).mpr
      norm_num at Hgeo
      nlinarith [sq_nonneg (coarseH j)])
  rw [hW,hV,mul_one,mul_one]

end
end R210.Actual
