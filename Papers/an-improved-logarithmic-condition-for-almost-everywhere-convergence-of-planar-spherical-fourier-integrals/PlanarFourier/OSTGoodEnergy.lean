import PlanarFourier.OSTGoodNear
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

lemma three_term_norm_square (a b c:ℂ):
    ‖a+b+c‖^2≤3*(‖a‖^2+‖b‖^2+‖c‖^2):=by
  have h:‖a+b+c‖≤‖a‖+‖b‖+‖c‖:=(norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have h2:=pow_le_pow_left₀ (norm_nonneg _) h 2
  exact h2.trans (by nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)])

 /-- Actual OST §6.1 good collection energy: the input is a true
L² function of absolute value bounded by the indicator of F, and
the exceptional set is the full uncentered Hardy–Littlewood one. -/
theorem actual_good_energy :
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),separated S→
      ∀F:Set ℝ,MeasurableSet F→∀lam>0,
      (∀P∈S,¬P.time.cell⊆fullMaxBad F lam)→∀f:TimeL2,restrictedInput f F→
      ∀M:ℤ,energyBound S M (fun P=>‖packetCoefficient f P‖^2) (C*lam):=by
  obtain ⟨C_b,hCb,Hb⟩:=actual_overlap_bessel
  obtain ⟨C_s,hCs,Hs⟩:=actual_cancellation_schur
  obtain ⟨C_f,hCf,Hf⟩:=actual_good_far_energy
  let C2:=3*(432*C_b+432*C_s+C_f)
  let C:=Real.sqrt C2+1
  have hC2:0<C2:=by unfold C2;positivity
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,fun ρ S hSep F hF lam hlam hGood f hf M T hT=>?_⟩
  let A:=lTree S T
  have hA:A⊆S:=filter_subset _ _
  have hO(P:MultiTile ρ)(hP:P∈A):lOverlaps P T:=(mem_lTree.mp hP).2.2
  have hSub(P:MultiTile ρ)(hP:P∈A):P.time.cell⊆T.time.cell:=(mem_lTree.mp hP).2.1.1
  by_cases hn:A.Nonempty
  · obtain ⟨R,hR,hCover,hStop,hLen⟩:=exact_three_top_partition A T.time hn hSub
    let g:=demodInput T.freq f
    let U:=T.time.dilate 3
    let B:=12*lam
    have hB:0≤B:=by unfold B;positivity
    have hU:MeasurableSet U:=measurableSet_Ico
    have hUfin:volume U≠∞:=by unfold U;rw [dilate_volume];simp
    have hMass(J:Dyadic)(hJ:J∈R):∫ x in J.cell,‖g x‖≤B*J.len:=by
      apply demodInput_cell_mass T.freq f F hF hf J B hB
      exact five_partition_cell_mass hlam (fun P hP=>hGood P (hA hP)) (hStop J hJ).2
    have hg (J:Dyadic)(hJ:J∈R):IntegrableOn g J.cell:=demodInput_integrable_cell _ _ F hf _
    let hGm:=remodMean_memLp T.freq R g U hU hUfin hR hCover B hB hMass
    let G:TimeL2:=hGm.toLp (remodMean T.freq R g)
    have hGnorm:‖G‖^2≤(12*lam)^2*(3*T.len):=by
      have h:=remodMean_energy T.freq R g U hU hUfin hR hCover B hB hMass
      unfold U at h
      rw [dilate_volume,ENNReal.toReal_ofReal (mul_nonneg (by norm_num:0≤(3:ℝ)) T.time.len_pos.le)] at h
      exact h
    have hGoodSum:∑ P∈A,‖packetCoefficient G P‖^2≤432*C_b*lam^2*T.len:=by
      refine (Hb ρ S A hSep hA T hO G).trans ((mul_le_mul_of_nonneg_left hGnorm hCb.le).trans_eq ?_)
      ring
    have hCancel:∑ P∈A,‖cancellationCoefficient P T R g‖^2≤432*C_s*lam^2*T.len:=by
      have h:=Hs ρ S A hSep hA T hO R hR (fun J hJ=>(hStop J hJ).1) g hg B hB hMass
      rw [hLen] at h
      refine h.trans_eq ?_
      unfold B TreeTop.len
      ring
    have hFar:∑ P∈A,‖farCoefficient P T.time f‖^2≤C_f*lam^2*T.len:=
      Hf ρ S A hSep hA T hO hSub F hF lam hlam (fun P hP=>hGood P (hA hP)) f hf
    have hCoeff(P:MultiTile ρ)(hP:P∈A):
        packetCoefficient f P=packetCoefficient G P+cancellationCoefficient P T R g+farCoefficient P T.time f:=by
      exact actual_good_coefficient_split P T R hR hCover f B hB hMass
    change ∑ P∈A,‖packetCoefficient f P‖^2≤(C*lam)^2*T.len
    calc
      _≤∑ P∈A,3*(‖packetCoefficient G P‖^2+‖cancellationCoefficient P T R g‖^2+
          ‖farCoefficient P T.time f‖^2):=sum_le_sum (fun P hP=>by rw [hCoeff P hP];exact three_term_norm_square _ _ _)
      _≤C2*lam^2*T.len:=by
        rw [←Finset.mul_sum,sum_add_distrib,sum_add_distrib]
        have h:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add hGoodSum hCancel) hFar) (by norm_num:0≤(3:ℝ))
        exact h.trans_eq (by unfold C2;ring)
      _≤_:=by
        have hh: C2≤C^2:=by
          unfold C
          nlinarith [Real.sq_sqrt hC2.le,Real.sqrt_nonneg C2]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) T.len_pos.le
  · have he:A=∅:=not_nonempty_iff_eq_empty.mp hn
    change ∑ P∈A,‖packetCoefficient f P‖^2≤(C*lam)^2*T.len
    rw [he,sum_empty]
    exact mul_nonneg (sq_nonneg _) T.len_pos.le

lemma fullMaxBad_one_empty (F:Set ℝ):fullMaxBad F 1=∅:=by
  ext x
  simp only [mem_empty_iff_false,iff_false]
  intro hx
  obtain ⟨z,hz⟩:=mem_iUnion.mp hx
  have h:=z.property
  have hb:=h.2
  have hV:=measure_mono (μ:=volume) (inter_subset_right:F∩Metric.closedBall z.val.1 z.val.2⊆Metric.closedBall z.val.1 z.val.2)
  rw [Real.volume_closedBall] at hV
  unfold maxBadBall at h
  simp only [one_mul] at hb
  exact (not_lt_of_ge hV) hb

/-- Same actual energy with global bound 1_F≤1, used for the
large |F|/|E| restricted interpolation side. -/
theorem actual_initial_energy :
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),separated S→
      ∀F:Set ℝ,MeasurableSet F→∀f:TimeL2,restrictedInput f F→∀M:ℤ,
        energyBound S M (fun P=>‖packetCoefficient f P‖^2) C:=by
  obtain ⟨C,hC,H⟩:=actual_good_energy
  refine ⟨C,hC,fun ρ S hSep F hF f hf M=>?_⟩
  have hh(P:MultiTile ρ)(hP:P∈S):¬P.time.cell⊆fullMaxBad F 1:=by
    rw [fullMaxBad_one_empty]
    intro h
    exact (h (center_mem_cell P.time)).elim
  simpa only [mul_one] using H ρ S hSep F hF 1 zero_lt_one hh f hf M

end
end PlanarFourier.OST
