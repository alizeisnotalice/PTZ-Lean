import R339.CSWZActualBranchProfile
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma cubeBranchLog_log_eq {d B:ℕ}(hB:0<B)(P:Finset (Param d))(i:ℕ):
    Real.log ((cubeParent B i P).card:ℝ)=macroLog B*cubeBranchLog B P i:=by
  unfold cubeBranchLog
  field_simp [(macroLog_pos hB).ne']

lemma cubeBranchLog_nearlinear_power {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hP:P.Nonempty){t ξ:ℝ}
    (hNear:∀i≤n,|cubeBranchLog B P i-t*(i:ℝ)|≤ξ*(n:ℝ)):
    ∀i≤n,(baseScale B n)^ξ*(baseScale B i)^(-t)≤(cubeParent B i P).card∧
      ((cubeParent B i P).card:ℝ)≤(baseScale B n)^(-ξ)*(baseScale B i)^(-t):=by
  intro i hi
  have hδ:=baseScale_pos B n
  have hr:=baseScale_pos B i
  have hA:0<(baseScale B n)^ξ*(baseScale B i)^(-t):=by positivity
  have hB':0<(baseScale B n)^(-ξ)*(baseScale B i)^(-t):=by positivity
  have hPi:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  have H:=abs_le.mp (hNear i hi)
  have HL:=mul_le_mul_of_nonneg_left H.1 (macroLog_pos hB).le
  have HU:=mul_le_mul_of_nonneg_left H.2 (macroLog_pos hB).le
  refine ⟨(Real.log_le_log_iff hA hPi).mp ?_,(Real.log_le_log_iff hPi hB').mp ?_⟩
  · rw [Real.log_mul (Real.rpow_pos_of_pos hδ ξ).ne' (Real.rpow_pos_of_pos hr (-t)).ne',
      Real.log_rpow hδ,Real.log_rpow hr,baseScale_log,baseScale_log,cubeBranchLog_log_eq hB]
    nlinarith only [HL]
  · rw [Real.log_mul (Real.rpow_pos_of_pos hδ (-ξ)).ne' (Real.rpow_pos_of_pos hr (-t)).ne',
      Real.log_rpow hδ,Real.log_rpow hr,baseScale_log,baseScale_log,cubeBranchLog_log_eq hB]
    nlinarith only [HU]

lemma cubeBranchLog_tail_power {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hP:P.Nonempty){t ξ:ℝ}{i:ℕ}
    (hTail:cubeBranchLog B P n-cubeBranchLog B P i≤t*((n:ℝ)-(i:ℝ))+ξ*(n:ℝ)):
    ((cubeParent B n P).card:ℝ)/(cubeParent B i P).card≤
      (baseScale B n)^(-ξ)*(baseScale B i/baseScale B n)^t:=by
  have hN:0<((cubeParent B n P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=n)
  have hI:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  have hδ:=baseScale_pos B n
  have hr:=baseScale_pos B i
  apply (Real.log_le_log_iff (div_pos hN hI) (by positivity)).mp
  rw [Real.log_div hN.ne' hI.ne',cubeBranchLog_log_eq hB,cubeBranchLog_log_eq hB,
    Real.log_mul (Real.rpow_pos_of_pos hδ (-ξ)).ne' (Real.rpow_pos_of_pos (div_pos hr hδ) t).ne',
    Real.log_rpow hδ,Real.log_rpow (div_pos hr hδ),Real.log_div hr.ne' hδ.ne',baseScale_log,baseScale_log]
  have H:=mul_le_mul_of_nonneg_left hTail (macroLog_pos hB).le
  nlinarith only [H]

/-- Literal all-dyadic-scale Katz–Tao bound for any subset of an
actual uniform grid reference whose terminal branching increments
obey the critical tail condition. -/
theorem uniform_tail_literal_KT {d B n:ℕ}{U P:Finset (Param d)}(hB:0<B)
    (hUg:GridPoints (baseScale B n) U)(hU:CubeUniform B n U)(hP:P⊆U)
    {t ξ:ℝ}(ht:0≤t)
    (hTail:∀i≤n,cubeBranchLog B U n-cubeBranchLog B U i≤t*((n:ℝ)-(i:ℝ))+ξ*(n:ℝ)):
    LiteralGridKatzTao (baseScale B n) t ((baseScale B n)^(-ξ)*((2:ℝ)^B)^t) (B*n) P:=by
  let δ:=baseScale B n
  have hUn:=cubeUniform_nonempty hU
  have hBlock:∀i≤n,∀u:Param d,((P.filter fun x=>snap (baseScale B i) x=u).card:ℝ)≤
      δ^(-ξ)*(baseScale B i/δ)^t:=by
    intro i hi u
    have hSub:P.filter (fun x=>snap (baseScale B i) x=u)⊆descendants B i n U u:=by
      unfold descendants
      rw [cubeParent_id hUg]
      exact Finset.filter_subset_filter _ hP
    calc
      _≤((descendants B i n U u).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
      _≤((cubeParent B n U).card:ℝ)/(cubeParent B i U).card:=by
        by_cases hu:u∈cubeParent B i U
        · exact (descendant_ratio hUg hU hi le_rfl hu).le
        · rw [descendants_eq_empty_of_notparent hi U hu,Finset.card_empty,Nat.cast_zero];positivity
      _≤_:=cubeBranchLog_tail_power hB hUn (hTail i hi)
  exact block_KT_to_literal hB (gridPoint_subset hUg hP) ht (Real.rpow_nonneg (baseScale_pos B n).le _) hBlock

end
end R339.CSWZ
