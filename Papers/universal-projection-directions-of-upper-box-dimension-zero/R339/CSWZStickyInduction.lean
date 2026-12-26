import R339.CSWZStickyImprove
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma stickyAverage_mono {k m:ℕ}{γ t σ τ:ℝ}(h:σ ≤ τ)(H:StickyAverage k m γ t σ):StickyAverage k m γ t τ:=by
  obtain ⟨e,he,J,hJ⟩:=H
  refine ⟨e,he,J,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  have H:=hJ j hj P μ hBox hReg center cells F ν hF hν hMass hCenter hCells hCell hSpread
  refine (Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (finiteMass_mono ?_ ?_) (hν i hi)).trans H
  · intro p hp
    obtain ⟨hp,hp'⟩:=highFiberSet_mem.mp hp
    exact highFiberSet_mem.mpr ⟨hp,(Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [h])).trans hp'⟩
  · intro p hp
    exact hReg.1 p (highFiberSet_mem.mp hp).1

/-- Actual finite weighted sticky projection theorem. All regularity
is the finite two-parameter cover/mass condition, with a genuine
rank-one direction law. No regularity or projection conclusion is
used as an additional hypothesis. -/
theorem actual_sticky_projection {k m:ℕ}(hk:0 < k)(hm:0 < m)(t γ τ:ℝ)
    (ht:0 ≤ t)(hγ:0 < γ)(hγ1:γ ≤ 1)(hτ:0 < τ)(hGap:t-(k:ℝ) < τ):
    StickyAverage k m γ t τ:=by
  by_cases hτm:τ ≤ m
  swap
  · exact stickyAverage_above_dimension γ t τ (lt_of_not_ge hτm)
  let u:=min ((k:ℝ)/4) ((τ-(t-k))/8)
  have hu:0 < u:=lt_min (by positivity) (by linarith)
  have huK:u ≤ (k:ℝ)/4:=min_le_left _ _
  have huGap:u ≤ (τ-(t-k))/8:=min_le_right _ _
  let α:=(k:ℝ)-u
  have hα:0 ≤ α:=by unfold α;linarith only [huK,Nat.cast_nonneg (α:=ℝ) k]
  have hαk:α < k:=by unfold α;linarith
  obtain ⟨χ,hχ,J0,hABC⟩:=weighted_ABC_at_exists (E:=EuclideanSpace ℝ (Fin k)) (by simp) hk hm
    (EuclideanSpace.basisFun (Fin k) ℝ) α τ γ hα hαk hτ hτm hγ hγ1
  let ζ:=min u χ/100
  let η:=min (χ/(100*((m:ℝ)+1))) (1/4)
  have hζ:0 < ζ:=div_pos (lt_min hu hχ) (by norm_num)
  have hζu:ζ ≤ u/100:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hζχ:ζ ≤ χ/100:=div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hη:0 < η:=lt_min (div_pos hχ (by positivity)) (by norm_num)
  have hη1:η < 1/2:=(min_le_right _ _).trans_lt (by norm_num)
  have hηM:η*(m:ℝ) ≤ χ/100:=by
    have H:(η:ℝ) ≤ χ/(100*((m:ℝ)+1)):=min_le_left _ _
    have H1:η*(100*((m:ℝ)+1))≤χ:=(le_div_iff₀ (by positivity)).mp H
    nlinarith only [H1,hη]
  have hBud:∀σ:ℝ,τ ≤ σ → ∀b:ℝ,0 < b → b ≤ ζ/100 →
      t-σ+2*ζ+2*b < α∧ζ+11*b+η*(m:ℝ) < χ/2∧ζ+20*b < χ/2∧2*ζ+13*b < χ/2:=by
    intro σ hσ b hb hB
    exact ⟨by unfold α;linarith only [hB,hσ,huGap,hζu,hu],by linarith only [hζχ,hB,hηM,hχ],
      by linarith only [hζχ,hB,hχ],by linarith only [hζχ,hB,hχ]⟩
  have hStep:∀σ:ℝ,τ ≤ σ → σ ≤ m → (σ=(m:ℝ) ∨ StickyAverage k m γ t σ) → StickyAverage k m γ t (σ-ζ):=by
    intro σ hσ hσm H
    have hσ0:=hτ.le.trans hσ
    have hABC':∀l≥J0,WeightedABCAt k m l α σ γ χ:=fun l hl=>weightedABC_mono_parameters le_rfl hτ.le hσ le_rfl hχ (hABC l hl)
    obtain hEq|⟨e,he,J,hJ⟩:=H
    · subst σ
      let b:=ζ/100
      have hb:0 < b:=by positivity
      obtain ⟨hA,hY,hD,hG⟩:=hBud m hσ b hb le_rfl
      exact actual_sticky_improve ht hσ0 hσm hη hη1 hb hζ hα hχ hA hY hD hG J0 hABC' 0
        (fun j _=>sticky_local_endpoint_small k m hm γ t η b j)
    · let b:=min (ζ/100) (η*e/100)
      have hb:0 < b:=lt_min (by positivity) (by positivity)
      have hb1:b ≤ ζ/100:=min_le_left _ _
      have hb2:b ≤ η*e/100:=min_le_right _ _
      obtain ⟨hA,hY,hD,hG⟩:=hBud σ hσ b hb hb1
      obtain ⟨J1,hLocal⟩:=sticky_local_from_previous ht hσ0 hσm hη hb he (by linarith only [hb2,hb]) J hJ
      exact actual_sticky_improve ht hσ0 hσm hη hη1 hb hζ hα hχ hA hY hD hG J0 hABC' J1 hLocal
  have hInd:∀n:ℕ,StickyAverage k m γ t τ ∨ StickyAverage k m γ t ((m:ℝ)-((n:ℝ)+1)*ζ):=by
    intro n
    induction n with
    | zero =>
      right
      simpa using hStep (m:ℝ) hτm le_rfl (Or.inl rfl)
    | succ n ih =>
      obtain hDone|hOld:=ih
      · exact Or.inl hDone
      · by_cases hStop:(m:ℝ)-((n:ℝ)+1)*ζ ≤ τ
        · exact Or.inl (stickyAverage_mono hStop hOld)
        · right
          have hOldm:(m:ℝ)-((n:ℝ)+1)*ζ ≤ m:=by nlinarith only [hζ,Nat.cast_nonneg (α:=ℝ) n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hζ.le]
          have H:=hStep ((m:ℝ)-((n:ℝ)+1)*ζ) (le_of_lt (lt_of_not_ge hStop)) hOldm (Or.inr hOld)
          convert H using 1
          push_cast
          ring
  obtain ⟨n,hn⟩:=exists_nat_gt (((m:ℝ)-τ)/ζ)
  obtain H|H:=hInd n
  · exact H
  · apply stickyAverage_mono ?_ H
    have HH:= (div_lt_iff₀ hζ).mp hn
    linarith only [HH,hζ]

end
end R339.CSWZ
