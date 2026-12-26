import R157.ActualMaskApproximation
namespace R157
open Set Filter MeasureTheory Finset Function UnitAddTorus
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d m:ℕ}{A:Aut (d+1)}

lemma integer_torus_character_iterate (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(j:ℕ)(k:ZVec (d+1))(u:Torus (d+1)):
    mFourier k (((torusMatrix M.transpose)^[j]) u)=mFourier ((integerFreq M)^[j] k) u:=by
  induction j generalizing k u with
  |zero=>rfl
  |succ j ih=>
    rw [Function.iterate_succ_apply',torusMatrix_character A M hA,ih,Function.iterate_succ_apply]

/-- Literal finite-positive-detail part of Theorem 5.1: actual Riesz
affine tuple approximants are produced on the exact same closed sum
of detail levels, for each prescribed positive tolerance. -/
theorem actual_finite_positive_detail_Riesz_dense (R:ReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (l:ℕ)(f:Fin m→FreqL2 (d+1))(hf:∀β,FinitePositiveDetail R l (f β)){ε:ℝ}(hε:0<ε):
    ∃g:Fin m→FreqL2 (d+1),ActualRieszMultiwavelet A g∧
      (∀β,FinitePositiveDetail R l (g β))∧∀β,‖g β-f β‖<ε:=by
  let a:=tupleMask (fun β=>referenceChart R (f β))
  let δ:=ε/(2*((l:ℝ)+1))
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨P,hτ,hL,hMe,hE,hUnit⟩:=actual_finite_torus_mask_approx A M hA hexp l a
    (fun j=>tupleMask_memLp _ j) hδ
  have hIter:∀j k u,mFourier k ((P.τ^[j]) u)=mFourier ((integerFreq M)^[j] k) u:=by
    rw [hτ]
    exact integer_torus_character_iterate A M hA
  let g:=physicalMaskGenerator R P
  refine ⟨g,actual_physical_mask_riesz R M hA P hIter hUnit,?_ ,?_⟩
  · intro β
    rw [←hL]
    exact physicalMaskGenerator_finite R P β
  · intro β
    have H:=actual_physical_tuple_mask_budget R f P (by rw [hL];exact hf) hMe β
    rw [hL] at H
    have hTotal:
        ∑j∈Finset.Icc 0 l,eLpNorm (P.b j-a j) 2 (torusVol (d+1))≤ENNReal.ofReal (ε/2):=by
      refine (Finset.sum_le_sum (fun j hj=>(hE j hj).le)).trans_eq ?_
      rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.sub_zero]
      have hR:((l+1:ℕ):ℝ≥0∞)=ENNReal.ofReal ((l:ℝ)+1):=by
        simpa only [Nat.cast_add,Nat.cast_one] using (ENNReal.ofReal_natCast (l+1)).symm
      rw [hR,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold δ
      field_simp <;> ring
    have H':ENNReal.ofReal ‖g β-f β‖<ENNReal.ofReal ε:=
      (H.trans hTotal).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 H'

/-- Genuine all-positive-detail density as stated in Theorem 5.1.
Arbitrary targets are first actually approximated by finite detail
levels and then by the actual invertible torus matrix masks. -/
theorem actual_positive_detail_Riesz_dense (R:ReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (f:Fin m→FreqL2 (d+1))(hf:∀β,PositiveDetail R (f β)){ε:ℝ}(hε:0<ε):
    ∃g:Fin m→FreqL2 (d+1),ActualRieszMultiwavelet A g∧
      (∀β,PositiveDetail R (g β))∧∀β,‖g β-f β‖<ε:=by
  obtain ⟨l,h,hD,hE⟩:=positiveTuple_finite_approx R f hf (ε:=ε/2) (by positivity)
  obtain ⟨g,hR,hG,hC⟩:=actual_finite_positive_detail_Riesz_dense R M hA hexp l h hD (ε:=ε/2) (by positivity)
  refine ⟨g,hR,fun β=>finitePositiveDetail_positive R (hG β),?_⟩
  intro β
  have H:‖g β-f β‖≤‖g β-h β‖+‖h β-f β‖:=by
    simpa only [sub_add_sub_cancel] using norm_add_le (g β-h β) (h β-f β)
  linarith [hC β,hE β,H]
end
end R157
