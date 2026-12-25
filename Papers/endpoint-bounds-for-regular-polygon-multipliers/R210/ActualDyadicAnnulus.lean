import R210.ActualDyadicPairs
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 3000000

lemma fine_nonzero_valid (s:Spectrum) {j:ℕ} (m:ScaleLabel j) (i:FineLabel j) (x:Plane)
    (hx:fineSpectrum s m i x≠0):
    fineValid m i∧s x≠0∧x 0∈gridCell (fineH m) (fineIndex m i):=by
  have hv:fineValid m i:=by
    by_contra h
    apply hx
    simp [fineSpectrum,h,zeroSpectrum]
  have hf:s x≠0:=by
    intro hh
    apply hx
    simp [fineSpectrum,hv,Spectrum.apply,hh]
  have hc:x 0∈gridCell (fineH m) (fineIndex m i):=by
    by_contra h
    apply hx
    unfold fineSpectrum
    rw [if_pos hv]
    change gridSymbol (fineH m) (fineIndex m i) x*s x=0
    rw [grid_symbol_value,if_neg h,zero_mul]
  exact ⟨hv,hf,hc⟩

/-- The genuine fourth-power annular geometric refinement estimate.
Coarse and fine spectra are now concrete dyadic sharp interval projections,
and the pair grouping/count are the actual arc geometry. -/
theorem actual_dyadic_annular_receiver (C:ℝ) (hC:0≤C):
    ∃ A:ℝ,0≤A∧∀ (j:ℕ) (s:Spectrum)
    (hs:∀ ξ,s ξ≠0→(ξ 0)^2<1∧|ξ 1-R210.upperArc (ξ 0)|≤C*(coarseH j)^2),
    (∫ x,‖s.inverse x‖^4)≤A*(∑ m:ScaleLabel j,∑ k:CoarseLabel j,
      ∫ x,(blockMass (blockIndex m) (fun i=>‖(fineSpectrum s m i).inverse x‖^2) k)^2):=by
  obtain ⟨L0,hL0⟩:=pow_unbounded_of_one_lt (64*(1+C)) (show (1:ℝ)<2 by norm_num)
  let L:=L0+2
  have hL:2≤L:=by unfold L;omega
  have hLC:64*(1+C)≤dyadicD L^2:=by
    have h1:(2:ℝ)^L0≤2^L:=pow_le_pow_right₀ (by norm_num) (by unfold L;omega)
    have h2:1≤dyadicD L:=dyadicD_one L
    have h3:0<dyadicD L:=dyadicD_pos L
    unfold dyadicD at *
    have H:=mul_nonneg h3.le (sub_nonneg.mpr h2)
    nlinarith
  let R:ℝ:=(2*(L:ℝ)+1)*(2*(1+2*(1+16*C+2*Real.sqrt (4*C)))^2)
  have hR:0≤R:=by unfold R;positivity
  refine ⟨R*7,by positivity,?_⟩
  intro j s hs
  let cell:ScaleLabel j→FineLabel j→Set Plane:=fun m i=>Function.support (fineSpectrum s m i).fn
  let r:ScaleLabel j→FineLabel j→ℝ:=fun m i=>gridLeft (fineH m) (fineIndex m i)+fineH m/2
  let good:ScaleLabel j→FineLabel j→FineLabel j→Prop:=fun m i k=>pairClass i.1 k.1=m
  have hCell:∀ m i x,x∈cell m i→(x 0)^2<1∧|x 1-R210.upperArc (x 0)|≤C*(coarseH j)^2∧|r m i-x 0|≤dyadicH (coarseH j) m.val:=by
    intro m i x hx
    obtain ⟨hv,hf,hg⟩:=fine_nonzero_valid s m i x hx
    have H:=hs x hf
    refine ⟨H.1,H.2,?_⟩
    have hh:fineH m>0:=fineH_pos m
    rw [←fineH_eq]
    change gridLeft (fineH m) (fineIndex m i)<x 0∧x 0≤gridRight (fineH m) (fineIndex m i) at hg
    unfold r gridLeft gridRight at *
    exact abs_le.mpr ⟨by linarith [hg.1,hg.2],by linarith [hg.1,hg.2]⟩
  have hSep:∀ m i k,i≠k→(cell m i).Nonempty→(cell m k).Nonempty→dyadicH (coarseH j) m.val≤|r m i-r m k|:=by
    intro m i k hne ⟨x,hx⟩ ⟨y,hy⟩
    have H1: fineValid m i:=(fine_nonzero_valid s m i x hx).1
    have H2: fineValid m k:=(fine_nonzero_valid s m k y hy).1
    have hh:fineH m>0:=fineH_pos m
    have hidx:fineIndex m i≠fineIndex m k:=fun H=>hne (fine_index_inj m i k H1 H2 H)
    rw [←fineH_eq]
    unfold r gridLeft
    rcases lt_or_gt_of_ne hidx with H|H
    · have HC:(fineIndex m i:ℝ)+1≤fineIndex m k:=by exact_mod_cast H
      rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le])]
      nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le]
    · have HC:(fineIndex m k:ℝ)+1≤fineIndex m i:=by exact_mod_cast H
      rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le])]
      nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le]
  have hUp:∀ m i k x y,good m i k→x∈cell m i→y∈cell m k→|x 0-y 0|≤4*dyadicD m*coarseH j:=by
    intro m i k x y hg hx hy
    obtain ⟨h1,h2,h3⟩:=fine_nonzero_valid s m i x hx
    obtain ⟨h4,h5,h6⟩:=fine_nonzero_valid s m k y hy
    exact (dyadic_pair_separation h1 h4 hg h3 h6).1
  have hLow:∀ m i k x y,good m i k→x∈cell m i→y∈cell m k→(2 ≤ m.val)→dyadicD m*coarseH j/2≤|x 0-y 0|:=by
    intro m i k x y hg hx hy
    obtain ⟨h1,h2,h3⟩:=fine_nonzero_valid s m i x hx
    obtain ⟨h4,h5,h6⟩:=fine_nonzero_valid s m k y hy
    exact (dyadic_pair_separation h1 h4 hg h3 h6).2
  have hS:∀ ξ,((univ.filter fun p:ScaleLabel j×(FineLabel j×FineLabel j)=>classProduct (fun _ i=>i.1) pairClass (fineSpectrum s) p.1 p.2 ξ≠0).card:ℝ)≤R:=by
    intro ξ
    have H:=multiscale_all_count (j+2) (coarseH_pos j) hC L hL hLC cell r good hCell hSep hLow hUp ξ
    refine le_trans ?_ H
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    have H1:classProduct (fun _ i=>i.1) pairClass (fineSpectrum s) p.1 p.2 ξ≠0:=(mem_filter.mp hp).2
    have hg:good p.1 p.2.1 p.2.2:=by
      by_contra h;apply H1;unfold classProduct;rw [if_neg h];rfl
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨hg,?_⟩
    by_contra h
    apply H1
    unfold classProduct
    rw [if_pos hg]
    exact Spectrum.product_support (fun _ h=>not_ne_iff.mp h) (fun _ h=>not_ne_iff.mp h) ξ h
  have hSupp:∀ ξ,s ξ≠0→ -1<ξ 0∧ξ 0≤1:=by intro ξ h;constructor <;> nlinarith [(hs ξ h).1]
  have H:=actual_annular_receiver (I:=FineLabel j) (K:=CoarseLabel j) (M:=ScaleLabel j) (G:=CoarseLabel j) (fun _ i=>i.1) pairClass blockIndex blockNear blockNear_sym hR (by norm_num)
    blockNear_card (coarseSpectrum s j) (fineSpectrum s) (fun m k x=>by
      convert fine_spectrum_refines s hSupp m k x using 2
      ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and]) hS
    (fun m i k h=>pair_block_near h)
  have hSum:∀ x,∑ k,(coarseSpectrum s j k).inverse x=s.inverse x:=fun x=>by
    rw [←sumSpectrum_inverse,coarse_spectrum_sum s j hSupp]
  simp_rw [hSum] at H
  have hd:(fun a b:CoarseLabel j=>Classical.propDecidable (a=b))=inferInstanceAs (DecidableEq (CoarseLabel j)):=Subsingleton.elim _ _
  rw [hd] at H
  exact H

end
end R210.Actual
