import R210.ActualHalfspaceProposition
import R210.ActualSpectrumConvolution
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

def centeredHalfspace (θ:ℝ) (c:Plane):Symbol:=⟨fun ξ=>halfspaceSymbol θ (ξ-c),
  (halfspaceSymbol θ).meas.comp (by fun_prop),by
    obtain ⟨B,hB⟩:=(halfspaceSymbol θ).bounded;exact ⟨B,fun ξ=>hB (ξ-c)⟩⟩

lemma squareEnergy_translate {ι:Type*} [Fintype ι] (X:ι→Spectrum) (c:ι→Plane):
    squareEnergy (fun j=>((X j).translate (c j)).inverse)=squareEnergy (fun j=>(X j).inverse):=by
  unfold squareEnergy squareProfile
  simp_rw [Spectrum.inverse_translate_norm]

/-- Proposition 3.1 for arbitrary actual centers, via exact unit-modulus
modulation of Fourier spectra. No shared center restriction remains. -/
theorem actual_centered_halfspace_square (r C1:ℝ) (hC1:0≤C1):
    ∃ C:ℝ,0 < C∧∀ (lam mu:ℝ),0 < lam→0 < mu→∀ (θ:ℕ→ℝ),Monotone θ→
    (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (c:Fin (M+1)→Plane) (X A:Fin (M+1)→Spectrum),
    (∀ (j:Fin (M+1)) ξ,ξ-c j∉rectangle lam mu (θ j) r→A j ξ=0)→
    (∀ j z,‖(A j).inverse z‖≤C1*kernelP lam mu (θ j) z)→
    squareEnergy (fun j=>(((X j).apply (A j).symbol).apply (centeredHalfspace (θ j) (c j))).inverse)≤
      C*(Real.log (2+(M:ℝ)))^2*squareEnergy (fun j=>(X j).inverse):=by
  obtain ⟨C,hC,H⟩:=actual_halfspace_square_spectral r C1 hC1
  refine ⟨C,hC,?_⟩
  intro lam mu hlam hmu θ hm hθ M c X A hA hK
  let Y:=fun j=> (X j).translate (-c j)
  let B:=fun j=> (A j).translate (-c j)
  have hB:∀ j,(B j).on (rectangle lam mu (θ j) r):=by
    intro j ξ hξ
    change A j (ξ- -c j)=0
    apply hA j
    simpa using hξ
  have hB' :∀ j z,‖(B j).inverse z‖≤C1*kernelP lam mu (θ j) z:=by
    intro j z;exact (le_of_eq (Spectrum.inverse_translate_norm (A j) (-c j) z)).trans (hK j z)
  have H1:=H lam mu hlam hmu θ hm hθ M Y B hB hB'
  let G:=fun j=>((X j).apply (A j).symbol).apply (centeredHalfspace (θ j) (c j))
  have hE:∀ j, (((Y j).apply (B j).symbol).apply (halfspaceSymbol (θ j))).fn =
      ((G j).translate (-c j)).fn:=by
    intro j;funext ξ
    change halfspaceSymbol (θ j) ξ*(A j (ξ- -c j)*X j (ξ- -c j))=
      halfspaceSymbol (θ j) (ξ- -c j-c j)*(A j (ξ- -c j)*X j (ξ- -c j))
    rw [sub_neg_eq_add,add_sub_cancel_right]
  have he:(fun j=>(((Y j).apply (B j).symbol).apply (halfspaceSymbol (θ j))).inverse)=
      (fun j=>((G j).translate (-c j)).inverse):=by
    funext j;exact Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>congrFun (hE j) ξ)
  rw [he,squareEnergy_translate] at H1
  change squareEnergy (fun j=>(G j).inverse)≤_
  exact H1.trans_eq (by unfold Y;rw [squareEnergy_translate])

end
end R210.Actual
