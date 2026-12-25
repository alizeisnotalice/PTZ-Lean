import R210.ActualSpectrumDensity
import R210.ActualVectorNorm
import R210.ActualSpectrumL2L4
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

def cutSymbolSpectrum (a:Spectrum) (θ:ℝ) (c:Plane):Spectrum:=a.apply (centeredHalfspace θ c)

lemma cutSymbol_apply_eq (a x:Spectrum) (θ:ℝ) (c:Plane):
    (x.apply (cutSymbolSpectrum a θ c).symbol).inverse=((x.apply a.symbol).apply (centeredHalfspace θ c)).inverse:=by
  apply Spectrum.inverse_eq_ae _ _
  apply Eventually.of_forall
  intro ξ
  change (centeredHalfspace θ c ξ*a ξ)*x ξ=centeredHalfspace θ c ξ*(a ξ*x ξ)
  ring

/-- The true centered square estimate of Proposition 3.1 on all common
physical L²∩L⁴ input functions. The simultaneous Schwartz approximation
is genuine in both norms; no frequency support restriction is made on X. -/
theorem actual_halfspace_square_common_domain (r C1:ℝ) (hC1:0≤C1):
    ∃ C : ℝ, 0 < C ∧ ∀ (lam mu : ℝ), 0 < lam → 0 < mu → ∀ (θ : ℕ → ℝ), Monotone θ →
      (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (c:Fin (M+1)→Plane) (A:Fin (M+1)→Spectrum),
      (∀ (j:Fin (M+1)) ξ,ξ-c j∉rectangle lam mu (θ j) r→A j ξ=0)→
      (∀ j z,‖(A j).inverse z‖≤C1*kernelP lam mu (θ j) z)→
      ∀ X:Fin (M+1)→L2,(∀ j,MemLp (X j) 4 volume)→
      squareEnergy (fun j=>⇑(T (cutSymbolSpectrum (A j) (θ j) (c j)).symbol (X j)))≤
      C*(Real.log (2+(M:ℝ)))^2*squareEnergy (fun j=>⇑(X j)):=by
  obtain ⟨C,hC,HC⟩:=actual_centered_halfspace_square r C1 hC1
  refine ⟨C,hC,?_⟩
  intro lam mu hlam hmu θ hm hθ M c A hA hK X hX
  let S:=fun j:Fin (M+1)=>cutSymbolSpectrum (A j) (θ j) (c j)
  have Hseq:∀ j,∃ s:ℕ→Spectrum,Tendsto (fun n=>(s n).l2) atTop (𝓝 (X j))∧
    Tendsto (fun n=>eLpNorm ((s n).inverse-⇑(X j)) 4 volume) atTop (𝓝 0):=fun j=>mixedSpectrum_sequence (X j) (hX j)
  choose x hx2 hx4 using Hseq
  let xN:=fun n j=>(x j n).inverse
  let yN:=fun n j=>((x j n).apply (S j).symbol).inverse
  let Y:=fun j=>T (S j).symbol (X j)
  have HXN:=squareEnergy_tendsto xN (fun j=>⇑(X j)) (fun n j=>(x j n).inverse_mem4) hX hx4
  have hy:∀ j,Tendsto (fun n=>eLpNorm (yN n j-⇑(Y j)) 4 volume) atTop (𝓝 0):=by
    intro j
    have HH:=spectrum_T_L2L4_tendsto (S j) (fun n=>(x j n).l2) (X j) (hx2 j)
    have hE:∀ n,yN n j=ᵐ[volume] T (S j).symbol (x j n).l2:=by
      intro n;rw [Spectrum.T_eq]
      exact ((x j n).apply (S j).symbol).inverse_ae
    have hEq:∀ n,eLpNorm (yN n j-⇑(Y j)) 4 volume=
      eLpNorm (⇑(T (S j).symbol (x j n).l2)-⇑(Y j)) 4 volume:=fun n=>eLpNorm_congr_ae ((hE n).sub EventuallyEq.rfl)
    simp_rw [hEq]
    exact HH
  have HYN:=squareEnergy_tendsto yN (fun j=>⇑(Y j)) (fun n j=>((x j n).apply (S j).symbol).inverse_mem4)
    (fun j=>spectrum_T_mem4 (S j) (X j)) hy
  have Hn:∀ n,squareEnergy (yN n)≤C*(Real.log (2+(M:ℝ)))^2*squareEnergy (xN n):=by
    intro n
    have HH:=HC lam mu hlam hmu θ hm hθ M c (fun j=>x j n) A hA hK
    have he:yN n=(fun j=>(((x j n).apply (A j).symbol).apply (centeredHalfspace (θ j) (c j))).inverse):=by
      funext j
      exact cutSymbol_apply_eq (A j) (x j n) (θ j) (c j)
    rw [he]
    exact HH
  exact le_of_tendsto_of_tendsto' HYN (tendsto_const_nhds.mul HXN) Hn

end
end R210.Actual
