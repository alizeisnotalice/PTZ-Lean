import R17.ActualValueNormFinite
import R17.GeneralFullBVTheorem
import R17.GeneralSourceDensity
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000

/-- The actual Theorem 1.2 in existence form: no output gradient,
regularity, or convergence premise is imported from the user. All output
gradients are constructed by the proved Theorem 1.1. -/
theorem original_theorem_1_2 (n:ℕ)(hd:2≤n+1)
    (u:X (n+1)→ℝ)(F:X (n+1)→X (n+1))(hu:Integrable u volume)(hF:WeakGradient u F)
    (α:ℝ)(hα:0<α)(αs:ℕ→ℝ)(hαs:∀j,0<αs j)(hαT:Tendsto αs atTop (𝓝 α))
    (us:ℕ→X (n+1)→ℝ)(Fs:ℕ→X (n+1)→X (n+1))
    (hus:∀j,Integrable (us j) volume)(hFs:∀j,WeakGradient (us j) (Fs j))
    (huT:Tendsto (fun j=>∫y,|us j y-u y|) atTop (𝓝 0))
    (hFT:Tendsto (fun j=>∫y,‖Fs j y-F y‖) atTop (𝓝 0)):
    let U:=actualMaxReal α (fun y=>|u y|)
    let Uj:=fun j=>actualMaxReal (αs j) (fun y=>|us j y|)
    LocallyIntegrable U volume ∧ (∀j,LocallyIntegrable (Uj j) volume) ∧
    ∃ H:X (n+1)→X (n+1),∃ Hj:ℕ→X (n+1)→X (n+1),
      WeakGradient U H ∧ (∀j,WeakGradient (Uj j) (Hj j)) ∧
      (∀j,qMoment (bvSobolevExponent (n+1)) (fun x=>Uj j x-U x)<⊤) ∧
      Tendsto (fun j=>actualLqNorm (bvSobolevExponent (n+1)) (fun x=>Uj j x-U x)+
        ∫x,‖Hj j x-H x‖) atTop (𝓝 0):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  have hn:1≤n:=by omega
  have hP(β:ℝ)(hβ:0<β)(v:X (n+1)→ℝ)(hv:Integrable v volume)
      (V:X (n+1)→X (n+1))(hV:WeakGradient v V):
      LocallyIntegrable (actualMaxReal β (fun y=>|v y|)) volume ∧
      ∃ W:X (n+1)→X (n+1),WeakGradient (actualMaxReal β (fun y=>|v y|)) W:=by
    obtain ⟨C,hC,H⟩:=actual_ball_W11_endpoint n hn β β hβ le_rfl
    obtain ⟨hl,W,hWi,_,hW⟩:=H β le_rfl le_rfl v hv V hV.1 hV.2
    exact ⟨hl,W,hWi,hW⟩
  obtain ⟨hl,H,hH⟩:=hP α hα u hu F hF
  have hPj(j:ℕ):LocallyIntegrable (actualMaxReal (αs j) (fun y=>|us j y|)) volume ∧
      ∃W:X (n+1)→X (n+1),WeakGradient (actualMaxReal (αs j) (fun y=>|us j y|)) W:=
    hP (αs j) (hαs j) (us j) (hus j) (Fs j) (hFs j)
  choose Hj hHj using (fun j=>(hPj j).2)
  exact ⟨hl,fun j=>(hPj j).1,H,Hj,hH,hHj,
    fun j=>actual_W11_max_difference_finite hd (hus j) hu (hFs j) hF (hαs j).le hα.le,
    actual_joint_W11 hd hu hF hα αs hαs hαT us Fs Hj hus hFs hl hH (fun j=>(hPj j).1) hHj huT hFT⟩

end
end R17
