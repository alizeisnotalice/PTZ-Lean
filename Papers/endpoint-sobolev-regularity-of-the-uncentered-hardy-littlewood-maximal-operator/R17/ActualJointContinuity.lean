import R17.JointContinuityBridge
import R17.JointGradientConcentrationFinal
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Literal Lebesgue L^q norm in moment form. For q>0 this equals
(eLpNorm f (ofReal q) volume).toReal for integrable q-th powers. -/
def actualLqNorm (q:ℝ)(f:X d→ℝ):ℝ:=(qMoment q f).toReal^(1/q)

theorem actual_joint_W11_compact_apertures (hd:2≤d){a A:ℝ}(ha:0<a)(hA:a≤A)
    {u:X d→ℝ}{F H:X d→X d}(hu:Integrable u volume)(hF:WeakGradient u F)
    {α:ℝ}(haα:a≤α)(hαA:α≤A)(αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤A)(hαT:Tendsto αs atTop (𝓝 α))
    (us:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)(hus:∀n,Integrable (us n) volume)
    (hFs:∀n,WeakGradient (us n) (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α (fun y=>|u y|)) volume)
    (hH:WeakGradient (actualMaxReal α (fun y=>|u y|)) H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (fun y=>|us n y|)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (fun y=>|us n y|)) (Hs n))
    (huT:Tendsto (fun n=>∫y,|us n y-u y|) atTop (𝓝 0))
    (hFT:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    Tendsto (fun n=>actualLqNorm (bvSobolevExponent d) (fun x=>
      actualMaxReal (αs n) (fun y=>|us n y|) x-actualMaxReal α (fun y=>|u y|) x)+
      ∫x,‖Hs n x-H x‖) atTop (𝓝 0):=by
  have hGrad:=actual_joint_signed_gradient_limit hd ha hA (fun P=>P.actual_gradient_L1 hd ha hA)
    hu hF haα hαA αs hαs hαT us Fs Hs hus hFs hUloc hH hUsloc hHs huT hFT
  obtain ⟨G,hGAC,hG⟩:=actual_W11_input_polar F hF.1 hF.2
  choose D hDAC hD using (fun n=>actual_W11_input_polar (fun x=>Fs n x-F x) ((hFs n).sub (hus n).locallyIntegrable hu.locallyIntegrable hF).1
    ((hFs n).sub (hus n).locallyIntegrable hu.locallyIntegrable hF).2)
  have hDT:Tendsto (fun n=>(D n).mass univ) atTop (𝓝 0):=by
    have hF':Tendsto (fun n=>ENNReal.ofReal (∫x,‖Fs n x-F x‖)) atTop (𝓝 0):=by
      simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hFT
    have hE(n:ℕ):(D n).mass univ=ENNReal.ofReal (∫x,‖Fs n x-F x‖):=by
      rw [←hD n,ENNReal.ofReal_toReal (D n).finite.ne]
    simpa only [←hE] using hF'
  have hValue:=joint_value_BV hd ha haα hαA αs hαs hαT u us hu G hus D hDT
  let p:=bvSobolevExponent d
  have hp:0<p:=lt_trans zero_lt_one (bvSobolevExponent_gt_one hd)
  have hReal:Tendsto (fun n=>(qMoment p (fun x=>actualMaxReal (αs n) (fun y=>|us n y|) x-
      actualMaxReal α (fun y=>|u y|) x)).toReal) atTop (𝓝 0):=by
    simpa only [ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hValue
  have hQ:Tendsto (fun n=>actualLqNorm p (fun x=>actualMaxReal (αs n) (fun y=>|us n y|) x-
      actualMaxReal α (fun y=>|u y|) x)) atTop (𝓝 0):=by
    unfold actualLqNorm
    have HT:=hReal.rpow_const (p:=1/p) (Or.inr (one_div_nonneg.mpr hp.le))
    rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at HT
    exact HT
  simpa only [zero_add] using hQ.add hGrad

/-- Original Theorem 1.2 with arbitrary positive aperture sequence, no
global bound assumed: convergence to a positive limit supplies an
eventual compact range, and altering only that finite prefix preserves
the exact conclusion. -/
theorem actual_joint_W11 (hd:2≤d)
    {u:X d→ℝ}{F H:X d→X d}(hu:Integrable u volume)(hF:WeakGradient u F)
    {α:ℝ}(hα:0<α)(αs:ℕ→ℝ)(hαs:∀n,0<αs n)(hαT:Tendsto αs atTop (𝓝 α))
    (us:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)(hus:∀n,Integrable (us n) volume)
    (hFs:∀n,WeakGradient (us n) (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α (fun y=>|u y|)) volume)
    (hH:WeakGradient (actualMaxReal α (fun y=>|u y|)) H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (fun y=>|us n y|)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (fun y=>|us n y|)) (Hs n))
    (huT:Tendsto (fun n=>∫y,|us n y-u y|) atTop (𝓝 0))
    (hFT:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    Tendsto (fun n=>actualLqNorm (bvSobolevExponent d) (fun x=>
      actualMaxReal (αs n) (fun y=>|us n y|) x-actualMaxReal α (fun y=>|u y|) x)+
      ∫x,‖Hs n x-H x‖) atTop (𝓝 0):=by
  let a:=α/2
  let A:=2*α
  have ha:0<a:=half_pos hα
  have haα:a≤α:=by dsimp [a];linarith
  have hαA:α≤A:=by dsimp [A];linarith
  let P:ℕ→Prop:=fun n=>a≤αs n∧αs n≤A
  have hP:∀ᶠ n in atTop,P n:=hαT.eventually (Icc_mem_nhds (by dsimp [a];linarith) (by dsimp [A];linarith))
  let β:=fun n=>if P n then αs n else α
  let vs:=fun n=>if P n then us n else u
  let Vs:=fun n=>if P n then Fs n else F
  let Ws:=fun n=>if P n then Hs n else H
  have hβ:∀n,a≤β n∧β n≤A:=by intro n;unfold β;split_ifs with h;exact h;exact ⟨haα,hαA⟩
  have hβT:Tendsto β atTop (𝓝 α):=hαT.congr' (hP.mono fun n hn=>by simp [β,hn])
  have hvs:∀n,Integrable (vs n) volume:=by intro n;unfold vs;split_ifs;exact hus n;exact hu
  have hVs:∀n,WeakGradient (vs n) (Vs n):=by intro n;unfold vs Vs;split_ifs;exact hFs n;exact hF
  have hWloc:∀n,LocallyIntegrable (actualMaxReal (β n) (fun y=>|vs n y|)) volume:=by
    intro n;unfold β vs;split_ifs;exact hUsloc n;exact hUloc
  have hWs:∀n,WeakGradient (actualMaxReal (β n) (fun y=>|vs n y|)) (Ws n):=by
    intro n;unfold β vs Ws;split_ifs;exact hHs n;exact hH
  have hvT:Tendsto (fun n=>∫y,|vs n y-u y|) atTop (𝓝 0):=huT.congr' (hP.mono fun n hn=>by simp [vs,hn])
  have hVT:Tendsto (fun n=>∫y,‖Vs n y-F y‖) atTop (𝓝 0):=hFT.congr' (hP.mono fun n hn=>by simp [Vs,hn])
  have h:=actual_joint_W11_compact_apertures hd ha (haα.trans hαA) hu hF haα hαA β hβ hβT
    vs Vs Ws hvs hVs hUloc hH hWloc hWs hvT hVT
  exact h.congr' (hP.mono fun n hn=>by simp [β,vs,Ws,hn])

end
end R17
