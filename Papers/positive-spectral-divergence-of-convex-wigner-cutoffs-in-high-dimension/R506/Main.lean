import R506.Assembly
open MeasureTheory Set
noncomputable section
namespace PTZ.R506

/-- R506 Theorem 1.1: genuine signed Wigner integral, normalized Schwartz test
state, arbitrary d ≥ 4, every real radius above the stated threshold. -/
theorem theorem_1_1 : ordinaryTarget := by
  classical
  intro d hd
  let k := 2*d-1
  have hk : k+1=d+d := by dsimp [k]; omega
  let j : Fin k := ⟨0,by dsimp [k]; omega⟩
  refine ⟨rateC d k,2000*((k:ℝ)+1),rateC_pos d k,by have := Nat.cast_nonneg (α:=ℝ) k; linarith,?_⟩
  intro R hR
  have hR1 : 1≤R := by have : (0:ℝ)≤k := Nat.cast_nonneg k; linarith
  obtain ⟨m,u,s,b,hu,h⟩ := chosen_signed_body hk j hR
  let U (p:{p:GIndex k R×GIndex k R // s p.1=true}) := u p.val.1 p.val.2
  have hU (p) : ‖U p‖=1 := hu _ _
  let K:=selectedBody R (hscale R) u s
  have hC : IsCompact K := cutBody_compact R (hscale R) U
  have hV : Convex ℝ K := cutBody_convex R (hscale R) U
  have hs := cutBody_sandwich R (hscale R) (h_parameters hR1).1.le U hU
  have hr : 0 ≤ rateC d k * R^((d:ℝ)-7/2) := by have := rateC_pos d k; positivity
  obtain ⟨f,hf,hl⟩ := recover_psi m b s (E:=K) hC.measure_ne_top hr h
  exact ⟨K,f,hC,hV,hs.1,hs.2,hf,hl.le⟩

/-- R506 Theorem 1.1, strict positive-curvature and real-analytic version. -/
theorem theorem_1_1_analytic : analyticTarget := by
  classical
  intro d hd
  let k := 2*d-1
  have hk : k+1=d+d := by dsimp [k]; omega
  let j : Fin k := ⟨0,by dsimp [k]; omega⟩
  refine ⟨rateC d k,2000*((k:ℝ)+1),rateC_pos d k,by have := Nat.cast_nonneg (α:=ℝ) k; linarith,?_⟩
  intro R hR
  have hR1 : 1≤R := by have : (0:ℝ)≤k := Nat.cast_nonneg k; linarith
  obtain ⟨m,u,s,b,hu,h⟩ := chosen_signed_body hk j hR
  let U (p:{p:GIndex k R×GIndex k R // s p.1=true}) := u p.val.1 p.val.2
  have hU (p) : ‖U p‖=1 := hu _ _
  obtain ⟨E,hc,hv,ha,hi,ho,hl⟩ := analytic_replacement hR1 (h_parameters hR1).1 (h_parameters hR1).2 U hU
    _ (psi_density_cont m b s) h
  have hr : 0 ≤ rateC d k * R^((d:ℝ)-7/2) := by have := rateC_pos d k; positivity
  obtain ⟨f,hf,hw⟩ := recover_psi m b s (E:=E) hc.measure_ne_top hr hl
  exact ⟨E,f,hc,hv,ha,hi,ho,hf,hw.le⟩
end PTZ.R506
