import R366.ZakWeight
namespace R366
open Set Filter Complex
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1500000

def gaussianZakC (C γ z:ℂ):ℂ:=gaussianZak C γ z.re z.im

theorem gaussianZakC_comparable {C γ:ℂ} (hC:C≠0) (hγ:0<γ.re):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ z∈zakSquare,
      a*‖z-zakStar‖≤‖gaussianZakC C γ z‖ ∧ ‖gaussianZakC C γ z‖≤b*‖z-zakStar‖ := by
  have hτ:0<(I*γ).im:=by simpa using hγ
  obtain ⟨a,b,ha,hb,h⟩:=theta_zak_comparable hτ
  let Q(z:ℂ):ℂ := C*Complex.exp (-Real.pi*γ*(z.re:ℂ)^2)
  have hcont:Continuous Q:=by unfold Q;fun_prop
  have h0:∀ z∈zakSquare,Q z≠0:=fun z _=>mul_ne_zero hC (Complex.exp_ne_zero _)
  obtain ⟨B,hB⟩:=zakSquare_compact.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨A,hA⟩:=zakSquare_compact.exists_bound_of_continuousOn (hcont.continuousOn.inv₀ h0)
  let D:=1+max A 0
  have hD:0<D:=by dsimp[D];positivity
  refine ⟨a/D,b*(1+max B 0),div_pos ha hD,by positivity,?_⟩
  intro z hz
  have H:=h z hz
  have hEq:gaussianZakC C γ z=Q z*theta (I*γ) (zakW (I*γ) z):=rfl
  have hInv:‖(Q z)⁻¹‖≤D:=(hA z hz).trans (by dsimp[D];linarith [le_max_left A 0])
  rw [norm_inv] at hInv
  have hQ:0<‖Q z‖:=norm_pos_iff.mpr (h0 z hz)
  have hLower:1≤D*‖Q z‖:=by
    have H':=mul_le_mul_of_nonneg_right hInv hQ.le
    rw [inv_mul_cancel₀ (ne_of_gt hQ)] at H'
    exact H'
  rw [hEq,norm_mul]
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hD).mpr
    calc
      _≤‖theta (I*γ) (zakW (I*γ) z)‖:=H.1
      _≤‖theta (I*γ) (zakW (I*γ) z)‖*(D*‖Q z‖):=le_mul_of_one_le_right (norm_nonneg _) hLower
      _=_:=by ring
  · calc
      _≤(1+max B 0)*(b*‖z-zakStar‖):=
        mul_le_mul ((hB z hz).trans (by linarith [le_max_left B 0])) H.2 (norm_nonneg _) (by positivity)
      _=_:=by ring

end
end R366
