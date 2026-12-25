import R506.Rate
import R506.Truncate
import R506.AnalyticReplacement
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace PTZ.R506
variable {d k:ℕ}
local notation "V" => Phase d

theorem h_parameters {R:ℝ} (hR:1≤R) : 0 < hscale R ∧ 4*hscale R ≤ R := by
  have hRp:0<R := by linarith
  have he : hscale R = 1/(10000*R^3) := by
    unfold hscale; rw [show (-3:ℤ) = -(↑(3:ℕ):ℤ) by decide,zpow_neg,zpow_natCast]; field_simp
  rw [he]; constructor
  · positivity
  · rw [show 4*(1/(10000*R^3))=4/(10000*R^3) by ring,div_le_iff₀ (by positivity)]
    have t : 1≤R^3 := one_le_pow₀ hR
    nlinarith [mul_le_mul_of_nonneg_right hR (by positivity : 0≤R^3)]

private theorem psi_smooth {ι:Type*} [Fintype ι] [DecidableEq ι] (m:ι→V) (b:ℝ) (s:Signs ι) :
    ContDiff ℝ ∞ (psi m b s) := by
  apply ContDiff.sum; intro i _; exact contDiff_const.mul (packet_smooth _ _)

theorem psi_density_cont {ι:Type*} [Fintype ι] [DecidableEq ι] (m:ι→V) (b:ℝ) (s:Signs ι) :
    Continuous (fun z:V=>(wigner (psi m b s) (psi m b s) (posProj z) (freqProj z)).re) := by
  simp_rw [psi_real_expand,form]
  apply continuous_finset_sum; intro i _
  apply continuous_finset_sum; intro j _
  exact continuous_const.mul (density_cont _ _)

/-- Every input is explicit except the finite averaging selection of a sign.
No localized model, parameter surrogate, or global cancellation assumption. -/
theorem chosen_signed_body (hk:k+1=d+d) (j:Fin k) {R:ℝ} (hR:2000*((k:ℝ)+1)≤R) :
    ∃ (m:GIndex k R→V) (u:GIndex k R→GIndex k R→V) (s:Signs (GIndex k R)) (b:ℝ),
       (∀ i a, ‖u i a‖=1) ∧
       (rateC d k * R^((d:ℝ)-7/2))*mass (psi m b s) <
         signedCutoff (selectedBody R (hscale R) u s) (psi m b s) := by
  classical
  have hR1 : 1 ≤ R := by have : (0:ℝ)≤k := Nat.cast_nonneg k; linarith
  have hRp : 0<R := by linarith
  obtain ⟨m,u,hm,hu,hd,hv,hg⟩ := two_layer_fringe_caps (coordsIso hk) j hR1
  let I := GIndex k R
  let N:ℝ := Fintype.card I
  have hN : 0<N := lt_of_lt_of_le (by positivity) (gridN_count k hR)
  let b := (Real.sqrt N)⁻¹
  have hb : 0≤b := by dsimp [b]; positivity
  let q := peak d*Real.exp (-2*Real.pi)/2
  let r := rateC d k * R^((d:ℝ)-7/2)
  have wa := root_weight N hN
  have hn (i:I) := negative_group hR1 m u hu hd hv hg i
  have hs := signed_packet_sum_gain R (hscale R) b m u (disjoint_groups _ _ _ hd)
  let S:ℝ := Fintype.card (Signs I)
  have hS : 0<S := by dsimp [S]; exact_mod_cast (Fintype.card_pos (α:=Signs I))
  have ht : (∑ i:I, (∫ z in capGroup R (hscale R) u i, pairDensity 0 ((2:ℝ) • m i) z)*b) ≤
      N*(N*(-q*(capConstant k/R^(k+3)))*b) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_right (hn i) hb)
  have hmean : (∑ s:Signs I, mass (psi m b s))=S*(2*pktMass d) := by
    rw [integral_mass_mean]
    change S*pktMass d*(1+N*((Real.sqrt N)⁻¹)^2)=_
    rw [wa.1]; ring
  have hg' : S*(N^((3:ℝ)/2)*q*(capConstant k/R^(k+3))) ≤
      ∑ s:Signs I, signedCutoff (selectedBody R (hscale R) u s) (psi m b s) := by
    apply le_trans _ hs
    change _ ≤ -S*_
    apply le_trans _ (mul_le_mul_of_nonpos_left ht (by linarith : -S≤0))
    rw [← wa.2]; dsimp [b]; ring_nf; rfl
  have he : (∑ s:Signs I, r*mass (psi m b s)) <
      ∑ s:Signs I, signedCutoff (selectedBody R (hscale R) u s) (psi m b s) := by
    rw [← Finset.mul_sum,hmean,show r*(S*(2*pktMass d))=S*(r*(2*pktMass d)) by ring]
    exact (mul_lt_mul_of_pos_left (full_rate_ineq d k hk hR) hS).trans_le hg'
  obtain ⟨s,_,hs⟩ := Finset.exists_lt_of_sum_lt he
  exact ⟨m,u,s,b,hu,hs⟩

theorem recover_psi {ι:Type*} [Fintype ι] [DecidableEq ι] (m:ι→V) (b:ℝ) (s:Signs ι)
    {E:Set V} (hE:volume E≠⊤) {r:ℝ} (hr:0≤r) (hg:r*mass (psi m b s) < signedCutoff E (psi m b s)) :
    ∃ f:SchwartzMap (Spatial d) ℂ, mass f=1 ∧ r<signedCutoff E f :=
  recover_schwartz hE _ (psi_smooth m b s) (psi_L2 m b s) _ (majorSum_integrable _ _)
    (majorSum_bound (weight s b) (posProj ∘ states m) (freqProj ∘ states m)) hr hg

end PTZ.R506
