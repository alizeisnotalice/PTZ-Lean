import R17.WeakMaxSubsequence
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ}[Nonempty (Fin d)]

theorem actual_max_contact_or_pair {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hm:Measurable g)(hN:∀y,0≤g y)(hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ∀ᵐ x∂(volume:Measure (X d)),
      (actualMaxReal α g x=g x∧H x=0)∨
        ∃r:ℝ,0<r∧∃z:X d,‖z‖≤1∧ballAvg g (x+(α*r) • z) r=actualMaxReal α g x∧
          H x=vectorBallAvg F (x+(α*r) • z) r:=by
  filter_upwards [actual_max_every_pair_gradient hg hN hF hmF hα hUloc hH hmH,
    actual_max_contact_gradient_zero hg hm hN hF hmF hα hUloc hH hmH,
    actualStrongApprox_lebesgue_ae hg.locallyIntegrable,
    posMax_nonnegative_ae_finite hα.le hg hN,posMax_ge_input_ae hg hN hα.le] with x hPair hZero hStrong hFin hLower
  by_cases he:actualMaxReal α g x=g x
  · exact Or.inl ⟨he,(hZero he).2⟩
  · have hLower':g x≤actualMaxReal α g x:=by
      simpa only [actualMaxReal,ENNReal.toReal_ofReal (hN x)] using ENNReal.toReal_mono hFin hLower
    obtain ⟨r,hr,z,hz,hMax⟩:=strict_actual_maximizing_pair hg hm hN hF hα x hStrong
      (hLower'.lt_of_ne (Ne.symm he))
    exact Or.inr ⟨r,hr,z,hz,hMax,hPair r hr z hz hMax⟩

lemma actual_joint_value_at_good_point {g:X d→ℝ}(hm:Measurable g)(hN:∀x,0≤g x)
    (gs:ℕ→X d→ℝ)(hms:∀n,Measurable (gs n))(hNs:∀n x,0≤gs n x)
    {A α:ℝ}(hα:0<α)(hαA:α≤A)(αs:ℕ→ℝ)(hαs:∀n,0<αs n∧αs n≤A)
    (hαT:Tendsto αs atTop (𝓝 α))(x:X d)
    (hFin:posMax A (fun y=>ENNReal.ofReal (g y)) x≠⊤)
    (hFins:∀n,posMax A (fun y=>ENNReal.ofReal (gs n y)) x≠⊤)
    (hFinErr:∀n,posMax A (fun y=>ENNReal.ofReal |gs n y-g y|) x≠⊤)
    (hErr:Tendsto (fun n=>actualMaxReal A (fun y=>|gs n y-g y|) x) atTop (𝓝 0)):
    Tendsto (fun n=>actualMaxReal (αs n) (gs n) x) atTop (𝓝 (actualMaxReal α g x)):=by
  have hT:Tendsto (fun n=>|actualMaxReal (αs n) (gs n) x-actualMaxReal α g x|) atTop (𝓝 0):=by
    have hAperture:Tendsto (fun n=>((max (αs n/α) (α/αs n))^d-1)*actualMaxReal A g x) atTop (𝓝 0):=by
      have h1:Tendsto (fun n=>αs n/α) atTop (𝓝 1):=by simpa [hα.ne'] using hαT.div_const α
      have h2:Tendsto (fun n=>α/αs n) atTop (𝓝 1):=by simpa [hα.ne'] using (tendsto_const_nhds (x:=α)).div hαT hα.ne'
      simpa only [max_self,one_pow,sub_self,zero_mul] using (((h1.max h2).pow d).sub_const 1).mul_const (actualMaxReal A g x)
    have hB:Tendsto (fun n=>actualMaxReal A (fun y=>|gs n y-g y|) x+
      ((max (αs n/α) (α/αs n))^d-1)*actualMaxReal A g x) atTop (𝓝 0):=by simpa using hErr.add hAperture
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _=>abs_nonneg _)
    intro n
    have hF:posMax (αs n) (fun y=>ENNReal.ofReal (gs n y)) x≠⊤:=ne_top_of_le_ne_top (hFins n) (posMax_mono_alpha (hαs n).2 _ x)
    have hG:posMax (αs n) (fun y=>ENNReal.ofReal (g y)) x≠⊤:=ne_top_of_le_ne_top hFin (posMax_mono_alpha (hαs n).2 _ x)
    have hD:posMax (αs n) (fun y=>ENNReal.ofReal |gs n y-g y|) x≠⊤:=ne_top_of_le_ne_top (hFinErr n) (posMax_mono_alpha (hαs n).2 _ x)
    have hD' := maxReal_input_difference (hms n) hm (hNs n) hN x hF hG hD
    have hD'' : actualMaxReal (αs n) (fun y=>|gs n y-g y|) x≤actualMaxReal A (fun y=>|gs n y-g y|) x:=
      ENNReal.toReal_mono (hFinErr n) (posMax_mono_alpha (hαs n).2 _ x)
    have hA':=maxReal_aperture_difference hα (hαs n).1 hαA (hαs n).2 g x hFin
    exact (abs_sub_le _ (actualMaxReal (αs n) g x) _).trans (add_le_add (hD'.trans hD'') hA')
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hT))

theorem actual_joint_gradient_ae_subsequence
    {g:X d→ℝ}{F H:X d→X d}(hg:Integrable g volume)(hm:Measurable g)(hN:∀x,0≤g x)
    (hF:WeakGradient g F)(hmF:Measurable F)
    {A α:ℝ}(hα:0<α)(hαA:α≤A)(αs:ℕ→ℝ)(hαs:∀n,0<αs n∧αs n≤A)(hαT:Tendsto αs atTop (𝓝 α))
    (gs:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)
    (hgs:∀n,Integrable (gs n) volume)(hms:∀n,Measurable (gs n))(hNs:∀n x,0≤gs n x)
    (hFs:∀n,WeakGradient (gs n) (Fs n))(hmFs:∀n,Measurable (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (gs n)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (gs n)) (Hs n))(hmHs:∀n,Measurable (Hs n))
    (hG:Tendsto (fun n=>∫y,|gs n y-g y|) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    ∃k:ℕ→ℕ,StrictMono k∧∀ᵐx∂(volume:Measure (X d)),
      Tendsto (fun n=>Hs (k n) x) atTop (𝓝 (H x)):=by
  have hA:0≤A:=hα.le.trans hαA
  obtain ⟨k,hk,hE⟩:=actual_joint_error_subsequence hg hF.1 gs Fs hgs (fun n=>(hFs n).1) hG hV hA
  refine ⟨k,hk,?_⟩
  have hS:∀ᵐx∂(volume:Measure (X d)),∀n,(actualMaxReal (αs (k n)) (gs (k n)) x=gs (k n) x∧Hs (k n) x=0)∨
      ∃r:ℝ,0<r∧∃z:X d,‖z‖≤1∧ballAvg (gs (k n)) (x+(αs (k n)*r) • z) r=actualMaxReal (αs (k n)) (gs (k n)) x∧
      Hs (k n) x=vectorBallAvg (Fs (k n)) (x+(αs (k n)*r) • z) r:=
    ae_all_iff.mpr fun n=>actual_max_contact_or_pair (hgs (k n)) (hms (k n)) (hNs (k n)) (hFs (k n)) (hmFs (k n))
      (hαs (k n)).1 (hUsloc (k n)) (hHs (k n)) (hmHs (k n))
  have hFinS:∀ᵐx∂(volume:Measure (X d)),∀n,posMax A (fun y=>ENNReal.ofReal (gs (k n) y)) x≠⊤:=
    ae_all_iff.mpr fun n=>posMax_nonnegative_ae_finite hA (hgs (k n)) (hNs (k n))
  filter_upwards [hE,hS,hFinS,posMax_nonnegative_ae_finite hA hg hN,
    actual_max_contact_gradient_zero hg hm hN hF hmF hα hUloc hH hmH,
    actual_max_every_pair_gradient hg hN hF hmF hα hUloc hH hmH,
    actualStrongApprox_lebesgue_ae hg.locallyIntegrable,actual_vector_strong_ae hF.1,
    posMax_ge_input_ae hg hN hα.le] with x hx hSel hSfin hfin hC hM hSG hSF hL
  have hLower:g x≤actualMaxReal α g x:=by
    have HF:=ne_top_of_le_ne_top hfin (posMax_mono_alpha hαA (fun y=>ENNReal.ofReal (g y)) x)
    simpa only [actualMaxReal,ENNReal.toReal_ofReal (hN x)] using ENNReal.toReal_mono HF hL
  have hU:=actual_joint_value_at_good_point hm hN (gs∘k) (fun n=>hms (k n)) (fun n=>hNs (k n))
    hα hαA (αs∘k) (fun n=>hαs (k n)) (hαT.comp hk.tendsto_atTop) x hfin hSfin hx.2.2.2.1 hx.2.1
  exact actual_joint_gradient_point hg hF hN (gs∘k) (Fs∘k) (Hs∘k)
    (fun n=>hgs (k n)) (fun n=>(hFs (k n)).1) (fun n=>hNs (k n))
    (hG.comp hk.tendsto_atTop) (hV.comp hk.tendsto_atTop) hA (αs∘k) (fun n=>⟨(hαs (k n)).1.le,(hαs (k n)).2⟩)
    (hαT.comp hk.tendsto_atTop) x hU hx.1 hLower hC hM hSel hSG hSF hx.2.2.2.1 hx.2.2.2.2 hx.2.1 hx.2.2.1

end
end R17
