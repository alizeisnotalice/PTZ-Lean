import R17.JointValueAperture
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def qMoment (p:ℝ) (g:X d→ℝ):ℝ≥0∞:=∫⁻x,ENNReal.ofReal (|g x|^p) ∂volume

lemma posMax_subadd {f h:X d→ℝ≥0∞} (hf:Measurable f) (α:ℝ)(x:X d):
    R136.posMax α (fun y=>f y+h y) x≤R136.posMax α f x+R136.posMax α h x:=by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with ho
  · rw [R136.posBallAvg_add f h hf]
    exact add_le_add (R136.posAvg_le_max ho.1 ho.2) (R136.posAvg_le_max ho.1 ho.2)
  · exact bot_le

lemma posMax_pointwise_mono {f h:X d→ℝ≥0∞} (hh:∀y,f y≤h y) (α:ℝ)(x:X d):
    R136.posMax α f x≤R136.posMax α h x:=by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with ho
  · exact (R136.posBallAvg_mono y r hh).trans (R136.posAvg_le_max ho.1 ho.2)
  · exact bot_le

lemma maxReal_input_difference {f g:X d→ℝ} (hf:Measurable f)(hg:Measurable g)
    (hfn:∀y,0≤f y)(hgn:∀y,0≤g y) {α:ℝ}(x:X d)
    (hF:R136.posMax α (fun y=>ENNReal.ofReal (f y)) x≠⊤)
    (hG:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤)
    (hD:R136.posMax α (fun y=>ENNReal.ofReal |f y-g y|) x≠⊤):
    |maxReal α f x-maxReal α g x|≤ maxReal α (fun y=>|f y-g y|) x:=by
  let F:=fun y=>ENNReal.ofReal (f y)
  let G:=fun y=>ENNReal.ofReal (g y)
  let D:=fun y=>ENNReal.ofReal |f y-g y|
  have h1:∀y,F y≤G y+D y:=by
    intro y
    change ENNReal.ofReal (f y)≤ENNReal.ofReal (g y)+ENNReal.ofReal |f y-g y|
    rw [←ENNReal.ofReal_add (hgn _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f y-g y)])
  have h2:∀y,G y≤F y+D y:=by
    intro y
    change ENNReal.ofReal (g y)≤ENNReal.ofReal (f y)+ENNReal.ofReal |f y-g y|
    rw [←ENNReal.ofReal_add (hfn _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (f y-g y)])
  have HF: R136.posMax α F x≤R136.posMax α G x+R136.posMax α D x:=
    (posMax_pointwise_mono h1 _ _).trans (posMax_subadd hg.ennreal_ofReal α x)
  have HG: R136.posMax α G x≤R136.posMax α F x+R136.posMax α D x:=
    (posMax_pointwise_mono h2 _ _).trans (posMax_subadd hf.ennreal_ofReal α x)
  have hF':maxReal α f x≤ maxReal α g x+maxReal α (fun y=>|f y-g y|) x:=by
    have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hG,hD⟩) HF
    rwa [ENNReal.toReal_add hG hD] at HH
  have hG':maxReal α g x≤ maxReal α f x+maxReal α (fun y=>|f y-g y|) x:=by
    have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF,hD⟩) HG
    rwa [ENNReal.toReal_add hF hD] at HH
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma qMoment_triangle {p:ℝ}(hp:0<p){f g:X d→ℝ}(hf:Measurable f):
    qMoment p (fun x=>f x+g x)≤ENNReal.ofReal (2:ℝ)^p*(qMoment p f+qMoment p g):=by
  unfold qMoment
  rw [←lintegral_add_left (hf.abs.pow_const _).ennreal_ofReal,←lintegral_const_mul' _ _
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne]
  apply lintegral_mono
  intro x
  have hB:|f x+g x|≤2*max |f x| |g x|:=(abs_add_le _ _).trans (by linarith [le_max_left |f x| |g x|,le_max_right |f x| |g x|])
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hB hp.le)).trans ?_
  rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) (le_trans (abs_nonneg _) (le_max_left _ _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le]
  apply mul_le_mul_left'
  rcases le_total |f x| |g x| with h|h
  · rw [max_eq_right h];exact le_add_left (le_refl _)
  · rw [max_eq_left h];exact le_self_add

/-- First conclusion of the original joint theorem: strong q moment
convergence, for arbitrary variable positive apertures, provided the
absolute input data converge in q moment. The actual weak/strong
maximal bounds and aperture comparison supply the entire argument. -/
theorem joint_max_value_qMoment {p:ℝ}(hp:1<p){a A α:ℝ}(ha:0<a)(haα:a≤α)(hαA:α≤A)
    (αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤A)(hαT:Tendsto αs atTop (𝓝 α))
    (g:X d→ℝ)(gs:ℕ→X d→ℝ)
    (hg:Measurable g)(hgi:Integrable g volume)(hgn:∀x,0≤g x)
    (hgs:∀n,Measurable (gs n))(hgsi:∀n,Integrable (gs n) volume)(hgsn:∀n x,0≤gs n x)
    (hgQ:qMoment p g<⊤)
    (hQ:Tendsto (fun n=>qMoment p (fun x=>gs n x-g x)) atTop (𝓝 0)):
    Tendsto (fun n=>qMoment p (fun x=>maxReal (αs n) (gs n) x-maxReal α g x)) atTop (𝓝 0):=by
  have hA0:0≤A:=ha.le.trans (haα.trans hαA)
  have hα0:0<α:=ha.trans_le haα
  have hαs0(n:ℕ):0<αs n:=ha.trans_le (hαs n).1
  have hM:=fun (u:X d→ℝ) (hu:Integrable u volume) (hN:∀x,0≤u x)=>
    R136.posMax_nonnegative_ae_finite hA0 hu hN
  let U:=maxReal A g
  let E:=fun n x=>maxReal A (fun y=>|gs n y-g y|) x
  let C:=ENNReal.ofReal ((2*((1+A)^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))
  have hU:qMoment p U<⊤:=by
    unfold qMoment U
    simp_rw [abs_of_nonneg (show 0≤ maxReal A g _ from ENNReal.toReal_nonneg)]
    have H:=actual_maximal_strong_rpow hg hgi hgn hA0 hp
    have hh:(∫⁻x,ENNReal.ofReal (g x^p) ∂volume)=qMoment p g:=by unfold qMoment;simp_rw [abs_of_nonneg (hgn _)]
    rw [hh] at H
    exact H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgQ)
  have hE(n:ℕ):qMoment p (E n)≤C*qMoment p (fun x=>gs n x-g x):=by
    unfold qMoment E
    simp_rw [abs_of_nonneg (show 0≤ maxReal A (fun y=>|gs n y-g y|) _ from ENNReal.toReal_nonneg)]
    exact actual_maximal_strong_rpow ((hgs n).sub hg).abs ((hgsi n).sub hgi).abs (fun _=>abs_nonneg _) hA0 hp
  let ρ:=fun n=>(max (αs n/α) (α/αs n))^d-1
  have hρ(n:ℕ):0≤ρ n:=by
    apply sub_nonneg.mpr
    apply one_le_pow₀
    rcases le_total α (αs n) with h|h
    · exact ((one_le_div hα0).mpr h).trans (le_max_left _ _)
    · exact ((one_le_div (hαs0 n)).mpr h).trans (le_max_right _ _)
  have hρT:Tendsto ρ atTop (𝓝 0):=by
    have ht: Tendsto (fun n=>max (αs n/α) (α/αs n)) atTop (𝓝 1):=by
      have H:=(hαT.div tendsto_const_nhds hα0.ne').max
        (tendsto_const_nhds.div hαT hα0.ne' : Tendsto (fun n=>α/αs n) atTop (𝓝 (α/α)))
      simpa [hα0.ne'] using H
    simpa using (ht.pow d).sub_const 1
  have hρT':Tendsto (fun n=>ENNReal.ofReal (ρ n)^p) atTop (𝓝 0):=by
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hρT))
    simpa [ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)] using H
  have hOut(n:ℕ):qMoment p (fun x=>maxReal (αs n) (gs n) x-maxReal α g x)≤
      ENNReal.ofReal (2:ℝ)^p*(C*qMoment p (fun x=>gs n x-g x)+ENNReal.ofReal (ρ n)^p*qMoment p U):=by
    have hpt:∀ᵐ x∂volume,|maxReal (αs n) (gs n) x-maxReal α g x|≤E n x+ρ n*U x:=by
      filter_upwards [hM g hgi hgn,hM (gs n) (hgsi n) (hgsn n),
        hM (fun y=>|gs n y-g y|) ((hgsi n).sub hgi).abs (fun _=>abs_nonneg _)] with x hx1 hx2 hx3
      have hf1:=ne_top_of_le_ne_top hx2 (R136.posMax_mono_alpha (hαs n).2 _ x)
      have hf2:=ne_top_of_le_ne_top hx1 (R136.posMax_mono_alpha (hαs n).2 _ x)
      have hf3:=ne_top_of_le_ne_top hx3 (R136.posMax_mono_alpha (hαs n).2 _ x)
      have H1:=maxReal_input_difference (hgs n) hg (hgsn n) hgn (α:=αs n) x hf1 hf2 hf3
      have H2:=maxReal_aperture_difference hα0 (hαs0 n) hαA (hαs n).2 g x hx1
      have HH:=abs_sub_le (maxReal (αs n) (gs n) x) (maxReal (αs n) g x) (maxReal α g x)
      exact HH.trans (add_le_add (H1.trans (ENNReal.toReal_mono hx3 (R136.posMax_mono_alpha (hαs n).2 _ x))) H2)
    have hE0(x:X d):0≤E n x:=ENNReal.toReal_nonneg
    have hU0(x:X d):0≤U x:=ENNReal.toReal_nonneg
    have hQ1:qMoment p (fun x=>maxReal (αs n) (gs n) x-maxReal α g x)≤qMoment p (fun x=>E n x+ρ n*U x):=by
      apply lintegral_mono_ae
      filter_upwards [hpt] with x hx
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (add_nonneg (hE0 x) (mul_nonneg (hρ n) (hU0 x)))]
      exact Real.rpow_le_rpow (abs_nonneg _) hx (zero_lt_one.trans hp).le
    have hQ2:qMoment p (fun x=>ρ n*U x)=ENNReal.ofReal (ρ n)^p*qMoment p U:=by
      unfold qMoment
      simp_rw [abs_mul,abs_of_nonneg (hρ n),Real.mul_rpow (hρ n) (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (hρ n) _),ENNReal.ofReal_rpow_of_nonneg (hρ n) (zero_lt_one.trans hp).le]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hmE:Measurable (E n):=(R136.posMax_measurable hA0 _).ennreal_toReal
    refine hQ1.trans ((qMoment_triangle (zero_lt_one.trans hp) hmE).trans ?_)
    rw [hQ2]
    exact mul_le_mul_left' (add_le_add_right (hE n) _) _
  have hCT:Tendsto (fun n=>C*qMoment p (fun x=>gs n x-g x)) atTop (𝓝 0):=by
    simpa using (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hQ
  have hUT:Tendsto (fun n=>ENNReal.ofReal (ρ n)^p*qMoment p U) atTop (𝓝 0):=by
    simpa using (ENNReal.continuous_mul_const hU.ne).continuousAt.tendsto.comp hρT'
  have hTot:Tendsto (fun n=>ENNReal.ofReal (2:ℝ)^p*(C*qMoment p (fun x=>gs n x-g x)+
      ENNReal.ofReal (ρ n)^p*qMoment p U)) atTop (𝓝 0):=by
    have hTwo:ENNReal.ofReal (2:ℝ)^p≠⊤:=(ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le ENNReal.ofReal_ne_top).ne
    simpa only [mul_zero,add_zero,Function.comp_apply] using (ENNReal.continuous_const_mul hTwo).continuousAt.tendsto.comp (hCT.add hUT)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTot (fun _=>zero_le _) hOut

end
end R17
