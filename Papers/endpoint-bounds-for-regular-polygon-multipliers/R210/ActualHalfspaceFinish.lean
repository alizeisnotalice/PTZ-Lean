import R210.ActualHalfspaceWeights
import R210.ActualMixedCS
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def halfspaceSymbol (θ:ℝ):Symbol:=⟨fun ξ=>if coord θ ξ≤0 then 1 else 0,by
  exact Measurable.ite (measurableSet_le (coord_continuous θ).measurable measurable_const) measurable_const measurable_const,
  ⟨1,by intro x;by_cases h:coord θ x≤0 <;> simp [h]⟩⟩

lemma Spectrum.halfspace_inverse (s:Spectrum) (θ:ℝ) (x:Plane):
    (s.apply (halfspaceSymbol θ)).inverse x=(s.inverse x-Complex.I*(s.apply (hilbert θ)).inverse x)/2:=by
  have H:∀ᵐ ξ ∂(volume:Measure Plane), halfspaceSymbol θ ξ*s ξ=
      (s ξ-Complex.I*(hilbert θ ξ*s ξ))/2:=by
    filter_upwards [coord_ne_zero_ae θ] with ξ hx
    have h:=R210.half_space_demodulation hx
    have h' :halfspaceSymbol θ ξ=(1-Complex.I*hilbert θ ξ)/2:=by
      change (if coord θ ξ≤0 then (1:ℂ) else 0)=(1-Complex.I*R210.hilbertSymbol (coord θ ξ))/2
      rw [h]
      by_cases ht:coord θ ξ<0
      · simp [ht,ht.le]
      · have hpos:0<coord θ ξ:=lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hx)
        simp [ht,not_le.mpr hpos]
    rw [h'];ring
  unfold Spectrum.inverse
  simp only [Real.fourierIntegralInv_eq',smul_eq_mul]
  let E:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hE:Measurable E:=by unfold E;fun_prop
  have hEn:∀ ξ,‖E ξ‖≤1:=by intro ξ;unfold E;rw [Complex.norm_exp];simp
  have HI (a:Spectrum):Integrable (fun ξ=>E ξ*a ξ):=a.int.bdd_mul hE.aestronglyMeasurable ⟨1,hEn⟩
  change (∫ ξ,E ξ*(halfspaceSymbol θ ξ*s ξ))=
    ((∫ ξ,E ξ*s ξ)-Complex.I*(∫ ξ,E ξ*(hilbert θ ξ*s ξ)))/2
  rw [←integral_const_mul,←integral_sub (f:=fun ξ=>E ξ*s ξ) (g:=fun ξ=>Complex.I*(E ξ*(hilbert θ ξ*s ξ))) (HI s) ((HI (s.apply (hilbert θ))).const_mul Complex.I),←integral_div]
  apply integral_congr_ae
  filter_upwards [H] with ξ hx
  rw [hx];ring

lemma squareProfile_halfspace {ι:Type*} [Fintype ι] (s:ι→Spectrum) (θ:ι→ℝ) (x:Plane):
    squareProfile (fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse) x≤
      (squareProfile (fun i=>(s i).inverse) x+squareProfile (fun i=>((s i).apply (hilbert (θ i))).inverse) x)/2:=by
  unfold squareProfile
  calc
    _ ≤ ∑ i,(‖(s i).inverse x‖^2+‖((s i).apply (hilbert (θ i))).inverse x‖^2)/2:=by
      apply sum_le_sum
      intro i hi
      dsimp only
      rw [Spectrum.halfspace_inverse,norm_div,Complex.norm_ofNat]
      have H:=norm_sub_le ((s i).inverse x) (Complex.I*((s i).apply (hilbert (θ i))).inverse x)
      rw [norm_mul,Complex.norm_I,one_mul] at H
      have HS:=pow_le_pow_left₀ (norm_nonneg _) H 2
      nlinarith [norm_nonneg ((s i).inverse x),norm_nonneg (((s i).apply (hilbert (θ i))).inverse x),
        sq_nonneg (‖(s i).inverse x‖-‖((s i).apply (hilbert (θ i))).inverse x‖)]
    _ = _:=by simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib]

lemma squareEnergy_halfspace {ι:Type*} [Fintype ι] (s:ι→Spectrum) (θ:ι→ℝ):
    squareEnergy (fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse)≤
      (squareEnergy (fun i=>(s i).inverse)+squareEnergy (fun i=>((s i).apply (hilbert (θ i))).inverse))/2:=by
  let f:=fun i=>(s i).inverse
  let q:=fun i=>((s i).apply (hilbert (θ i))).inverse
  let r:=fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse
  have hF:=squareProfile_mem2 (fun i=>(s i).inverse_mem4)
  have hQ:=squareProfile_mem2 (fun i=>((s i).apply (hilbert (θ i))).inverse_mem4)
  have hR:=squareProfile_mem2 (fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse_mem4)
  have H:=weighted_cs_real hF hQ (squareProfile_nonneg f) (squareProfile_nonneg q)
  have hf:=squareEnergy_integrable (fun i=>(s i).inverse_mem4)
  have hq:=squareEnergy_integrable (fun i=>((s i).apply (hilbert (θ i))).inverse_mem4)
  have hr:=squareEnergy_integrable (fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse_mem4)
  have hFQ:Integrable (fun x=>squareProfile f x*squareProfile q x):=hF.integrable_mul hQ
  have H1:(∫ x,(squareProfile r x)^2)≤(squareEnergy f+squareEnergy q)^2/4:=by
    calc
      _ ≤ ∫ x,((squareProfile f x+squareProfile q x)/2)^2:=by
        apply integral_mono hr
        · have H:Integrable (fun x=>((squareProfile f x)^2+2*(squareProfile f x*squareProfile q x)+(squareProfile q x)^2)/4):=
            ((hf.add (hFQ.const_mul 2)).add hq).div_const 4
          apply H.congr;filter_upwards with x;ring
        · intro x;exact pow_le_pow_left₀ (squareProfile_nonneg r x) (squareProfile_halfspace s θ x) 2
      _ = ((∫ x,(squareProfile f x)^2)+2*(∫ x,squareProfile f x*squareProfile q x)+(∫ x,(squareProfile q x)^2))/4:=by
        simp_rw [show ∀ x:Plane,((squareProfile f x+squareProfile q x)/2)^2=((squareProfile f x)^2+
          2*(squareProfile f x*squareProfile q x)+(squareProfile q x)^2)/4 by intro x;ring]
        rw [integral_div,integral_add (f:=fun x=>squareProfile f x^2+2*(squareProfile f x*squareProfile q x)) (g:=fun x=>squareProfile q x^2) (hf.add (hFQ.const_mul 2)) hq,integral_add (f:=fun x=>squareProfile f x^2) (g:=fun x=>2*(squareProfile f x*squareProfile q x)) hf (hFQ.const_mul 2),integral_const_mul]
      _ ≤ _:=by
        rw [←squareEnergy_sq f,←squareEnergy_sq q]
        change (∫ x,squareProfile f x*squareProfile q x)≤squareEnergy f*squareEnergy q at H
        nlinarith
  change squareEnergy r≤(squareEnergy f+squareEnergy q)/2
  rw [←squareEnergy_sq r] at H1
  have a:0≤squareEnergy r:=Real.sqrt_nonneg _
  have b:0≤squareEnergy f:=Real.sqrt_nonneg _
  have c:0≤squareEnergy q:=Real.sqrt_nonneg _
  nlinarith

lemma integral_profile_test {ι:Type*} [Fintype ι] (g:ι→Spectrum) {h:Plane→ℝ} (hh:MemLp h 2 volume):
    (∫ x,squareProfile (fun i=>(g i).inverse) x*h x) =
      ∑ i,∫ x,‖(g i).inverse x‖^2*h x:=by
  unfold squareProfile
  simp_rw [sum_mul]
  rw [integral_finset_sum (f:=fun i x=>‖(g i).inverse x‖^2*h x) _ (fun i _=>(mem2_normsq (g i).inverse_mem4).integrable_mul hh)]

lemma scalar_square_bootstrap {e q w k l d:ℝ}
    (he:0≤e)(hq:0≤q)(hw:0≤w)(hk:0≤k)(hl:0≤l)(hd:0≤d)
    (hEq:q^2≤k*l*e*q+2*w)
    (hW:w^2≤k*d*l^2*e*q^3):
    q≤(2*k*l+4*k*d*l^2)*e:=by
  by_cases h:q=0
  · rw [h];positivity
  have hq':0<q:=lt_of_le_of_ne hq (Ne.symm h)
  let A:=q^2/4
  let B:=k*d*l^2*e*q
  have A0:0≤A:=by dsimp [A];positivity
  have B0:0≤B:=by dsimp [B];positivity
  have H:w^2≤(A+B)^2:=by
    have H':w^2≤4*A*B:=by dsimp [A,B];ring_nf at hW ⊢;exact hW
    exact H'.trans (by nlinarith [sq_nonneg (A-B)])
  have H':w≤A+B:=by nlinarith
  have H'':q*q≤((2*k*l+4*k*d*l^2)*e)*q:=by
    dsimp [A,B] at H'
    nlinarith
  by_contra! HH
  nlinarith [mul_pos (sub_pos.mpr HH) hq']
end
end R210.Actual
