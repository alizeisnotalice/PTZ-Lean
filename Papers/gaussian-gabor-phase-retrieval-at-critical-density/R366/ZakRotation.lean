import R366.RealGaussianAtom
import R366.UnitMultiplier
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance zakRotateMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance zakRotateHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance zakRotateProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def rotCircle (z:Torus2):Torus2 := ![-z 1,z 0]
def invRotCircle (z:Torus2):Torus2 := ![z 1,-z 0]
lemma rotCircle_inv (z:Torus2):rotCircle (invRotCircle z)=z:=by funext i;fin_cases i <;> simp [rotCircle,invRotCircle]
lemma invRotCircle_rot (z:Torus2):invRotCircle (rotCircle z)=z:=by funext i;fin_cases i <;> simp [rotCircle,invRotCircle]
lemma rotCircle_measurable:Measurable rotCircle := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · simpa [rotCircle] using (measurable_pi_apply (1:Fin 2) (X:=fun _:Fin 2=>UnitAddCircle)).neg
  · simpa [rotCircle] using measurable_pi_apply (0:Fin 2) (X:=fun _:Fin 2=>UnitAddCircle)
lemma invRotCircle_measurable:Measurable invRotCircle := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · simpa [invRotCircle] using measurable_pi_apply (1:Fin 2) (X:=fun _:Fin 2=>UnitAddCircle)
  · simpa [invRotCircle] using (measurable_pi_apply (0:Fin 2) (X:=fun _:Fin 2=>UnitAddCircle)).neg

def rotCircleEquiv:Torus2≃ᵐ Torus2 where
  toFun:=rotCircle
  invFun:=invRotCircle
  left_inv:=invRotCircle_rot
  right_inv:=rotCircle_inv
  measurable_toFun:=rotCircle_measurable
  measurable_invFun:=invRotCircle_measurable

lemma rotCircle_measurePreserving:MeasurePreserving rotCircle volume volume := by
  letI : IsProbabilityMeasure torusHaar := zakRotateProb
  letI : Measure.IsAddHaarMeasure torusHaar := zakRotateHaar
  let E:=MeasurableEquiv.piFinTwo (fun _:Fin 2=>UnitAddCircle)
  have hE:MeasurePreserving E volume (torusHaar.prod torusHaar):=measurePreserving_piFinTwo (fun _=>torusHaar)
  have hNeg:MeasurePreserving (fun u:UnitAddCircle=> -u) torusHaar torusHaar:=
    Measure.measurePreserving_neg _
  have hP:=hNeg.prod (MeasurePreserving.id torusHaar)
  have hSwap:MeasurePreserving (Prod.swap : UnitAddCircle×UnitAddCircle→_) (torusHaar.prod torusHaar) (torusHaar.prod torusHaar):=
    Measure.measurePreserving_swap
  have H:MeasurePreserving (E.symm ∘ Prod.map (fun u:UnitAddCircle=> -u) id ∘ Prod.swap ∘ E) volume volume:=
    (hE.symm E).comp (hP.comp (hSwap.comp hE))
  exact H

def rotPullback:TorusL2≃ₗᵢ[ℂ] TorusL2 := by
  let L:TorusL2→ₗᵢ[ℂ] TorusL2:=Lp.compMeasurePreservingₗᵢ ℂ rotCircle rotCircle_measurePreserving
  let V:TorusL2→ₗᵢ[ℂ] TorusL2:=Lp.compMeasurePreservingₗᵢ ℂ invRotCircle (rotCircle_measurePreserving.symm rotCircleEquiv)
  refine LinearIsometryEquiv.ofSurjective L (fun f=>⟨V f,?_⟩)
  apply Lp.ext
  have H1: L (V f)=ᵐ[volume] fun z=>V f (rotCircle z):=Lp.coeFn_compMeasurePreserving _ _
  have H2: V f=ᵐ[volume] fun z=>f (invRotCircle z):=Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [H1,rotCircle_measurePreserving.quasiMeasurePreserving.ae H2] with z hz h2
  rw [hz]
  exact h2.trans (by rw [invRotCircle_rot])
lemma rotPullback_ae (f:TorusL2):rotPullback f=ᵐ[volume] fun z=>f (rotCircle z):=
  Lp.coeFn_compMeasurePreserving _ _

def rotCorrection (u:UnitAddCircle):ℝ := if intRep 0 u=1 then -2 else -1

lemma rotCorrection_measurable:Measurable rotCorrection := by
  unfold rotCorrection
  exact Measurable.ite (measurableSet_eq_fun (intRep_measurable 0) measurable_const) measurable_const measurable_const

lemma intRep_neg_corrected (u:UnitAddCircle):
    intRep 0 (-u)+rotCorrection u= -intRep 0 u := by
  have hR:=intRep_mem 0 u
  by_cases h:intRep 0 u=1
  · have hu:u=0:=by rw [←intRep_coe 0 u,h,AddCircle.coe_period]
    have hRep:intRep 0 (0:UnitAddCircle)=1:=by rwa [hu] at h
    rw [rotCorrection,if_pos h,hu,neg_zero,hRep]
    norm_num
  · have hy:intRep 0 u<1:=lt_of_le_of_ne (by linarith [hR.2]) h
    have hI:1-intRep 0 u∈Ioc (0:ℝ) (0+1):=⟨by linarith,by linarith [hR.1]⟩
    have hQ:((1-intRep 0 u:ℝ):UnitAddCircle)= -u:=by rw [AddCircle.coe_sub,AddCircle.coe_period,intRep_coe,zero_sub]
    have H:intRep 0 (-u)=1-intRep 0 u:=(congrArg (intRep 0) hQ).symm.trans (intRep_ofReal hI)
    rw [H,rotCorrection,if_neg h]
    ring

def rotPhase (z:Torus2):ℂ:=Complex.exp (2*Real.pi*I*(intRep 0 (z 0):ℂ)*(intRep 0 (z 1)+rotCorrection (z 1):ℝ))

lemma rotPhase_measurable:Measurable rotPhase := by
  have h0:Measurable (fun z:Torus2=>intRep 0 (z 0)):=(intRep_measurable 0).comp (measurable_pi_apply (0:Fin 2))
  have h1:Measurable (fun z:Torus2=>intRep 0 (z 1)+rotCorrection (z 1)):=(intRep_measurable 0 |>.add rotCorrection_measurable).comp (measurable_pi_apply (1:Fin 2))
  exact Complex.continuous_exp.measurable.comp (((Complex.continuous_ofReal.measurable.comp h0).const_mul _).mul (Complex.continuous_ofReal.measurable.comp h1))
lemma rotPhase_norm (z:Torus2):‖rotPhase z‖=1:=by rw [rotPhase,Complex.norm_exp];simp [mul_re,mul_im]

def actualZakRotation : SignalL2 ≃ₗᵢ[ℂ] SignalL2 :=
  actualZak.trans (rotPullback.trans ((unitMulIso rotPhase_measurable rotPhase_norm).trans actualZak.symm))

lemma actualZakRotation_ae (f:SignalL2):
    actualZak (actualZakRotation f)=ᵐ[volume] fun z=>rotPhase z*actualZak f (rotCircle z):=by
  have h1:=unitMulIso_ae rotPhase_measurable rotPhase_norm (rotPullback (actualZak f))
  have h2:=rotPullback_ae (actualZak f)
  change actualZak (actualZak.symm (unitMulIso rotPhase_measurable rotPhase_norm (rotPullback (actualZak f))))=ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [h1,h2] with z hz hZ
  rw [hz,hZ]

/-- Exact modular formula for the Gaussian Zak factor, using actual
Poisson summation rather than any assumed metaplectic transform. -/
theorem gaussianZak_rotate (C:ℂ){γ:ℂ}(hγ:0<γ.re)(x y:ℝ):
    Complex.exp (2*Real.pi*I*x*y)*gaussianZak C γ (-y) x =
      gaussianZak (C/γ^(1/2:ℂ)) γ⁻¹ x y := by
  have hg:γ≠0:=by intro H;rw [H,zero_re] at hγ;linarith
  let b:ℂ:= -γ*(y:ℂ)+I*x
  have H:=Complex.tsum_exp_neg_quadratic hγ b
  have hL:gaussianZak C γ (-y) x=
     (C*Complex.exp (-Real.pi*γ*(y:ℂ)^2))*(∑' k:ℤ,Complex.exp (-Real.pi*γ*(k:ℂ)^2+2*Real.pi*b*k)):=by
    unfold gaussianZak theta
    push_cast
    simp only [neg_sq]
    congr 1
    apply tsum_congr
    intro k
    unfold thetaTerm b
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  have hSeries:Complex.exp (2*Real.pi*I*x*y)*gaussianZak C γ (-y) x =
      ∑' k:ℤ,(C/γ^(1/2:ℂ))*Complex.exp (2*Real.pi*I*x*y-Real.pi*γ*(y:ℂ)^2 - Real.pi/γ*((k:ℂ)+I*b)^2) := by
    rw [hL,H,←tsum_mul_left,←tsum_mul_left,←tsum_mul_left]
    apply tsum_congr
    intro k
    rw [sub_eq_add_neg,sub_eq_add_neg,Complex.exp_add,Complex.exp_add]
    ring
  rw [hSeries,←real_gaussian_zak_series]
  apply tsum_congr
  intro k
  have he:2*Real.pi*I*x*y-Real.pi*γ*(y:ℂ)^2 - Real.pi/γ*((k:ℂ)+I*b)^2=
      -Real.pi*γ⁻¹*((x:ℂ)-k)^2+2*Real.pi*I*k*y := by
    dsimp[b]
    field_simp [hg]
    ring_nf
    rw [Complex.I_sq,show Complex.I^(3:ℕ) = -Complex.I by rw [pow_succ,Complex.I_sq];ring,show Complex.I^(4:ℕ) = 1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num]
    ring
  rw [he,Complex.exp_add]
  ring

def realGaborZak (C γ:ℂ)(m n x y:ℝ):ℂ :=
  Complex.exp (2*Real.pi*I*(n:ℂ)*x)*gaussianZak C γ (x-m) (y-n)

lemma realGaborZak_shift_x (C γ:ℂ)(m n x y:ℝ):
    realGaborZak C γ m n (x+1) y=Complex.exp (2*Real.pi*I*y)*realGaborZak C γ m n x y := by
  unfold realGaborZak
  rw [show x+1-m=x-m+1 by ring,gaussianZak_quasi_x]
  push_cast
  rw [show 2*Real.pi*I*(n:ℂ)*((x:ℂ)+1)=(2*Real.pi*I*n*x)+(2*Real.pi*I*n) by ring,Complex.exp_add]
  rw [show 2*Real.pi*I*((y:ℂ)-n)=2*Real.pi*I*y-2*Real.pi*I*n by ring,Complex.exp_sub]
  field_simp [Complex.exp_ne_zero]
  ring

lemma realGaborZak_shift_x_neg (C γ:ℂ)(m n x y:ℝ):
    realGaborZak C γ m n (x-1) y=Complex.exp (-2*Real.pi*I*y)*realGaborZak C γ m n x y := by
  have H:=realGaborZak_shift_x C γ m n (x-1) y
  rw [sub_add_cancel] at H
  rw [H,←mul_assoc,←Complex.exp_add]
  rw [show -2*Real.pi*I*(y:ℂ)+2*Real.pi*I*y=0 by ring,Complex.exp_zero,one_mul]

lemma realGaborZak_rotCorrection (C γ:ℂ)(m n:ℝ)(z:Torus2):
    realGaborZak C γ m n (-intRep 0 (z 1)) (intRep 0 (z 0)) =
      Complex.exp (2*Real.pi*I*(intRep 0 (z 0):ℂ)*(rotCorrection (z 1):ℂ))*
        realGaborZak C γ m n (intRep 0 (-z 1)) (intRep 0 (z 0)) := by
  rw [←intRep_neg_corrected (z 1)]
  unfold rotCorrection
  split_ifs
  · rw [show intRep 0 (-z 1)+(-2)=intRep 0 (-z 1)-1-1 by ring,
       realGaborZak_shift_x_neg,realGaborZak_shift_x_neg,←mul_assoc,←Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [show intRep 0 (-z 1)+(-1)=intRep 0 (-z 1)-1 by ring,realGaborZak_shift_x_neg]
    congr 1
    push_cast;ring

lemma gamma_inv_re_positive {γ:ℂ}(hγ:0<γ.re):0<γ⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hγ (Complex.normSq_pos.mpr (by intro h;rw [h,zero_re] at hγ;linarith))

lemma reciprocal_C_ne_zero {C γ:ℂ}(hC:C≠0)(hγ:0<γ.re):C/γ^(1/2:ℂ)≠0 :=
  div_ne_zero hC (Complex.cpow_ne_zero_iff.mpr (Or.inl (by intro H;rw [H,zero_re] at hγ;linarith)))

/-- Zak modular identity including arbitrary translated/modulated atoms. -/
theorem realGaborZak_rotate (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n x y:ℝ):
    Complex.exp (2*Real.pi*I*x*y)*realGaborZak C γ m n (-y) x=
      Complex.exp (2*Real.pi*I*m*n)*realGaborZak (C/γ^(1/2:ℂ)) γ⁻¹ n (-m) x y := by
  unfold realGaborZak
  have H:=gaussianZak_rotate C hγ (x-n) (y+m)
  have H':gaussianZak C γ (-(y+m)) (x-n)=
      Complex.exp (-(2*Real.pi*I*((x-n:ℝ):ℂ)*(y+m)))*
        gaussianZak (C/γ^(1/2:ℂ)) γ⁻¹ (x-n) (y+m) := by
    rw [←H,←mul_assoc,←Complex.exp_add]
    rw [show -(2*Real.pi*I*((x-n:ℝ):ℂ)*(y+m))+2*Real.pi*I*((x-n:ℝ):ℂ)*((y+m:ℝ):ℂ)=0 by push_cast;ring,Complex.exp_zero,one_mul]
  rw [show -y-m=-(y+m) by ring,show y- -m=y+m by ring,H']
  simp only [Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_add]
  rw [←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add]
  congr 1
  ring

/-- Actual unitary corresponding to the symplectic quarter-turn,
with exact action on all real Gaussian time-frequency centers. -/
theorem rotation_actual_atom (C:ℂ){γ:ℂ}(hγ:0<γ.re)(m n:ℝ):
    actualZakRotation (realGaborAtom C hγ m n) =
      Complex.exp (2*Real.pi*I*m*n) • realGaborAtom (C/γ^(1/2:ℂ)) (γ:=γ⁻¹)
        (gamma_inv_re_positive hγ) n (-m) := by
  let a:=realGaborAtom C hγ m n
  let a':=realGaborAtom (C/γ^(1/2:ℂ)) (γ:=γ⁻¹) (gamma_inv_re_positive hγ) n (-m)
  let ω:=Complex.exp (2*Real.pi*I*m*n)
  apply actualZak.injective
  rw [map_smul]
  apply Lp.ext
  have hA:=actualZak_real_gabor_ae C hγ m n
  have hA':=actualZak_real_gabor_ae (C/γ^(1/2:ℂ)) (gamma_inv_re_positive hγ) n (-m)
  filter_upwards [actualZakRotation_ae a,rotCircle_measurePreserving.quasiMeasurePreserving.ae hA,hA',Lp.coeFn_smul ω (actualZak a')] with z h1 h2 h3 h4
  rw [h1,h2,h4]
  change rotPhase z*realGaborZak C γ m n (intRep 0 (-z 1)) (intRep 0 (z 0)) =
      ω*actualZak a' z
  rw [h3]
  change _=ω*realGaborZak (C/γ^(1/2:ℂ)) γ⁻¹ n (-m) (intRep 0 (z 0)) (intRep 0 (z 1))
  rw [←realGaborZak_rotate C hγ m n]
  rw [rotPhase]
  push_cast
  rw [show 2*Real.pi*I*(intRep 0 (z 0):ℂ)*((intRep 0 (z 1):ℂ)+rotCorrection (z 1))=
      2*Real.pi*I*(intRep 0 (z 0):ℂ)*intRep 0 (z 1)+2*Real.pi*I*(intRep 0 (z 0):ℂ)*rotCorrection (z 1) by ring,
      Complex.exp_add,mul_assoc,←realGaborZak_rotCorrection]

end
end R366
