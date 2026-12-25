import R248.ActualBallUpperSlice
import R248.ActualCubeEndpoint
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def physicalBallExterior (d:ℕ):Set (Space d):=(closedBall (0:Space d) (1+1/(d:ℝ)))ᶜ
lemma physicalBallExterior_measurable (d:ℕ):MeasurableSet (physicalBallExterior d):=measurableSet_closedBall.compl

lemma affine_ball_exterior_membership {d:ℕ} (c:Space d) {r:ℝ} (hr:0<r) (x:Space d):
    c+r • x∉geometricRegion .ball c (r*(1+1/(d:ℝ))) ↔ x∈physicalBallExterior d:=by
  change ¬dist (c+r • x) c≤r*(1+1/(d:ℝ)) ↔ ¬dist x (0:Space d)≤1+1/(d:ℝ)
  rw [dist_eq_norm,dist_zero_right,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_le_mul_left hr]

theorem normalized_ball_affine_exterior_lintegral {d:ℕ}
    (f:Fin d→Space d→ℂ) (hf:∀ i,Measurable (f i)) (c:Space d) {r:ℝ} (hr:0<r):
    ∫⁻ x in (geometricRegion .ball c (r*(1+1/(d:ℝ))))ᶜ,ENNReal.ofReal
        ‖∑ i,convolution (classicalKernel i) (f i) x‖=
      ∫⁻ x in physicalBallExterior d,ENNReal.ofReal
        ‖∑ i,convolution (classicalKernel i) (affineScaled (f i) c r) x‖:=by
  let T:=geometricRegion .ball c (r*(1+1/(d:ℝ)))
  let H:=fun x:Space d=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖
  have hm:Measurable H:=(Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (hf i))).norm.ennreal_ofReal
  have hT:MeasurableSet T:=(geometricRegion_closed .ball c _).measurableSet
  have Hm:Measurable (Tᶜ.indicator H):=hm.indicator hT.compl
  have hAff:=affine_lintegral (Tᶜ.indicator H) Hm c hr
  have hEq:∀ x:Space d,
       (physicalBallExterior d).indicator
        (fun y=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (affineScaled (f i) c r) y‖) x=
      ENNReal.ofReal (r^d)*((Tᶜ.indicator H) (c+r • x)):=by
    intro x
    have Ht:=affine_ball_exterior_membership c hr x
    by_cases hx:x∈physicalBallExterior d
    · have hx':c+r • x∈Tᶜ:=Ht.mpr hx
      simp only [indicator_of_mem hx,indicator_of_mem hx']
      have he:∀ i:Fin d,convolution (classicalKernel i) (affineScaled (f i) c r) x=
          (r^d:ℝ) • convolution (classicalKernel i) (f i) (c+r • x):=fun i=>convolution_affine_scaled i (f i) c x hr
      simp_rw [he,←Finset.smul_sum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le _),ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      rfl
    · have hx':c+r • x∉Tᶜ:=fun h=>hx (Ht.mp h)
      simp [hx,hx']
  rw [←lintegral_indicator hT.compl,←lintegral_indicator (physicalBallExterior_measurable d)]
  change (∫⁻ x,Tᶜ.indicator H x)=_
  have Hcomp:Measurable (fun x:Space d=>(Tᶜ.indicator H) (c+r • x)):=Hm.comp (measurable_const.add (measurable_const.smul measurable_id))
  simp_rw [hEq]
  rw [lintegral_const_mul _ Hcomp,hAff,←mul_assoc]
  rw [←ENNReal.ofReal_mul (pow_nonneg hr.le _),mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),ENNReal.ofReal_one,one_mul]

lemma ball_unit_separation {d:ℕ} (hd:0<d) {x:Space d} (hx:x∈physicalBallExterior d)
    {y:Space d} (hy:‖y‖≤1):1/(d:ℝ)≤‖x-y‖:=by
  have hx':1+1/(d:ℝ)<‖x‖:=by
    exact lt_of_not_ge (fun h=>hx (by simpa [physicalBallExterior,mem_closedBall,dist_eq_norm] using h))
  have h:=norm_sub_norm_le x y
  linarith

def ballRealComponent {d:ℕ} (Q:Space d→Space d) (i:Fin d) (y:Space d):ℂ:=(Q y i:ℂ)
lemma ballRealComponent_measurable {d:ℕ} {Q:Space d→Space d} (hQ:Measurable Q) (i:Fin d):
    Measurable (ballRealComponent Q i):=Complex.continuous_ofReal.measurable.comp ((EuclideanSpace.proj i).continuous.measurable.comp hQ)
lemma ballRealComponent_integrable {d:ℕ} {Q:Space d→Space d} (hQ:Measurable Q) (hi:Integrable Q) (i:Fin d):
    Integrable (ballRealComponent Q i):=by
  apply hi.norm.mono' (ballRealComponent_measurable hQ i).aestronglyMeasurable
  exact Eventually.of_forall (fun y=>by simpa [ballRealComponent,Complex.norm_real] using PiLp.norm_apply_le (Q y) i)

lemma ballRealComponent_separated {d:ℕ} (hd:0<d) {Q:Space d→Space d}
    (hSupp:∀ y,1<‖y‖→Q y=0) {x:Space d} (hx:x∈physicalBallExterior d) (i:Fin d):
    ∀ y,ballRealComponent Q i y≠0→1/(d:ℝ)≤‖x-y‖:=by
  intro y hy
  have hy1:‖y‖≤1:=le_of_not_gt (fun h=>hy (by unfold ballRealComponent;rw [hSupp y h];rfl))
  exact ball_unit_separation hd hx hy1

/-- The actual real physical vector convolution equals the sum of the
genuine scalar complex-kernel convolutions on the separated exterior. -/
lemma ballPhysical_eq_classical_sum {d:ℕ} (hd:0<d) {Q:Space d→Space d}
    (hQ:Measurable Q) (hI:Integrable Q) (hSupp:∀ y,1<‖y‖→Q y=0)
    (x:Space d) (hx:x∈physicalBallExterior d):
    (ballPhysical Q x:ℂ)=∑ i:Fin d,convolution (classicalKernel i) (ballRealComponent Q i) x:=by
  have hIntegrable (i:Fin d):Integrable (fun y=>classicalKernel i (x-y)*ballRealComponent Q i y):=
    classical_convolution_integrand (ballRealComponent_integrable hQ hI i)
      (ballRealComponent_measurable hQ i) i x (by positivity) (ballRealComponent_separated hd hSupp hx i)
  have hSum:∀ y:Space d,((⟪Q y,ballVectorKernel (x-y)⟫_ℝ:ℝ):ℂ)=
    ∑ i:Fin d,classicalKernel i (x-y)*ballRealComponent Q i y:=by
    intro y
    rw [PiLp.inner_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [RCLike.inner_apply,ballVectorKernel_coord]
    have hReal:((classicalKernel i (x-y)).re:ℂ)=classicalKernel i (x-y):=by
      unfold classicalKernel
      exact Complex.ofReal_re _ ▸ rfl
    unfold ballRealComponent
    simp only [RCLike.conj_to_real,Complex.ofReal_mul]
    rw [hReal]
  unfold ballPhysical
  rw [←integral_complex_ofReal]
  simp_rw [hSum]
  rw [integral_finset_sum _ (fun i _=>hIntegrable i)]
  simp_rw [convolution_commute_source]

lemma ball_complex_sum_split {d:ℕ} (hd:0<d) {Qr Qi:Space d→Space d}
    (hQr:Measurable Qr) (hQi:Measurable Qi) (hIr:Integrable Qr) (hIi:Integrable Qi)
    (hSr:∀ y,1<‖y‖→Qr y=0) (hSi:∀ y,1<‖y‖→Qi y=0)
    {f:Fin d→Space d→ℂ} {V:ℝ} (hV:0<V)
    (hf:∀ i y,f i y=(V⁻¹:ℝ) • (ballRealComponent Qr i y+Complex.I*ballRealComponent Qi i y))
    (x:Space d) (hx:x∈physicalBallExterior d):
    ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖≤V⁻¹*(|ballPhysical Qr x|+|ballPhysical Qi x|):=by
  have hIR (i:Fin d):Integrable (fun y=>classicalKernel i (x-y)*ballRealComponent Qr i y):=
    classical_convolution_integrand (ballRealComponent_integrable hQr hIr i) (ballRealComponent_measurable hQr i)
      i x (by positivity) (ballRealComponent_separated hd hSr hx i)
  have hII (i:Fin d):Integrable (fun y=>classicalKernel i (x-y)*ballRealComponent Qi i y):=
    classical_convolution_integrand (ballRealComponent_integrable hQi hIi i) (ballRealComponent_measurable hQi i)
      i x (by positivity) (ballRealComponent_separated hd hSi hx i)
  have hEq:∀ i:Fin d,convolution (classicalKernel i) (f i) x=
      (V⁻¹:ℝ) • (convolution (classicalKernel i) (ballRealComponent Qr i) x+
        Complex.I*convolution (classicalKernel i) (ballRealComponent Qi i) x):=by
    intro i
    simp_rw [convolution_commute_source,hf]
    have hE:∀ y:Space d,classicalKernel i (x-y)*((V⁻¹:ℝ) • (ballRealComponent Qr i y+Complex.I*ballRealComponent Qi i y))=
        (V⁻¹:ℝ) • ((classicalKernel i (x-y)*ballRealComponent Qr i y)+Complex.I*(classicalKernel i (x-y)*ballRealComponent Qi i y)):=by
      intro y
      simp [Complex.real_smul]
      ring
    simp_rw [hE,integral_smul]
    rw [integral_add (hIR i) ((hII i).const_mul _),integral_const_mul]
  simp_rw [hEq,←Finset.smul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [←ballPhysical_eq_classical_sum hd hQr hIr hSr x hx,←ballPhysical_eq_classical_sum hd hQi hIi hSi x hx,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hV.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV.le)
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs])

#print axioms normalized_ball_affine_exterior_lintegral
#print axioms ball_complex_sum_split
end
end R248.Actual
