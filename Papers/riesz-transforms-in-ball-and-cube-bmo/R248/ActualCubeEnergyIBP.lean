import R248.ActualCubeFlux

/-! Physical heat energy identity at each positive time, with actual
coordinate integrations by parts and bounds justified by the Gaussian
weight. The time integration is handled separately. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeEnergy_IBP_coordinate {n:ℕ} {t:ℝ} (ht:0<t) (i:Fin (n+1))
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    ∫ x,2*cubePosterior t q x*R245.heatR_D2 t (cubeInput q) i x-
      (cubePosterior t q x)^2*R245.heatR_D2 t cubeUniform i x=
        -2*(∫ x,cubeDensity t x*(cubePostD t q i x)^2):=by
  let m:=cubePosterior t q
  let w:=cubeDensity (d:=n+1) t
  let f1:=R245.heatR_DK t (cubeInput q) i
  let f2:=R245.heatR_D2 t (cubeInput q) i
  let w1:=R245.heatR_DK t (cubeUniform (d:=n+1)) i
  let w2:=R245.heatR_D2 t (cubeUniform (d:=n+1)) i
  let md:=cubePostD t q i
  have h1:CoordDeriv i f1 f2:=fun x=>R245.heatR_second_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x i
  have hU:∀ y:R245.HeatSpace (n+1),|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have h2:CoordDeriv i w1 w2:=fun x=>R245.heatR_second_kernel_deriv t ht (cubeUniform_measurable _) 1 zero_le_one hU x i
  have hm:=cubePosterior_coord_deriv ht i hq hM hb
  have hmg:=cubePosterior_growth ht hq hM hb
  have hdg:=cubePostD_growth ht i hq hM hb
  have hF:=cubeFlux_growth ht i hq hM hb
  have hS:=cubeScore_growth (d:=n+1) ht i
  have hf1:f1=fun x=>w x*cubeFlux t q i x:=cubeNumerator_DK ht i hq hM hb
  have hf2:f2=fun x=>w x*(cubeScore t i x*cubeFlux t q i x+cubeFluxD t q i x):=cubeNumerator_D2 ht i hq hM hb
  have hw1:w1=fun x=>w x*cubeScore t i x:=cubeUniform_DK ht i
  have hw2:w2=fun x=>w x*(cubeScore t i x^2-posteriorCurvature t (x i)):=cubeUniform_D2 ht i
  have hIA:Integrable (fun x=>m x*f2 x):=by
    rw [hf2]
    apply ((hmg.mul (cubeNumerator_D2_growth ht i hq hM hb)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [m,w];ring
  have hIB:Integrable (fun x=>md x*f1 x):=by
    rw [hf1]
    apply ((hdg.mul hF).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [md,w];ring
  have hIC:Integrable (fun x=>m x*f1 x):=by
    rw [hf1]
    apply ((hmg.mul hF).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [m,w];ring
  have hJA:Integrable (fun x=>m x^2*w2 x):=by
    rw [hw2]
    apply (((hmg.mul hmg).mul (cubeUniform_D2_growth ht i)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [m,w];ring
  have hJB:Integrable (fun x=>2*m x*md x*w1 x):=by
    rw [hw1]
    apply ((((hmg.mul hdg).mul hS).integrable (by decide) ht).const_mul 2).congr
    exact Eventually.of_forall fun x=>by dsimp [m,md,w];ring
  have hJC:Integrable (fun x=>m x^2*w1 x):=by
    rw [hw1]
    apply (((hmg.mul hmg).mul hS).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [m,w];ring
  have H1:=coord_global_IBP i hm h1 hIA hIB hIC
  have H2:=coord_global_IBP i (coordDeriv_sq hm) h2 hJA hJB hJC
  change (∫ x,2*m x*f2 x-m x^2*w2 x)=_
  have hIA2:Integrable (fun x=>2*m x*f2 x):=by
    apply (hIA.const_mul 2).congr
    exact Eventually.of_forall fun x=>by dsimp only;ring
  change (∫ x,m x*f2 x)= -∫ x,md x*f1 x at H1
  change (∫ x,m x^2*w2 x)= -∫ x,2*m x*md x*w1 x at H2
  rw [integral_sub hIA2 hJA,show (∫ x,2*m x*f2 x)=2*∫ x,m x*f2 x by
    rw [←integral_const_mul];apply integral_congr_ae;exact Eventually.of_forall fun x=>by dsimp only;ring,H1,H2]
  have H3:(2*(-∫ x,md x*f1 x))-(-∫ x,2*m x*md x*w1 x)=
      ∫ x,-2*(md x*f1 x)+2*m x*md x*w1 x:=by
    rw [integral_add (hIB.const_mul (-2)) hJB,integral_const_mul]
    ring
  rw [H3,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    rw [hf1,hw1]
    unfold cubeFlux
    dsimp [m,md,w]
    ring

def cubeEnergyTimeDerivative {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ:=
    2*cubePosterior t q x*R245.heatR_Dt t (cubeInput q) x-
      (cubePosterior t q x)^2*R245.heatR_Dt t cubeUniform x

theorem cubeEnergy_derivative_integral {n:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    ∫ x,cubeEnergyTimeDerivative t q x=
       -2*∑ i:Fin (n+1),∫ x,cubeDensity t x*(cubePostD t q i x)^2:=by
  have hU:∀ y:R245.HeatSpace (n+1),|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have hq' :=cubeInput_abs_le hM hb
  have hqD:∀ x:R245.HeatSpace (n+1),R245.heatR_Dt t (cubeInput q) x=∑ i,R245.heatR_D2 t (cubeInput q) i x:=
    fun x=>R245.heatR_Dt_sum_D2 t ht (cubeInput_measurable hq) M hM hq' x
  have hUD:∀ x:R245.HeatSpace (n+1),R245.heatR_Dt t cubeUniform x=∑ i,R245.heatR_D2 t cubeUniform i x:=
    fun x=>R245.heatR_Dt_sum_D2 t ht (cubeUniform_measurable _) 1 zero_le_one hU x
  have hF:∀ x:R245.HeatSpace (n+1),cubeEnergyTimeDerivative t q x=
      ∑ i:Fin (n+1),(2*cubePosterior t q x*R245.heatR_D2 t (cubeInput q) i x-
        (cubePosterior t q x)^2*R245.heatR_D2 t cubeUniform i x):=by
    intro x
    unfold cubeEnergyTimeDerivative
    rw [hqD,hUD,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have hm:=cubePosterior_growth ht hq hM hb
  have hI (i:Fin (n+1)):Integrable (fun x=>2*cubePosterior t q x*R245.heatR_D2 t (cubeInput q) i x-
        (cubePosterior t q x)^2*R245.heatR_D2 t cubeUniform i x):=by
    have h1:Integrable (fun x=>2*cubePosterior t q x*R245.heatR_D2 t (cubeInput q) i x):=by
      rw [cubeNumerator_D2 ht i hq hM hb]
      apply (((hm.mul (cubeNumerator_D2_growth ht i hq hM hb)).integrable (by decide) ht).const_mul 2).congr
      exact Eventually.of_forall fun x=>by dsimp only;ring
    have h2:Integrable (fun x=>(cubePosterior t q x)^2*R245.heatR_D2 t cubeUniform i x):=by
      rw [cubeUniform_D2 ht i]
      apply (((hm.mul hm).mul (cubeUniform_D2_growth ht i)).integrable (by decide) ht).congr
      exact Eventually.of_forall fun x=>by dsimp only;ring
    exact h1.sub h2
  simp_rw [hF]
  rw [integral_finset_sum _ (fun i _=>hI i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact cubeEnergy_IBP_coordinate ht i hq hM hb

end
end R248.Actual
