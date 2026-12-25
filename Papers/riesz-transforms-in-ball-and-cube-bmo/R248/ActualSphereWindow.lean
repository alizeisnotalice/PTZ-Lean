import R248.ActualSphereCoordinateDensity
namespace R248.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000
local instance WnormalProb:IsProbabilityMeasure sphereNormal:=by unfold sphereNormal;infer_instance
local instance WnormalPiProb (d:ℕ):IsProbabilityMeasure (sphereNormalPi d):=by unfold sphereNormalPi;infer_instance
local instance WsphereProb {d:ℕ} [Fact (0<d)] : IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out

def sphereGaussianGood (n:ℕ):Set (R245.HeatSpace n):={x| |R245.radiusSq x-(n:ℝ)|≤(n:ℝ)/2}

lemma sphereRadius_centered_integrable (n:ℕ):
    Integrable (fun x:R245.HeatSpace n=>(R245.radiusSq x-(n:ℝ))^2) (sphereNormalPi n):=by
  have he:(fun x:R245.HeatSpace n=>(R245.radiusSq x-(n:ℝ))^2)=
      fun x=>∑ i:Fin n,∑ j:Fin n,(x i^2-1)*(x j^2-1):=by
    funext x
    unfold R245.radiusSq
    rw [←Finset.sum_mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,pow_two]
  rw [he]
  exact integrable_finset_sum _ (fun i hi=>integrable_finset_sum _ (fun j hj=>sphereNormalPi_centered_sq_cross_integrable i j))

lemma sphereGaussianGood_measurable (n:ℕ):MeasurableSet (sphereGaussianGood n):=by
  unfold sphereGaussianGood R245.radiusSq
  exact measurableSet_le (by fun_prop) measurable_const
lemma sphereGaussianGood_mass {n:ℕ} (hn:16≤n):
    (1/2:ℝ)≤(sphereNormalPi n).real (sphereGaussianGood n) :=by
  have hnr: (16:ℝ)≤n:=by exact_mod_cast hn
  have hn0:0<(n:ℝ):=by linarith
  let μ:=sphereNormalPi n
  let S:=sphereGaussianGood n
  let g: R245.HeatSpace n→ℝ:=fun x=>(R245.radiusSq x-(n:ℝ))^2/((n:ℝ)/2)^2
  have hgi:Integrable g μ:=(sphereRadius_centered_integrable n).div_const _
  have hg:∀ x∈Sᶜ,1≤g x:=by
    intro x hx
    unfold S sphereGaussianGood at hx
    have hx1: (n:ℝ)/2 < |R245.radiusSq x-(n:ℝ)|:=lt_of_not_ge hx
    apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0<(n:ℝ)/2))).mpr
    have hh:=pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)/2) hx1.le 2
    rw [sq_abs] at hh
    simpa [one_mul,g] using hh
  have hbad:=hgi.measure_le_integral (Eventually.of_forall (fun x=>by dsimp [g];positivity)) hg
  have hge:(∫ x,g x ∂μ)=8/(n:ℝ):=by
    unfold g μ
    rw [integral_div,sphereNormalPi_radius_variance]
    field_simp [hn0.ne']
    ring
  rw [hge] at hbad
  have hbadR:(μ (Sᶜ)).toReal≤8/(n:ℝ):=by
    simpa [ENNReal.toReal_ofReal (show 0≤8/(n:ℝ) by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  have hsum:=measure_add_measure_compl (μ:=μ) (sphereGaussianGood_measurable n)
  change μ S+μ Sᶜ=μ univ at hsum
  rw [measure_univ] at hsum
  have ha:=congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),ENNReal.toReal_one] at ha
  have hb:8/(n:ℝ)≤1/2:=(div_le_iff₀ hn0).mpr (by linarith)
  change (1/2:ℝ)≤(μ S).toReal
  linarith

lemma sphereGaussianGood_radius {n:ℕ} (hn:1≤n) (x:R245.HeatSpace n)
    (hx:x∈sphereGaussianGood n):
    Real.sqrt ((n+1:ℕ):ℝ)/2≤Real.sqrt (R245.radiusSq x) ∧
      Real.sqrt (R245.radiusSq x)≤2*Real.sqrt ((n+1:ℕ):ℝ) ∧ 0<Real.sqrt (R245.radiusSq x):=by
  change |R245.radiusSq x-(n:ℝ)|≤(n:ℝ)/2 at hx
  have h:=abs_le.mp hx
  have hnR:(1:ℝ)≤n:=by exact_mod_cast hn
  have hr:0<R245.radiusSq x:=by linarith [h.1]
  have hD:0≤((n+1:ℕ):ℝ):=by positivity
  have hrd:=Real.sq_sqrt hr.le
  have hDd:=Real.sq_sqrt hD
  push_cast at hDd ⊢
  refine ⟨?_,?_,Real.sqrt_pos.mpr hr⟩
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    nlinarith [h.1]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith [h.2]

/-- The law of a truly uniform spherical coordinate scaled by sqrt(d)
dominates a fixed positive multiple of Lebesgue measure on [-π,π]. -/
theorem sphereScaledCoord_window_lower {d:ℕ} (hd:64≤d) (i:Fin d)
    {f:ℝ→ℝ} (hf:Measurable f) (hfn:∀ z,0≤f z) {M:ℝ} (hM:∀ z,‖f z‖≤M):
    (sphereDensityConst/2)*(∫ z in Icc (-Real.pi) Real.pi,f z)≤
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:d≠0)
  have hD:64≤((n+1:ℕ):ℝ):=by exact_mod_cast hd
  have hGmass:=sphereGaussianGood_mass (n:=n) (by omega)
  rw [←sphereGaussCoord_direction_law_measurable (by omega) i hf hM,sphereGaussCoordProb_eq_pi]
  let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i
  let H:ℝ×R245.HeatSpace n→ℝ := fun xy=>f (sphereZMap ((n+1:ℕ):ℝ) (Real.sqrt (R245.radiusSq xy.2)) xy.1)
  have hE:MeasurePreserving E (sphereNormalPi (n+1)) (sphereNormal.prod (sphereNormalPi n)) :=
    measurePreserving_piFinSuccAbove (fun _=>sphereNormal) i
  have hEq:∀ x:R245.HeatSpace (n+1),
    H (E x)=f (Real.sqrt ((n+1:ℕ):ℝ)*x i/Real.sqrt (R245.radiusSq x)):=by
    intro x
    unfold H sphereZMap E
    have hE1:(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i x).1=x i:=rfl
    have hE2:∀ j:Fin n,(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i x).2 j=x (i.succAbove j):=fun _=>rfl
    rw [hE1,Real.sq_sqrt (by unfold R245.radiusSq;positivity)]
    congr 3
    unfold R245.radiusSq
    rw [i.sum_univ_succAbove]
    simp_rw [hE2]
  simp_rw [←hEq]
  rw [hE.integral_comp E.measurableEmbedding]
  have hHm:Measurable H:=by
    unfold H sphereZMap R245.radiusSq
    apply hf.comp
    fun_prop
  have hHi:Integrable H (sphereNormal.prod (sphereNormalPi n)):=
    (integrable_const (μ:=sphereNormal.prod (sphereNormalPi n)) M).mono' hHm.aestronglyMeasurable
      (Eventually.of_forall (fun xy=>hM _))
  rw [integral_prod_symm H hHi]
  let C:=sphereDensityConst*(∫ z in Icc (-Real.pi) Real.pi,f z)
  have hC:0≤C:=mul_nonneg sphereDensityConst_pos.le (setIntegral_nonneg measurableSet_Icc (fun z _=>hfn z))
  have hInner:∀ y:R245.HeatSpace n,
      (sphereGaussianGood n).indicator (fun _=>C) y≤∫ x,H (x,y) ∂sphereNormal:=by
    intro y
    by_cases hy:y∈sphereGaussianGood n
    · have hR:=sphereGaussianGood_radius (by omega) y hy
      rw [indicator_of_mem hy]
      exact sphereZMap_normal_lower hD hR.2.2 hR.1 hR.2.1 hf hfn hM
    · rw [indicator_of_not_mem hy]
      exact integral_nonneg (fun x=>hfn _)
  have hInt:=integral_mono
    ((integrable_const (μ:=sphereNormalPi n) C).indicator (sphereGaussianGood_measurable n))
    hHi.integral_prod_right hInner
  rw [integral_indicator (sphereGaussianGood_measurable n),setIntegral_const,smul_eq_mul] at hInt
  change _≤∫ y,∫ x,H (x,y) ∂sphereNormal ∂sphereNormalPi n
  calc
    _=(1/2:ℝ)*C:=by unfold C;ring
    _≤(sphereNormalPi n).real (sphereGaussianGood n)*C:=mul_le_mul_of_nonneg_right hGmass hC
    _≤_:=hInt

#print axioms sphereScaledCoord_window_lower
end
end R248.Actual
