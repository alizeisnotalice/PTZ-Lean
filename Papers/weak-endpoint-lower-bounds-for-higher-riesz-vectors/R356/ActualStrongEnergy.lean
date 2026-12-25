import R356.ActualStrongPointwise
import R356.ActualStrongArithmetic
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

def strongRadialTail (d:ℕ) (p R:ℝ) (x:Space d):ℝ:=
  (Ioi R).indicator (fun r=>r^(-(d:ℝ)*p)) ‖x‖

theorem strongRadialTail_integrable {d:ℕ} (hd:0<d) {p R:ℝ} (hp:1<p) (hR:0<R):
    Integrable (strongRadialTail d p R):=by
  let g:ℝ→ℝ:=(Ioi R).indicator (fun r=>r^(-(d:ℝ)*p))
  have hExp:(d:ℝ)-1-(d:ℝ)*p< -1:=by nlinarith [show 0<(d:ℝ) by positivity]
  have hI:IntegrableOn ((Ioi R).indicator (fun r=>r^((d:ℝ)-1-(d:ℝ)*p))) (Ioi 0):=by
    rw [←integrable_indicator_iff measurableSet_Ioi,indicator_indicator,inter_eq_right.mpr (Ioi_subset_Ioi hR.le),integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt hExp hR
  apply radial_integrable hd (g:=g) ((measurable_id.pow_const _).indicator measurableSet_Ioi)
  apply hI.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases h:r∈Ioi R
  · simp only [g,indicator_of_mem h]
    rw [←Real.rpow_natCast,←Real.rpow_add hr,Nat.cast_sub (by omega:1≤d)]
    push_cast
    congr 1;ring
  · simp [g,indicator_of_notMem h]

theorem strongRadialTail_integral {d:ℕ} (hd:0<d) {p R:ℝ} (hp:1<p) (hR:0<R):
    ∫ x:Space d,strongRadialTail d p R x =
      R248.Actual.sphereArea d*(R^(-(d:ℝ)*(p-1))/((d:ℝ)*(p-1))):=by
  rw [sphere_polar_integral_radial_first hd (strongRadialTail_integrable hd hp hR)]
  have hE:(∫ r in Ioi (0:ℝ),r^(d-1)*∫ u:UnitSphere d,strongRadialTail d p R (r • u.1) ∂sphereSurface d)=
      ∫ r in Ioi (0:ℝ),R248.Actual.sphereArea d*((Ioi R).indicator (fun t=>t^((d:ℝ)-1-(d:ℝ)*p)) r):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr':0<r:=hr
    change r^(d-1)*(∫ u:UnitSphere d,strongRadialTail d p R (r • u.1) ∂sphereSurface d)=_
    simp_rw [strongRadialTail,norm_smul,Real.norm_eq_abs,abs_of_pos hr',sphere_unit_norm,mul_one,integral_const,smul_eq_mul]
    by_cases h:r∈Ioi R
    · rw [indicator_of_mem h,indicator_of_mem h,←mul_assoc,mul_comm (r^(d-1)),mul_assoc,
        ←Real.rpow_natCast,←Real.rpow_add hr',Nat.cast_sub (by omega:1≤d)]
      push_cast
      congr 2;ring
    · simp [indicator_of_notMem h]
  rw [hE,integral_const_mul,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hR.le),R356.radial_Lp_integral hd hp hR]

lemma ballVolumeReal_eq {d:ℕ} (hd:0<d):
    volume.real (closedBall (0:Space d) 1)=R248.Actual.sphereArea d/d:=by
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  rw [R248.Actual.sphereArea_eq]
  have hEq:volume (closedBall (0:Space d) 1)=volume (ball (0:Space d) 1):=by
    rw [EuclideanSpace.volume_closedBall,EuclideanSpace.volume_ball]
  unfold Measure.real
  rw [hEq]
  field_simp [show (d:ℝ)≠0 by positivity]

/-- The actual Lp output energy of the unit-ball input is at least the
claimed radial expression for each of V, M, and the separate maximal
operator. The pointwise receiver is supplied by the actual convolution. -/
theorem fixedDim_strong_energy {d k:ℕ} [Fact (0<d)] (hd:3≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k))
    {p:ℝ} (hp:1<p) (T:(Space d→ℝ)→Space d→ℝ≥0∞)
    (hT:∀ x, strongRadius k≤‖x‖→ENNReal.ofReal ‖ballConv k (harmY b) x‖≤T (ballTest d) x):
    ENNReal.ofReal ((R356.weakLowerBound d k/2)^p*volume.real (closedBall (0:Space d) 1)*
      (strongRadius k)^(-(d:ℝ)*(p-1))/(p-1))≤∫⁻ x,T (ballTest d) x^p:=by
  have hC:0<R356.weakLowerBound d k/2:=div_pos (R356.weakLowerBound_pos (by omega:1≤d) hk) (by norm_num)
  have hp0:0<p:=zero_lt_one.trans hp
  have hInt:Integrable (fun x:Space d=>(R356.weakLowerBound d k/2)^p*strongRadialTail d p (strongRadius k) x):=
    (strongRadialTail_integrable Fact.out hp (strongRadius_pos k)).const_mul _
  have hNN:∀ x:Space d,0≤(R356.weakLowerBound d k/2)^p*strongRadialTail d p (strongRadius k) x:=by
    intro x;apply mul_nonneg (Real.rpow_nonneg hC.le _)
    unfold strongRadialTail
    exact indicator_nonneg (fun t ht=>Real.rpow_nonneg (le_of_lt ((strongRadius_pos k).trans ht)) _) _
  have hEq:((R356.weakLowerBound d k/2)^p*volume.real (closedBall (0:Space d) 1)*
      (strongRadius k)^(-(d:ℝ)*(p-1))/(p-1))=
      ∫ x:Space d,(R356.weakLowerBound d k/2)^p*strongRadialTail d p (strongRadius k) x:=by
    rw [integral_const_mul,strongRadialTail_integral Fact.out hp (strongRadius_pos k),ballVolumeReal_eq Fact.out]
    field_simp [show (d:ℝ)≠0 by positivity,sub_ne_zero.mpr hp.ne'];ring
  rw [hEq,ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNN)]
  apply lintegral_mono
  intro x
  by_cases hx:strongRadius k<‖x‖
  · have h:=ballConv_norm_lower hd hk b x hx.le
    have hE:ENNReal.ofReal (R356.weakLowerBound d k/2*‖x‖^(-(d:ℝ)))≤T (ballTest d) x:=
      (ENNReal.ofReal_le_ofReal h).trans (hT x hx.le)
    have hpE:=ENNReal.rpow_le_rpow hE hp0.le
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)) hp0.le,
      Real.mul_rpow hC.le (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_mul (norm_nonneg _)] at hpE
    simpa [strongRadialTail,indicator_of_mem (Set.mem_Ioi.mpr hx)] using hpE
  · simp [strongRadialTail,indicator_of_notMem (show ‖x‖∉Ioi (strongRadius k) from hx)]

lemma ballConv_le_all {d k:ℕ} [Fact (0<d)] (hd:3≤d) (hk:0<k) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (x:Space d) (hx:strongRadius k≤‖x‖):
    ENNReal.ofReal ‖ballConv k (harmY b) x‖≤higherV k (harmY b) (ballTest d) x ∧
    ENNReal.ofReal ‖ballConv k (harmY b) x‖≤higherM k (harmY b) (ballTest d) x ∧
    ENNReal.ofReal ‖ballConv k (harmY b) x‖≤higherSep k (harmY b) (ballTest d) x:=by
  have hR:1<‖x‖:=(by norm_num : (1:ℝ)<3).trans_le ((strongRadius_ge_three k).trans hx)
  have hV:ENNReal.ofReal ‖ballConv k (harmY b) x‖=higherV k (harmY b) (ballTest d) x:=by
    rw [higherV,ballPV_eq_conv _ _ hR]
  have hM:ENNReal.ofReal ‖ballConv k (harmY b) x‖≤higherM k (harmY b) (ballTest d) x:=by
    let ε:ℝ:=(‖x‖-1)/2
    rw [←ballTrunc_eq_conv k (harmY b) (x:=x) (ε:=ε) (by unfold ε;linarith)]
    exact higherM_ge_trunc k (harmY b) (ballTest d) (by unfold ε;linarith) x
  exact ⟨hV.le,hM,hM.trans (higherM_le_sep k (harmY b) (ballTest d) x)⟩

lemma fixedDim_strong_root (p D R B d:ℝ) (hp:1<p) (hD:0<D) (hR:0<R) (hB:0≤B):
    ((ENNReal.ofReal ((D/2)^p*B*R^(-d*(p-1))/(p-1)))^(1/p:ℝ))=
      ENNReal.ofReal ((1/2)*D*(p-1)^(-(1/p))*R^(-d*(p-1)/p))*ENNReal.ofReal B^(1/p:ℝ):=by
  have hp0:0<p:=zero_lt_one.trans hp
  have hu:0<p-1:=sub_pos.mpr hp
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  rw [ENNReal.ofReal_rpow_of_nonneg hB (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow (by positivity) hu.le,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hB,←Real.rpow_mul (by positivity),←Real.rpow_mul hR.le,
    show p*(1/p)=1 by field_simp [hp0.ne'],Real.rpow_one,
    show -d*(p-1)*(1/p)=-d*(p-1)/p by ring,Real.rpow_neg hu.le]
  ring

/-- Proposition 5.1 as a concrete actual test-function norm inequality.
The denominator is the true Lp norm of the unit-ball indicator
(volume to the power 1/p). Each output is the exact physical operator. -/
theorem paper_proposition_5_1 (k:ℕ) (hk:0<k):
    ∃ c>0,∀ p:ℝ,1<p→p≤1+1/(max 2 k:ℝ)→
      ∃ d:ℕ,max 2 k≤d ∧ ∃ (hd:3≤d),∀ (ι:Type) [Fintype ι]
        (b:letI:Fact (0<d):=⟨by omega⟩;OrthonormalBasis ι ℝ (sphereHarmonicImage d k)),
        letI:Fact (0<d):=⟨by omega⟩
        let Q:=ENNReal.ofReal (c*(p-1)^(-(k:ℝ)/2))*((volume (closedBall (0:Space d) 1))^(1/p:ℝ))
        Q≤(∫⁻ x,higherV k (harmY b) (ballTest d) x^p)^(1/p:ℝ) ∧
        Q≤(∫⁻ x,higherM k (harmY b) (ballTest d) x^p)^(1/p:ℝ) ∧
        Q≤(∫⁻ x,higherSep k (harmY b) (ballTest d) x^p)^(1/p:ℝ):=by
  obtain ⟨c,hc,hChoose⟩:=R356.strong_scalar_dimension_choice k hk (Rk:=strongRadius k)
    ((by norm_num: (2:ℝ)<3).trans_le (strongRadius_ge_three k))
  refine ⟨c,hc,?_⟩
  intro p hp hpU
  obtain ⟨d,hdK,hd3,hD⟩:=hChoose p hp hpU
  refine ⟨d,hdK,hd3,?_⟩
  intro ι hι b
  letI:Fact (0<d):=⟨by omega⟩
  dsimp only
  have hVol:ENNReal.ofReal (volume.real (closedBall (0:Space d) 1))=volume (closedBall (0:Space d) 1):=
    ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_ne_top
  have hB:∀ T:(Space d→ℝ)→Space d→ℝ≥0∞,(∀ x,strongRadius k≤‖x‖→
      ENNReal.ofReal ‖ballConv k (harmY b) x‖≤T (ballTest d) x)→
      ENNReal.ofReal (c*(p-1)^(-(k:ℝ)/2))*volume (closedBall (0:Space d) 1)^(1/p:ℝ)≤
      (∫⁻ x,T (ballTest d) x^p)^(1/p:ℝ):=by
    intro T hT
    have hE:=ENNReal.rpow_le_rpow (fixedDim_strong_energy hd3 hk b hp T hT) (by positivity : (0:ℝ)≤1/p)
    rw [fixedDim_strong_root p _ _ _ _ hp (R356.weakLowerBound_pos (by omega:1≤d) hk)
      (strongRadius_pos k) (by positivity),hVol] at hE
    exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hD) _).trans hE
  exact ⟨hB _ (fun x hx=>(ballConv_le_all hd3 hk b x hx).1),
    hB _ (fun x hx=>(ballConv_le_all hd3 hk b x hx).2.1),
    hB _ (fun x hx=>(ballConv_le_all hd3 hk b x hx).2.2)⟩

#print axioms paper_proposition_5_1
end
end R356.Actual
