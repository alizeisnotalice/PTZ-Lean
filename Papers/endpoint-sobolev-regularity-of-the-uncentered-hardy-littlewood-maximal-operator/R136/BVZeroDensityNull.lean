import R136.BVContinuityDensity
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma actual_ball_mass_lsc {d:ℕ} (μ:Measure (BVSpace d)) (r:ℝ):
    LowerSemicontinuous (fun x:BVSpace d=>μ (ball x r)):=by
  intro x c hc
  let q:=fun k:ℕ=>r-1/((k:ℝ)+1)
  have hQ:Monotone q:=by
    intro i j hij
    unfold q
    have H: (i:ℝ)+1≤(j:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hij 1
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) H) _
  have hUnion:(⋃ k,ball x (q k))=ball x r:=by
    ext y
    constructor
    · intro hy;obtain ⟨k,hk⟩:=mem_iUnion.mp hy
      exact ball_subset_ball (sub_le_self _ (by positivity)) hk
    · intro hy
      have hy':dist y x<r:=hy
      obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr hy')
      exact mem_iUnion.mpr ⟨k,show dist y x<q k from by unfold q;linarith⟩
  have hM:Monotone (fun k=>ball x (q k)):=fun i j hij=>ball_subset_ball (hQ hij)
  change c<μ (ball x r) at hc
  rw [←hUnion,hM.measure_iUnion] at hc
  obtain ⟨k,hk⟩:=lt_iSup_iff.mp hc
  have hε:0<r-q k:=by unfold q;linarith [show (0:ℝ)<1/((k:ℝ)+1) by positivity]
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  refine hk.trans_le (measure_mono fun z hz=>?_ )
  change dist z y<r
  have H:=dist_triangle z x y
  rw [dist_comm x y] at H
  linarith [show dist z x<q k from hz,show dist y x<r-q k from hy]

def smallDensitySet {d:ℕ} (μ:Measure (BVSpace d)) (n:ℕ) (a R:ℝ):Set (BVSpace d):=
  {x|∀ r:ℝ,0 < r → r < R → μ (ball x r)≤ENNReal.ofReal a*(ENNReal.ofReal r)^n}

lemma smallDensitySet_closed {d:ℕ} (μ:Measure (BVSpace d)) (n:ℕ) (a R:ℝ):
    IsClosed (smallDensitySet μ n a R):=by
  have H:smallDensitySet μ n a R=⋂ r:{r:ℝ//0<r ∧ r<R},
    {x:BVSpace d|μ (ball x r.1)≤ENNReal.ofReal a*(ENNReal.ofReal r.1)^n}:=by
    ext x
    simp only [smallDensitySet,mem_setOf_eq,mem_iInter,Subtype.forall]
    constructor
    · intro h r hr;exact h r hr.1 hr.2
    · intro h r hr hR;exact h r ⟨hr,hR⟩
  rw [H]
  exact isClosed_iInter (fun r=>(actual_ball_mass_lsc μ r.1).isClosed_preimage _)

lemma smallDensitySet_measure_bound {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (n:ℕ) {a R:ℝ} (ha:0<a) (hR:0<R):
    μ.restrict (smallDensitySet μ n a R)≤ENNReal.ofReal (a*2^n) • μH[(n:ℝ)]:=by
  let T:=smallDensitySet μ n a R
  let C:=ENNReal.ofReal (a*2^n)
  have hC:0<C:=ENNReal.ofReal_pos.mpr (by positivity)
  have hCt:C≠⊤:=ENNReal.ofReal_ne_top
  let ν:=C⁻¹ • μ.restrict T
  have hν:ν≤μH[(n:ℝ)]:=by
    apply le_hausdorffMeasure (n:ℝ) ν (ENNReal.ofReal (R/8)) (ENNReal.ofReal_pos.mpr (by positivity))
    intro S hS
    have hSm:MeasurableSet T:=(smallDensitySet_closed μ n a R).measurableSet
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hSm]
    by_cases hST:(S∩T).Nonempty
    · obtain ⟨x,hxS,hxT⟩:=hST
      have hDt:EMetric.diam S≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
      let D:= (EMetric.diam S).toReal
      have hDs:0≤D:=ENNReal.toReal_nonneg
      have hDb:D≤R/8:=ENNReal.toReal_le_of_le_ofReal (by positivity) hS
      let r:=fun k:ℕ=>2*D+R/(4*((k:ℝ)+1))
      have hr(k:ℕ):0<r k:=by unfold r;positivity
      have hrR(k:ℕ):r k<R:=by
        have H:R/(4*((k:ℝ)+1))≤R/4:=div_le_div_of_nonneg_left hR.le (by norm_num:0<(4:ℝ)) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
        unfold r; linarith
      have hSub(k:ℕ):S∩T⊆ball x (r k):=by
        intro y hy
        change dist y x<r k
        have H:=dist_le_diam_of_mem' hDt hy.1 hxS
        change dist y x≤D at H
        unfold r
        linarith [show 0<R/(4*((k:ℝ)+1)) by positivity]
      have H(k:ℕ):μ (S∩T)≤ENNReal.ofReal a*(ENNReal.ofReal (r k))^n:=
        (measure_mono (hSub k)).trans (hxT _ (hr k) (hrR k))
      have hT:Tendsto r atTop (𝓝 (2*D)):=by
        have HE:r=(fun k:ℕ=>2*D+(R/4)*(1/((k:ℝ)+1))):=by funext k;unfold r;field_simp [show (k:ℝ)+1≠0 by positivity]
        rw [HE]
        simpa using (tendsto_const_nhds (x:=2*D)).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R/4))
      have hB:Tendsto (fun k=>ENNReal.ofReal a*(ENNReal.ofReal (r k))^n) atTop
        (𝓝 (ENNReal.ofReal a*(ENNReal.ofReal (2*D))^n)):=by
        have H: Tendsto (fun k=>ENNReal.ofReal (r k)) atTop (𝓝 (ENNReal.ofReal (2*D))):=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
        exact ((ENNReal.continuous_const_mul (a:=ENNReal.ofReal a) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
          ((ENNReal.continuous_pow n).continuousAt.tendsto.comp H))
      have HH:=ge_of_tendsto' hB H
      refine (mul_le_mul_left' HH _).trans ?_
      rw [ENNReal.rpow_natCast,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_toReal hDt,mul_pow,←mul_assoc]
      have hCE:C=ENNReal.ofReal a*(ENNReal.ofReal 2)^n:=by unfold C;rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_pow (by norm_num)]
      calc
        _ = C⁻¹ * ((ENNReal.ofReal a*ENNReal.ofReal 2^n)*EMetric.diam S^n):=by ac_rfl
        _ = EMetric.diam S^n:=by rw [←hCE,←mul_assoc,ENNReal.inv_mul_cancel hC.ne' hCt,one_mul]
        _ ≤ _:=le_rfl
    · rw [Set.not_nonempty_iff_eq_empty.mp hST,measure_empty,mul_zero]
      exact zero_le _
  have hEq:μ.restrict T=C • ν:=by
    unfold ν
    rw [smul_smul,ENNReal.mul_inv_cancel hC.ne' hCt,one_smul]
  rw [hEq]
  intro S;rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul];exact mul_le_mul_left' (hν S) _

/-- The zero upper density set of any finite measure is null on each
finite codimension-Hausdorff-measure set. -/
theorem zero_density_finite_hausdorff_null {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    {S:Set (BVSpace d)} (hS:μH[(n:ℝ)] S<⊤)
    (hD:∀ᵐ x ∂μ,x∈S→Tendsto (fun r:ℝ=>(μ (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 0)):
    μ S=0:=by
  let a:=fun k:ℕ=>1/((k:ℝ)+1)
  have ha(k:ℕ):0<a k:=by unfold a;positivity
  let T:=fun k j:ℕ=>smallDensitySet μ n (a k) (a j)
  have hTm(k j:ℕ):MeasurableSet (T k j):=(smallDensitySet_closed μ n (a k) (a j)).measurableSet
  have hA(k:ℕ):∀ᵐ x ∂μ,x∈S→x∈⋃j,T k j:=by
    filter_upwards [hD] with x hx hS'
    have h:=hx hS'
    obtain ⟨ε,hε,hB⟩:=Metric.mem_nhdsWithin_iff.mp (h.eventually (Iio_mem_nhds (ha k)))
    obtain ⟨j,hj⟩:=exists_nat_one_div_lt hε
    refine mem_iUnion.mpr ⟨j,?_⟩
    intro r hr hrj
    have H:(μ (ball x r)).toReal/r^n<a k:=hB ⟨by simpa [Real.dist_eq,abs_of_pos hr] using hrj.trans hj,hr⟩
    have H':(μ (ball x r)).toReal≤a k*r^n:=le_of_lt ((div_lt_iff₀ (pow_pos hr n)).mp H)
    rw [←ENNReal.ofReal_pow hr.le,←ENNReal.ofReal_mul (ha k).le,←ENNReal.ofReal_toReal (measure_ne_top μ (ball x r))]
    exact ENNReal.ofReal_le_ofReal H'
  have hB(k:ℕ):μ S≤ENNReal.ofReal (a k*2^n)*μH[(n:ℝ)] S:=by
    have hEq:μ S≤μ (⋃j,S∩T k j):=measure_mono_ae ((hA k).mono fun x hx hxs=>by
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hx hxs);exact mem_iUnion.mpr ⟨j,hxs,hj⟩)
    have hMon:Monotone (fun j=>S∩T k j):=by
      intro i j hij x hx
      refine ⟨hx.1,?_⟩
      intro r hr hr'
      apply hx.2 r hr
      refine hr'.trans_le ?_
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    refine hEq.trans ?_
    rw [hMon.measure_iUnion]
    refine iSup_le fun j=>?_
    have H:=smallDensitySet_measure_bound μ n (ha k) (ha j)
    have HH:=H S
    rw [Measure.restrict_apply' (hTm k j),Measure.smul_apply,smul_eq_mul] at HH
    exact HH
  have HT:Tendsto (fun k=>ENNReal.ofReal (a k*2^n)*μH[(n:ℝ)] S) atTop (𝓝 0):=by
    have H:Tendsto (fun k=>a k*2^n) atTop (𝓝 0):=by simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((2:ℝ)^n)
    simpa using ((ENNReal.continuous_mul_const (a:=μH[(n:ℝ)] S) hS.ne).continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp H))
  exact le_antisymm (ge_of_tendsto' HT hB) (zero_le _)

theorem actualBV_continuity_finite_hausdorff_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {S:Set (BVSpace (n+1))}
    (hS:μH[(n:ℝ)] S<⊤) (hSub:S⊆strongContinuityLocus u):G.mass S=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  exact zero_density_finite_hausdorff_null G.mass n hS ((actualBV_continuity_density_zero_ae hu G).mono
    fun _ hx hy=>hx (hSub hy))

end
end R136
