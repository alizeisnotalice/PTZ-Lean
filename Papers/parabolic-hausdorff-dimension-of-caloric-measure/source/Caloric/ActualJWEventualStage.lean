import Caloric.ActualJWGlobalAssembly

/-! Eventual geometric stage thresholds are literal: fixed
period B and initial physical separation may force M,N above
fixed (geometry-dependent) integers. The global receiver allows
these thresholds, without treating the small-depth cases as proved
or assuming the desired dimension theorem. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Caloric.JWFrostman Real
theorem jw_global_parameters_after (M0 N0:ℕ) {e C B δ:ℝ}(he:0<e)(hC:0≤C)(hB:0≤B)(hδ:0<δ) :
    ∃M N:ℕ,M0≤M∧N0≤N∧0<M∧0<N∧(M:ℝ)^2≤Real.log (1/jwMesh N)∧
      1<Real.log (1/jwMesh N)∧
      jwMesh N<δ∧
      C*B/(M:ℝ)+C*(jwMesh N)^(e/2)<δ∧
      C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e<δ:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (max (max 1 (M0:ℝ)) (C*B/(δ/2)))
  have hM1:(1:ℝ)<M:=((le_max_left 1 (M0:ℝ)).trans (le_max_left _ _)).trans_lt hM
  have hM0:M0≤M:=by
    have hh: (M0:ℝ)<M:=((le_max_right 1 (M0:ℝ)).trans (le_max_left _ _)).trans_lt hM
    exact_mod_cast hh.le
  have hMp:0<(M:ℝ):=by linarith
  have hMnat:0<M:=by exact_mod_cast hMp
  have hHeavy:C*B/(M:ℝ)<δ/2:=by
    apply (div_lt_iff₀ hMp).2
    have hh:= (le_max_right (max 1 (M0:ℝ)) (C*B/(δ/2))).trans_lt hM
    have heq:0<δ/2:=by positivity
    have hH: C*B<(M:ℝ)*(δ/2):=(div_lt_iff₀ heq).1 hh
    nlinarith only [hH]
  have hTypeI:Tendsto (fun N:ℕ=>C*(jwMesh N)^(e/2)) atTop (𝓝 0):=by
    simpa using (jwMesh_power_tendsto (by positivity:0<e/2)).const_mul C
  have hTypeII:Tendsto (fun N:ℕ=>C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e)
      atTop (𝓝 0):=by
    simpa using (jwMesh_logratio_tendsto.const_mul C).div_const e
  have h1 := jwLogMesh_tendsto.eventually_ge_atTop ((M:ℝ)^2)
  have h2 := jwLogMesh_tendsto.eventually_gt_atTop 1
  have h3 := jwMesh_tendsto.eventually_lt_const hδ
  have h4 := hTypeI.eventually_lt_const (by positivity:0<δ/2)
  have h5 := hTypeII.eventually_lt_const hδ
  obtain ⟨N,hN,hm,hl,hr,hI,hII⟩:=
    ((eventually_ge_atTop (max 1 N0)).and (h1.and (h2.and (h3.and (h4.and h5))))).exists
  exact ⟨M,N,hM0,(le_max_right 1 N0).trans hN,hMnat,by have h:= (le_max_left 1 N0).trans hN; omega,hm,hl,hr,by linarith,hII⟩


theorem actual_JW_small_content_from_eventual_steps {X:Type*}[MetricSpace X]
    [MeasurableSpace X][BorelSpace X](μ:Measure X){s:ℝ≥0}
    {e C B:ℝ}(he:0<e)(hC:0≤C)(hB:0≤B)
    (M0 N0:ℕ)(hStage:∀M N:ℕ,M0≤M→N0≤N→0<M→0<N→(M:ℝ)^2≤Real.log (1/jwMesh N)→
      1<Real.log (1/jwMesh N)→
      ∃G:Set X,MeasurableSet G∧
      μ Gᶜ≤ENNReal.ofReal (C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e)∧
      jwHausdorffContent (s:ℝ) G≤ENNReal.ofReal (C*B/(M:ℝ)+C*(jwMesh N)^(e/2))):
    ∀a:ℝ≥0∞,0<a→
      ∃A:Set X,MeasurableSet A∧μ Aᶜ<a∧jwHausdorffContent (s:ℝ) A<a:=by
  intro a ha
  have hδ:0<(min a 1).toReal:=ENNReal.toReal_pos
    (ne_of_gt (lt_min ha (by norm_num))) (ne_top_of_le_ne_top (by norm_num) (min_le_right _ _))
  let δ:ℝ:=(min a 1).toReal
  have hδa:ENNReal.ofReal δ≤a:=by
    unfold δ
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) (min_le_right _ _))]
    exact min_le_left _ _
  obtain ⟨M,N,hM0,hN0,hMp,hNp,hM2,hLog,hMesh,hCost,hLoss⟩:=jw_global_parameters_after M0 N0 he hC hB hδ
  obtain ⟨G,hG,hF,hH⟩:=hStage M N hM0 hN0 hMp hNp hM2 hLog
  have hF':ENNReal.ofReal (C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e)
      <ENNReal.ofReal δ:=
    (ENNReal.ofReal_lt_ofReal_iff').2 ⟨hLoss,hδ⟩
  have hH':ENNReal.ofReal (C*B/(M:ℝ)+C*(jwMesh N)^(e/2))<ENNReal.ofReal δ:=
    (ENNReal.ofReal_lt_ofReal_iff').2 ⟨hCost,hδ⟩
  exact ⟨G,hG,(hF.trans_lt hF').trans_le hδa,(hH.trans_lt hH').trans_le hδa⟩

/-- A complete global carrier once the genuinely local estimates have
been separately proved at every exponent. In particular this can be
applied to the actual original equilibrium at infinity, and later to
the finite-pole law through the separately verified conformal identity.
No external Jones--Wolff conclusion is assumed or claimed here. -/
theorem actual_JW_dim_one_from_eventual_stages {X:Type*}[MetricSpace X]
    [MeasurableSpace X][BorelSpace X](μ:Measure X)
    (hLocal:∀s:ℝ≥0,1<s→∃e C B:ℝ,0<e∧0≤C∧0≤B∧
      ∃M0 N0:ℕ,∀M N:ℕ,M0≤M→N0≤N→0<M→0<N→(M:ℝ)^2≤Real.log (1/jwMesh N)→
        1<Real.log (1/jwMesh N)→∃G:Set X,MeasurableSet G∧
        μ Gᶜ≤ENNReal.ofReal (C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e)∧
        jwHausdorffContent (s:ℝ) G≤ENNReal.ofReal (C*B/(M:ℝ)+C*(jwMesh N)^(e/2))):
    ∃E:Set X,MeasurableSet E∧μ Eᶜ=0∧dimH E≤1:=by
  apply actual_JW_dim_one_of_small_content μ
  intro s hs
  obtain ⟨e,C,B,he,hC,hB,M0,N0,hStage⟩:=hLocal s hs
  exact actual_JW_small_content_from_eventual_steps μ he hC hB M0 N0 hStage


end Caloric.Actual
