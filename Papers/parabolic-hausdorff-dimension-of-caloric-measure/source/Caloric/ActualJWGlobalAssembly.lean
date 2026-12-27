import Caloric.ActualJWGlobalRate
import Caloric.ActualJWContentCarrier
import Caloric.ActualJWStoppingToContent

/-! Last measure-theoretic global receiver. A future genuine stopping
theorem supplies the exact local original-measure cost and mass
after pooling all actual periodic colors and fixing all constants.
This module then chooses physical scales and proves the true
dimension-one carrier. The premise is explicitly local, not the
desired global dimension conclusion. No kernel claim yet. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Caloric.JWFrostman Real
set_option maxHeartbeats 1200000

/-- For fixed exponent s>1, the local estimate supplied by true
disk modifications and flux integration. Constants may depend on
the exponent, original compact geometry and finite period B, but
are uniform in M,N. -/
theorem actual_JW_small_content_from_realized_steps {X:Type*}[MetricSpace X]
    [MeasurableSpace X][BorelSpace X](μ:Measure X){s:ℝ≥0}
    {e C B:ℝ}(he:0<e)(hC:0≤C)(hB:0≤B)
    (hStage:∀M N:ℕ,0<M→0<N→(M:ℝ)^2≤Real.log (1/jwMesh N)→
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
  obtain ⟨M,N,hMp,hNp,hM2,hLog,hMesh,hCost,hLoss⟩:=jw_global_parameters he hC hB hδ
  obtain ⟨G,hG,hF,hH⟩:=hStage M N hMp hNp hM2 hLog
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
theorem actual_JW_dim_one_from_realized_stages {X:Type*}[MetricSpace X]
    [MeasurableSpace X][BorelSpace X](μ:Measure X)
    (hLocal:∀s:ℝ≥0,1<s→∃e C B:ℝ,0<e∧0≤C∧0≤B∧
      ∀M N:ℕ,0<M→0<N→(M:ℝ)^2≤Real.log (1/jwMesh N)→
        1<Real.log (1/jwMesh N)→∃G:Set X,MeasurableSet G∧
        μ Gᶜ≤ENNReal.ofReal (C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e)∧
        jwHausdorffContent (s:ℝ) G≤ENNReal.ofReal (C*B/(M:ℝ)+C*(jwMesh N)^(e/2))):
    ∃E:Set X,MeasurableSet E∧μ Eᶜ=0∧dimH E≤1:=by
  apply actual_JW_dim_one_of_small_content μ
  intro s hs
  obtain ⟨e,C,B,he,hC,hB,hStage⟩:=hLocal s hs
  exact actual_JW_small_content_from_realized_steps μ he hC hB hStage

end Caloric.Actual
