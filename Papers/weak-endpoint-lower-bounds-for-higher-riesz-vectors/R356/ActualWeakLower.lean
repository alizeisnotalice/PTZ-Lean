import R356.ActualWeakOperator
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem weakNorm_mono {d:ℕ} {S T:(Space d→ℝ)→Space d→ℝ≥0∞}
    (h:∀ f x,S f x≤T f x):weakNorm S≤weakNorm T:=by
  unfold weakNorm
  apply iSup_mono;intro f
  apply iSup_mono;intro ell
  apply mul_le_mul_left'
  apply measure_mono
  intro x hx
  exact hx.trans_le (h f.f x)

lemma bump_ordinary_le_M {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (n:ℕ) (x:Space d) (hx:fluxEps n<‖x‖):
    ENNReal.ofReal ‖ordinaryBumpConvolution k P n x‖≤higherM k P (bumpTest d n).f x:=by
  let ε:ℝ:=(‖x‖-fluxEps n)/2
  have hε:0<ε:=by unfold ε;linarith
  rw [←bump_trunc_eq_ordinary k P (n:=n) (x:=x) (ε:=ε) (by unfold ε;linarith)]
  exact higherM_ge_trunc k P _ hε x

/-- Literal lower-bound conclusion of Lemma 2.1 for every finite actual
homogeneous harmonic family and all three physical operators. -/
theorem paper_lemma_2_1_weak {d k:ℕ} (hd:0<d) (hk:0<k) {ι:Type*} [Fintype ι]
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)):
    let D:=ENNReal.ofReal (R356.weakLowerBound d k*
      ∫ u:UnitSphere d,‖polyVector P u.1‖ ∂sphereProb d)
    D≤weakNorm (higherV k P) ∧ D≤weakNorm (higherM k P) ∧ D≤weakNorm (higherSep k P):=by
  dsimp only
  have hV:=weak_pointmass_lower hd hk (fun i=>(hP i).1) (higherV k P) (fun n x hx=>by
    rw [higherV,bump_PV_eq_ordinary k P hx])
  have hM:=weak_pointmass_lower hd hk (fun i=>(hP i).1) (higherM k P) (bump_ordinary_le_M k P)
  exact ⟨hV,hM,hM.trans (weakNorm_mono (higherM_le_sep k P))⟩

/-- Genuine exact angular normalization yields the stated dimension-dependent
weak lower bound for every normalized basis. -/
theorem paper_theorem_1_1_weak {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)):
    ENNReal.ofReal (R356.weakLowerBound d k)≤weakNorm (higherV k (harmY b)) ∧
    ENNReal.ofReal (R356.weakLowerBound d k)≤weakNorm (higherM k (harmY b)) ∧
    ENNReal.ofReal (R356.weakLowerBound d k)≤weakNorm (higherSep k (harmY b)):=by
  have h:=paper_lemma_2_1_weak Fact.out hk (harmY_harmonic b)
  dsimp only at h
  simp_rw [actual_normalized_vector_norm hd b] at h
  simpa [sphereProb_univ (d:=d) Fact.out,Measure.real] using h

#print axioms paper_lemma_2_1_weak
#print axioms paper_theorem_1_1_weak
end
end R356.Actual
