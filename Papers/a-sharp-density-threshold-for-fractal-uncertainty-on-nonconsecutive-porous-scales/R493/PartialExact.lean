import R493.ExactChain
import R493.WeightedAssembly
import R493.MassSquare
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical FourierTransform
noncomputable section
set_option maxHeartbeats 2400000

def cellUnion {d : ℕ} (G : Set (LatticeIndex d)) : Set (DVec d) :=
  ⋃ k ∈ G,latticeCell k

def holeUnion {d : ℕ} (G : Set (LatticeIndex d)) (z : LatticeIndex d→DVec d) (r : ℝ) :
    Set (DVec d) := ⋃ k ∈ G,Metric.ball (z k) r

lemma cellUnion_measurable {d : ℕ} (G : Set (LatticeIndex d)) :
    MeasurableSet (cellUnion G) :=
  MeasurableSet.biUnion (Set.to_countable G) (fun k _=>latticeCell_measurable k)

lemma holeUnion_measurable {d : ℕ} (G : Set (LatticeIndex d)) (z : LatticeIndex d→DVec d) (r : ℝ) :
    MeasurableSet (holeUnion G z r) :=
  MeasurableSet.biUnion (Set.to_countable G) (fun _ _=>Metric.isOpen_ball.measurableSet)

/-- Exact separated chain weighted partial-mass inequality of paper
Lemma 3.1, with actual chain cost (not a window upper bound) and arbitrary
possibly infinite collection of true hole cells. Constants depend only on
d, ν, r and selected epsilon as in the paper. -/
theorem exact_weighted_partial (d : ℕ) (hd : 1 ≤ d) (ν r : ℝ)
    (hν : 0 < ν) (hν' : ν < 1/4) (hr : 0 < r) :
    ∃ C Cstar delta : ℝ,0 < C ∧ 1 ≤ Cstar ∧ 0 < delta ∧ delta < 1/16 ∧
    ∀ (J : ℕ),0 < J → chainRadius (1+Real.sqrt d) (1+delta/2) J ≤ r →
    ∀ ε : ℝ,0 < ε→ε < 1→∃ m : ℕ,0 < m ∧
    ∀ (F S : Set (DVec d)) (u : ℕ→ℕ),m ≤ u 0 →
      (∀ j,j+1 < J→u j+m ≤ u (j+1)) → (∀ j < J,LinePorous S ν ((2:ℝ)^(u j))) →
      ∀ f : ActualL2 d,FreqSupport f S →
      ∀ (G : Set (LatticeIndex d)) (z : LatticeIndex d→DVec d),
      (∀ k ∈ G,Metric.ball (z k) r⊆latticeCell k) →
      let E := actualChainCost (1+Real.sqrt d) (1+delta/2) u J
      let D := ∫ x in cellUnion G,weightedDensity F 1 f x
      let V := ∫ x in holeUnion G z r,weightedDensity F 1 f x
      let M := weightedMass F 1 f
      Real.sqrt D≤Cstar*Real.exp (C*E)*Real.sqrt V+Cstar*ε*Real.sqrt M ∧
      (max 0 (Real.sqrt D-Cstar*ε*Real.sqrt M))^2/
        (Cstar^2*(Real.exp (C*E))^2) ≤ V := by
  obtain ⟨c,C,H,delta,hc,hC,hH,hδ,hδ',hBF⟩ := BF_single_scale_proved d hd ν hν hν'
  obtain ⟨φ,hφsupp,hφlo⟩ := cutoff_exists d
  obtain ⟨Cb,hCb,hOverlap⟩ := weightedLattice_bound φ
  let A := 1+Real.sqrt (d:ℝ)/2
  let Cstar := Real.sqrt (A*Cb)
  have hCstar : 1 ≤ Cstar := by
    unfold Cstar A
    apply (Real.le_sqrt (by norm_num : 0 ≤ (1:ℝ)) (by positivity)).2
    nlinarith [Real.sqrt_nonneg (d:ℝ)]
  have hCstar' : 0 < Cstar := by linarith
  refine ⟨C,Cstar,delta,hC,hCstar,hδ,hδ',?_⟩
  intro J hJ hrJ ε he he'
  obtain ⟨m,hm,hchain⟩ := actualChain_for_J d ν c C H delta r ε hν hc hC.le hH hδ hr he hBF J hJ hrJ
  refine ⟨m,hm,?_⟩
  intro F S u hu0 hsep hPor f hf G z hz
  let U (k : LatticeIndex d) := if k ∈ G then Metric.ball (z k) r else ∅
  let P := Real.exp (C*actualChainCost (1+Real.sqrt (d:ℝ)) (1+delta/2) u J)
  have hP : 0 < P := Real.exp_pos _
  have hU : ∀ k,MeasurableSet (U k) := by intro k; unfold U; split <;> simp [Metric.isOpen_ball.measurableSet]
  have hUsub : ∀ k,U k ⊆ latticeCell k := by
    intro k
    by_cases hk : k ∈ G
    · simpa [U,hk] using hz k hk
    · simp [U,hk]
  have hlocal : ∀ k ∈ G,
      regionNorm (latticeCell k) (boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) f) ≤
      P*regionNorm (U k) (boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) f)+ε*‖boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) f‖ := by
    intro k hk
    let φk := translateSchwartz (latticePoint k) φ
    let fk := boundedMul (schwartzBounded φk) f
    have hband : ∀ ξ, (1:ℝ) < ‖ξ‖→𝓕 (⇑φk) ξ=0 := by
      intro ξ hξ
      change 𝓕 (⇑(translateSchwartz (latticePoint k) φ)) ξ=0
      rw [translateSchwartz_fourier,hφsupp ξ hξ,mul_zero]
    have hfreq : FreqSupport fk (bufferedSet S 1) := frequencyLocalization 1 φk hband f hf
    have hCh := hchain S u hu0 hsep hPor fk hfreq (z k)
    have hzcell : z k ∈ latticeCell k := hz k hk (Metric.mem_ball_self hr)
    have hCell := regionNorm_mono (latticeCell_outerBall k (z k) hzcell) fk
    change regionNorm (latticeCell k) fk≤ P*regionNorm (U k) fk+ε*‖fk‖
    simp only [U,if_pos hk]
    exact hCell.trans hCh
  have hh := weighted_partial_receiver φ Cb hCb hφlo hOverlap F f G U hU hUsub P ε hP.le he.le hlocal
  have heq : (⋃ k ∈ G,U k)=holeUnion G z r := by
    ext x
    simp [U,holeUnion]
  dsimp only at hh
  rw [heq] at hh
  change Real.sqrt (∫ x in cellUnion G,weightedDensity F 1 f x) ≤ 
    Cstar*P*Real.sqrt (∫ x in holeUnion G z r,weightedDensity F 1 f x)+Cstar*ε*Real.sqrt (weightedMass F 1 f) at hh
  let D := ∫ x in cellUnion G,weightedDensity F 1 f x
  let V := ∫ x in holeUnion G z r,weightedDensity F 1 f x
  let M := weightedMass F 1 f
  have hD : 0 ≤ D := setIntegral_nonneg (cellUnion_measurable G) (fun x _=>weightedDensity_nonneg F (by norm_num) f x)
  have hV : 0 ≤ V := setIntegral_nonneg (holeUnion_measurable G z r) (fun x _=>weightedDensity_nonneg F (by norm_num) f x)
  have hM : 0 ≤ M := weightedMass_nonneg F (by norm_num) f
  exact ⟨hh,massSquare_partial D V M Cstar P ε hD hV hM hCstar' hP he.le hh⟩

end
end R493
