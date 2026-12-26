import R363.ActualOccupationBand
import R363.ActualPathBand
import R363.MainTheorem
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

def actualQ {d:ℕ} (C:ActualBoxChain d):Set (Fin d→ℝ):=Set.pi Set.univ (fun i=>Icc (-C.s i) (C.s i))
def actualR {d:ℕ} (C:ActualBoxChain d) (l:ℝ):Set (Fin d→ℝ):=Set.pi Set.univ (fun i=>Icc (-(C.r i l)) (C.r i l))
def actualTranslatedR {d:ℕ} (C:ActualBoxChain d) (l:ℝ) (x:Fin d→ℝ):Set (Fin d→ℝ):=
  (fun y=>x+y) '' actualR C l

lemma actualTranslatedR_eq {d:ℕ} (C:ActualBoxChain d) (l:ℝ) (x:Fin d→ℝ):
    actualTranslatedR C l x=Set.pi Set.univ (fun i=>Icc (x i-C.r i l) (x i+C.r i l)):=by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    intro i _
    obtain ⟨h1,h2⟩:=hy i (mem_univ i)
    change x i-C.r i l≤x i+y i ∧ x i+y i≤x i+C.r i l
    exact ⟨by linarith,by linarith⟩
  · intro hz
    refine ⟨z-x,?_,by ext i;simp⟩
    intro i _
    obtain ⟨h1,h2⟩:=hz i (mem_univ i)
    change -(C.r i l)≤z i-x i ∧ z i-x i≤C.r i l
    exact ⟨by linarith,by linarith⟩

lemma volume_actualQ {d:ℕ} (C:ActualBoxChain d):volume (actualQ C)=ENNReal.ofReal (boxVol C.toChain):=by
  unfold actualQ boxVol
  rw [volume_pi_pi,ENNReal.ofReal_prod_of_nonneg (fun i _=>by change 0≤2*C.s i;exact mul_nonneg (by norm_num) (C.hs_pos i).le)]
  apply prod_congr rfl
  intro i _
  rw [Real.volume_Icc]
  congr 1
  change C.s i- -C.s i=2*C.s i
  ring

lemma volume_actualR {d:ℕ} (C:ActualBoxChain d) (l:ℝ):volume (actualR C l)=ENNReal.ofReal (∏ i:Fin d,2*C.r i l):=by
  unfold actualR
  rw [volume_pi_pi,ENNReal.ofReal_prod_of_nonneg (fun i _=>mul_nonneg (by norm_num) (C.hr_pos i l).le)]
  apply prod_congr rfl
  intro i _
  rw [Real.volume_Icc]
  congr 1
  ring

lemma volume_actual_overlap_coordinate (s r x:ℝ):
    volume (Icc (-s) s∩Icc (x-r) (x+r))=ENNReal.ofReal (overlapLen s r x):=by
  rw [Icc_inter_Icc,Real.volume_Icc,overlapLen]
  by_cases h : 0 ≤ min s (x+r) - max (-s) (x-r)
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h),ENNReal.ofReal_of_nonpos (le_of_not_ge h),ENNReal.ofReal_zero]

lemma volume_actual_overlap {d:ℕ} (C:ActualBoxChain d) (l:ℝ) (x:Fin d→ℝ):
    volume (actualQ C∩actualTranslatedR C l x)=ENNReal.ofReal (∏ i:Fin d,overlapLen (C.s i) (C.r i l) (x i)):=by
  rw [actualTranslatedR_eq,actualQ,←Set.pi_inter_distrib,volume_pi_pi,
    ENNReal.ofReal_prod_of_nonneg (fun i _=>overlapLen_nonneg _ _ _)]
  apply prod_congr rfl
  intro i _
  exact volume_actual_overlap_coordinate _ _ _

def actualAverage {d:ℕ} (C:ActualBoxChain d) (l:ℝ) (x:Fin d→ℝ):ℝ:=
    (volume (actualQ C∩actualTranslatedR C l x)).toReal/(volume (actualR C l)).toReal
def actualMaximal {d:ℕ} (C:ActualBoxChain d) (x:Fin d→ℝ):ℝ:=⨆ l:ℝ,actualAverage C l x

lemma actualAverage_eq {d:ℕ} (C:ActualBoxChain d) (l:ℝ) (x:Fin d→ℝ):
    actualAverage C l x=avgFun C.toChain l x:=by
  unfold actualAverage avgFun hFun
  rw [volume_actual_overlap,volume_actualR,ENNReal.toReal_ofReal (prod_nonneg (fun i _=>overlapLen_nonneg _ _ _)),
    ENNReal.toReal_ofReal (prod_nonneg (fun i _=>mul_nonneg (by norm_num) (C.hr_pos i l).le)),←prod_div_distrib]
  rfl

lemma actualMaximal_eq {d:ℕ} (C:ActualBoxChain d) (x:Fin d→ℝ):
    actualMaximal C x=maximalAvg C.toChain x:=by
  unfold actualMaximal maximalAvg
  simp_rw [actualAverage_eq]

/-- Theorem 1.1 for actual geometric centered averages of a box,
over the entire real parameter line and all positive thresholds. -/
theorem paper_main_actual {d:ℕ} (C:ActualBoxChain d):
    (∀ lam:ℝ,0<lam→ENNReal.ofReal lam*volume {x:Fin d→ℝ|lam<actualMaximal C x}≤volume (actualQ C)) ∧
    ((∀ i,Tendsto (C.r i) atBot (𝓝 0))→
      (⨆ lam:{t:ℝ//0<t},ENNReal.ofReal lam.1*volume {x:Fin d→ℝ|lam.1<actualMaximal C x})=volume (actualQ C)):=by
  simp_rw [actualMaximal_eq,volume_actualQ]
  exact theorem_main C.toChain (actual_pointwise_band C) (actual_occupation_band C)

/-- Actual spatial probability is the density formed directly using
the geometric volume ratio, not an abstract model. -/
theorem physicalMeasure_geometric {d:ℕ} (C:ActualBoxChain d) (l:ℝ):
    physicalMeasure C.toChain l=volume.withDensity (fun x=>ENNReal.ofReal (actualAverage C l x/(volume (actualQ C)).toReal)):=by
  unfold physicalMeasure
  simp_rw [actualAverage_eq,volume_actualQ,ENNReal.toReal_ofReal (boxVol_pos C.toChain).le]

end
end R363
