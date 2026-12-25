import R17.MarkovRows
import R17.Foundations
import Mathlib.Algebra.Order.Group.MinMax

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}

def replaceRoot (τ:ℝ) (n θ:X d):ℝ :=
  min 1 (max 0 (‖n-θ‖-τ)/τ)
def replaceProbability (τ:ℝ) (n θ:X d):ℝ := (replaceRoot τ n θ)^2

lemma replaceRoot_nonneg {τ:ℝ} (hτ:0<τ) (n θ:X d):
    0≤replaceRoot τ n θ:=le_min (by norm_num) (div_nonneg (le_max_left _ _) hτ.le)
lemma replaceRoot_le_one (τ:ℝ) (n θ:X d):replaceRoot τ n θ≤1:=min_le_left _ _
lemma replaceProbability_nonneg (τ:ℝ) (n θ:X d):
    0≤replaceProbability τ n θ:=sq_nonneg _
lemma replaceProbability_le_one {τ:ℝ} (hτ:0<τ) (n θ:X d):
    replaceProbability τ n θ≤1:=by
  unfold replaceProbability
  nlinarith [replaceRoot_nonneg hτ n θ,replaceRoot_le_one τ n θ]

lemma replaceProbability_zero {τ:ℝ} (hτ:0<τ) {n θ:X d} (h:‖n-θ‖≤τ):
    replaceProbability τ n θ=0:=by
  simp [replaceProbability,replaceRoot,max_eq_left (sub_nonpos.mpr h)]

lemma replaceProbability_full {τ:ℝ} (hτ:0<τ) {n θ:X d} (h:2*τ≤‖n-θ‖):
    replaceProbability τ n θ=1 := by
  have h':1≤ max 0 (‖n-θ‖-τ)/τ:=(le_div_iff₀ hτ).2
    ((by linarith:1*τ≤‖n-θ‖-τ).trans (le_max_right _ _))
  simp [replaceProbability,replaceRoot,min_eq_left h']

lemma replaceRoot_modulus {τ:ℝ} (hτ:0<τ) (n θ θ':X d):
    |replaceRoot τ n θ-replaceRoot τ n θ'|≤‖θ-θ'‖/τ := by
  unfold replaceRoot
  refine (abs_min_sub_min_le_max 1 _ 1 _).trans ?_
  simp only [sub_self,abs_zero]
  rw [max_eq_right (abs_nonneg _),←sub_div,abs_div,abs_of_pos hτ]
  apply div_le_div_of_nonneg_right _ hτ.le
  have H:=abs_max_sub_max_le_max (0:ℝ) (‖n-θ‖-τ) 0 (‖n-θ'‖-τ)
  refine H.trans ?_
  rw [sub_self,abs_zero,sub_sub_sub_cancel_right,max_eq_right (abs_nonneg _)]
  have H':=abs_norm_sub_norm_le (n-θ) (n-θ')
  rw [show n-θ-(n-θ')=θ'-θ by abel,norm_sub_rev θ' θ] at H'
  exact H'

/-- Actual squared replacement comparison in the source rule. -/
theorem replaceProbability_compare {τ:ℝ} (hτ:0<τ) (n θ θ':X d):
    replaceProbability τ n θ≤2*replaceProbability τ n θ'+2*(‖θ-θ'‖/τ)^2 := by
  have H:=((le_abs_self (replaceRoot τ n θ-replaceRoot τ n θ')).trans
    (replaceRoot_modulus hτ n θ θ'))
  have hx:=replaceRoot_nonneg hτ n θ
  have hy:=replaceRoot_nonneg hτ n θ'
  have hd:0≤‖θ-θ'‖/τ:=by positivity
  have H2 : (replaceRoot τ n θ)^2≤(replaceRoot τ n θ'+‖θ-θ'‖/τ)^2:=by
    nlinarith [mul_nonneg (show 0≤replaceRoot τ n θ'+‖θ-θ'‖/τ-replaceRoot τ n θ by linarith)
      (show 0≤replaceRoot τ n θ'+‖θ-θ'‖/τ+replaceRoot τ n θ by positivity)]
  unfold replaceProbability
  nlinarith [sq_nonneg (replaceRoot τ n θ'-‖θ-θ'‖/τ)]

variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

def pointMass (i j:I):ℝ:=if j=i then 1 else 0

lemma pointMass_nonneg (i j:I):0≤pointMass i j:=by unfold pointMass;split_ifs <;> norm_num
lemma pointMass_sum (i:I):∑j,pointMass i j=1:=by simp [pointMass]

def replacementRow (τ:ℝ) (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ) (n j:I):ℝ :=
    ∑ z,φ z*((1-replaceProbability τ (lab n) (θ z))*pointMass n j+
      replaceProbability τ (lab n) (θ z)*pointMass (ν z) j)

def replacementRate (τ:ℝ) (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ) (n:I):ℝ :=
    ∑z,φ z*replaceProbability τ (lab n) (θ z)

theorem replacementRow_stochastic {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→ℝ) (hφ:∀z,0≤φ z) (hs:∑z,φ z=1):
    RowStochastic (replacementRow τ lab θ ν φ) := by
  constructor
  · intro n j
    unfold replacementRow
    apply sum_nonneg
    intro z _
    exact mul_nonneg (hφ z) (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (replaceProbability_le_one hτ _ _)) (pointMass_nonneg _ _))
      (mul_nonneg (replaceProbability_nonneg _ _ _) (pointMass_nonneg _ _)))
  · intro n
    unfold replacementRow
    rw [sum_comm]
    simp_rw [←mul_sum,sum_add_distrib,←mul_sum,pointMass_sum,mul_one,sub_add_cancel,mul_one]
    exact hs

lemma replacementRate_nonneg {τ:ℝ} (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ) (hφ:∀z,0≤φ z) (n:I):
    0≤replacementRate τ lab θ φ n :=
  sum_nonneg fun z _=>mul_nonneg (hφ z) (replaceProbability_nonneg _ _ _)

lemma replacementRate_le_one {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d)
    (φ:Z→ℝ) (hφ:∀z,0≤φ z) (hs:∑z,φ z=1) (n:I):
    replacementRate τ lab θ φ n≤1:=by
  unfold replacementRate
  calc
    _≤∑ z,φ z*1:=sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (replaceProbability_le_one hτ _ _) (hφ z)
    _=1:=by simpa using hs

/-- A positive replacement cannot retain the same label when every
chosen label lies within the source net tolerance τ/16. -/
lemma replacement_not_same {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (n:I) (z:Z)
    (hp:0<replaceProbability τ (lab n) (θ z)):ν z≠n := by
  intro he
  have H:=hν z
  rw [he] at H
  rw [replaceProbability_zero hτ (H.trans (by linarith))] at hp
  exact (lt_irrefl _) hp

theorem replacementRow_diagonal {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (hs:∑z,φ z=1) (n:I):
    replacementRow τ lab θ ν φ n n=1-replacementRate τ lab θ φ n:=by
  have he (z:Z):replaceProbability τ (lab n) (θ z)*pointMass (ν z) n=0 := by
    by_cases h:ν z=n
    · have H:=hν z
      rw [h] at H
      rw [replaceProbability_zero hτ (H.trans (by linarith)),zero_mul]
    · simp [pointMass,Ne.symm h]
  unfold replacementRow replacementRate
  simp only [he,add_zero,show pointMass n n=1 from by simp [pointMass],mul_one,mul_sub,sum_sub_distrib,hs]

end
end R17
