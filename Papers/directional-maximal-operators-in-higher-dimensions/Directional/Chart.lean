import Directional.ClosurePrecision
namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def normalizeChart (h : Form V) (u : V):V := (h u)⁻¹ • u

def actualChart (h : Form V) (S : Set V):Set V :=
  normalizeChart h '' {u∈S | h u≠0}

lemma normalizeChart_h (h : Form V) {u : V} (hu:h u≠0):
    h (normalizeChart h u)=1:=by
  simp [normalizeChart,hu]

lemma normalizeChart_quot (h l : Form V) {u : V} (hu:h u≠0):
    l (normalizeChart h u)/h (normalizeChart h u)=l u/h u:=by
  rw [normalizeChart_h h hu]
  simp [normalizeChart,div_eq_mul_inv,mul_comm]

lemma actualChart_subset (h : Form V) (S : Set V):actualChart h S⊆{u|h u=1}:=by
  rintro _ ⟨u,hu,rfl⟩
  exact normalizeChart_h h hu.2

lemma chart_band (h l : Form V) (η i : ℝ) (S : Set V):
    actualChart h (band h l η i S)=band h l η i (actualChart h S):=by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,⟨hu.1.1,hu.2⟩,rfl⟩,?_,?_⟩
    · rw [normalizeChart_h h hu.2];norm_num
    · rw [normalizeChart_quot h l hu.2]; exact hu.1.2.2
  · rintro ⟨⟨u,hu,rfl⟩,hv,hineq⟩
    rw [normalizeChart_quot h l hu.2] at hineq
    exact ⟨u,⟨⟨hu.1,hu.2,hineq⟩,hu.2⟩,rfl⟩

theorem actualChart_tree_iff (h : Form V) (η : ℝ) (n:ℕ) (S:Set V):
    HasTree h η n (actualChart h S)↔HasTree h η n S:=by
  induction n generalizing S with
  | zero =>
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,_⟩
      exact ⟨u,hu.1,hu.2⟩
    · rintro ⟨u,hu,hne⟩
      exact ⟨normalizeChart h u,⟨u,⟨hu,hne⟩,rfl⟩,by rw [normalizeChart_h h hne];norm_num⟩
  | succ n ih =>
    simp only [HasTree,←chart_band h _ η 0 S,←chart_band h _ η 1 S]
    simp_rw [ih]

theorem actual_chart_ratio (ν e : Form V) {u x0:V}
    (hu:ν u≠0) : e (normalizeChart ν u - x0)=e u/ν u-e x0:=by
  simp [normalizeChart,div_eq_mul_inv,mul_comm]

/-- The chart construction is invariant under arbitrary nonzero rescaling
of individual representatives. -/
lemma normalizeChart_smul (h : Form V) {u:V} {a:ℝ} (ha:a≠0):
    normalizeChart h (a•u)=normalizeChart h u:=by
  by_cases hn:h u=0
  · simp [normalizeChart,hn]
  have hh : a*h u≠0:=mul_ne_zero ha hn
  simp only [normalizeChart,LinearMap.map_smul,smul_eq_mul,smul_smul]
  congr 1
  field_simp [ha,hn]

theorem hasTree_rescale (h:Form V) (η:ℝ) (n:ℕ) (S:Set V) (a:V→ℝ)
    (ha:∀ u∈S,a u≠0):
    HasTree h η n ((fun u=>a u•u) '' S)↔HasTree h η n S:=by
  rw [←actualChart_tree_iff h η n,←actualChart_tree_iff h η n S]
  have he:actualChart h ((fun u=>a u•u) '' S)=actualChart h S:=by
    ext x
    constructor
    · rintro ⟨v,⟨⟨u,hu,rfl⟩,hv⟩,rfl⟩
      have hn:h u≠0:=by intro hh;apply hv;simp [hh]
      exact ⟨u,⟨hu,hn⟩,(normalizeChart_smul h (ha u hu)).symm⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨a u•u,⟨⟨u,hu.1,rfl⟩,?_⟩,normalizeChart_smul h (ha u hu.1)⟩
      simp only [LinearMap.map_smul,smul_eq_mul]
      exact mul_ne_zero (ha u hu.1) hu.2
  rw [he]
end
end Directional
