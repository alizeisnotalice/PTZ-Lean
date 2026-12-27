import Caloric.ActualOpeningThreshold
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The Rayleigh cutoff is literally the top spatial Hessian
eigenvalue cutoff of the manuscript, not an operator-norm or surrogate
condition. Exact spectral equality up to max with zero, which is
absorbed by a0≥1. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators
namespace Caloric.Actual
open Set Real Filter Matrix Metric

theorem actualSpatialHessian_isSymmetric {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : OrdinaryST n) :
    (spatialHessian v z).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪spatialHessian v z x,y⟫_ℝ=⟪x,spatialHessian v z y⟫_ℝ
  rw [←real_inner_comm x (spatialHessian v z y)]
  exact spatialHessian_symmetric hv z x y

def spatialFinrank (n : ℕ) : Module.finrank ℝ (Spatial n)=n := by
  simp [Spatial,finrank_euclideanSpace]

def largestSpatialEigenvalue {n : ℕ} (hn : 0<n) {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : OrdinaryST n) :=
  (actualSpatialHessian_isSymmetric hv z).eigenvalues (spatialFinrank n) ⟨0,hn⟩

theorem rayleighMax_topEigenvalue {n : ℕ} (hn : 0<n)
    {A : Spatial n→L[ℝ] Spatial n} (h : A.toLinearMap.IsSymmetric) :
    rayleighMax A=max 0 (h.eigenvalues (spatialFinrank n) ⟨0,hn⟩) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let ev := h.eigenvalues (spatialFinrank n)
  let b := h.eigenvectorBasis (spatialFinrank n)
  let k : Fin n := ⟨0,hn⟩
  have hmax (i : Fin n) : ev i≤ev k :=
    h.eigenvalues_antitone (spatialFinrank n) (Fin.zero_le i)
  have hQ (e : Spatial n) :
      ⟪A e,e⟫_ℝ=∑ i,ev i*⟪b i,e⟫_ℝ^2 := by
    rw [←b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i hi
    have hh := h (e) (b i)
    change ⟪A e,b i⟫_ℝ=⟪e,A (b i)⟫_ℝ at hh
    have he : A (b i)=(ev i) • b i := h.apply_eigenvectorBasis (spatialFinrank n) i
    rw [hh,he,real_inner_smul_right,real_inner_comm e (b i)]
    ring
  have hR0 : 0≤rayleighMax A := le_csSup (rayleighSet_bddAbove A)
    (show 0∈rayleighSet A from ⟨0,by simp,by simp⟩)
  have hev : ev k≤rayleighMax A := by
    have hnorm : ‖b k‖=1 := b.norm_eq_one k
    have he : A (b k)=(ev k) • b k := h.apply_eigenvectorBasis (spatialFinrank n) k
    have hinner : ⟪A (b k),b k⟫_ℝ=ev k := by
      rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hnorm]
      ring
    apply le_csSup (rayleighSet_bddAbove A)
    exact ⟨b k,(by rw [mem_closedBall,dist_zero_right,hnorm]),hinner⟩
  refine le_antisymm ?_ (max_le hR0 hev)
  apply (rayleighMax_le_iff A (le_max_left _ _)).mpr
  intro e
  rw [hQ,←b.sum_sq_inner_right,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right ((hmax i).trans (le_max_right _ _)) (sq_nonneg _)

theorem contactOpening_literal_eigenvalue {n : ℕ} (hn : 0<n)
    {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v) {a0 : ℝ} (ha0 : 1≤a0)
    (z : OrdinaryST n) :
    contactOpening v a0 z=max a0 (max (largestSpatialEigenvalue hn hv z)
      (max (-timeDerivative v z) (‖spatialGradient v z‖^2/(2*v z)))) := by
  unfold contactOpening largestSpatialEigenvalue
  rw [rayleighMax_topEigenvalue hn (actualSpatialHessian_isSymmetric hv z)]
  have ha00 : 0≤a0 := zero_le_one.trans ha0
  simp only [max_assoc]
  rw [←max_assoc a0 0,max_eq_left ha00]

end Caloric.Actual
