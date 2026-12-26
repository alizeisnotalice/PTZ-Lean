import AcuteSets.GaussianMoments

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal BigOperators
variable {n m : ℕ}

def surfaceWeight (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (i : Fin (m+1)) : ℝ :=
  volume.real (facetBase N b i (B i))/volume.real (halfspaceBody N b)

theorem surfaceWeight_nonneg (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (i : Fin (m+1)) :
    0≤surfaceWeight N b B i := by unfold surfaceWeight; positivity

theorem surfaceWeight_sum (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (hpos : 0<volume.real (halfspaceBody N b))
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) :
    ∑ i,surfaceWeight N b B i=1 := by
  unfold surfaceWeight
  rw [←Finset.sum_div,←facetArea,hA,div_self hpos.ne']

theorem surfaceSpeed_weights (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (v : Point (n+1)) :
    surfaceSpeed N b B v=(1/2:ℝ)*∑ i,surfaceWeight N b B i*|⟪N i,v⟫_ℝ| := by
  unfold surfaceSpeed surfaceWeight
  simp_rw [div_mul_eq_mul_div]
  rw [←Finset.sum_div]
  have hsum : (∑ i,volume.real (facetBase N b i (B i))*|⟪N i,v⟫_ℝ|)=
      ∑ i,|⟪N i,v⟫_ℝ| *volume.real (facetBase N b i (B i)) := Finset.sum_congr rfl fun i _=>mul_comm _ _
  rw [hsum,one_mul,div_div,mul_comm (volume.real (halfspaceBody N b)) 2]

theorem weighted_scalar_square {ι : Type*} [Fintype ι] (w x : ι→ℝ)
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) :
    (∑ i,w i*x i)^2≤∑ i,w i*x i^2 := by
  let M := ∑ i,w i*x i
  have h : 0≤∑ i,w i*(x i-M)^2 := Finset.sum_nonneg fun i _=>mul_nonneg (hw i) (sq_nonneg _)
  have he : (∑ i,w i*(x i-M)^2)=(∑ i,w i*x i^2)-2*M*M+M^2 := by
    calc
      _ = ∑ i,(w i*x i^2-2*M*(w i*x i)+M^2*w i) := by apply Finset.sum_congr rfl;intro i _;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hs,mul_one]
  rw [he] at h
  change M^2≤∑ i,w i*x i^2
  linarith

theorem surfaceSpeed_sq_bound (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (hpos : 0<volume.real (halfspaceBody N b)) (hA : facetArea N b B=volume.real (halfspaceBody N b))
    (v : Point (n+1)) :
    (surfaceSpeed N b B v)^2≤(1/4:ℝ)*∑ i,surfaceWeight N b B i*⟪N i,v⟫_ℝ^2 := by
  have h := weighted_scalar_square (surfaceWeight N b B) (fun i=>|⟪N i,v⟫_ℝ|)
    (surfaceWeight_nonneg N b B) (surfaceWeight_sum N b B hpos hA)
  simp only [sq_abs] at h
  rw [surfaceSpeed_weights,mul_pow]
  norm_num
  exact h

theorem surfaceSpeed_gaussian_moments (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (hN : ∀ i,‖N i‖=1) (hpos : 0<volume.real (halfspaceBody N b))
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) :
    Integrable (surfaceSpeed N b B) (standardGaussian (n+1)) ∧
    Integrable (fun v=>(surfaceSpeed N b B v)^2) (standardGaussian (n+1)) ∧
    (∫ v,surfaceSpeed N b B v ∂standardGaussian (n+1))=(Real.sqrt (2*Real.pi))⁻¹ ∧
    (∫ v,surfaceSpeed N b B v ∂standardGaussian (n+1))<2/5 ∧
    (∫ v,(surfaceSpeed N b B v)^2 ∂standardGaussian (n+1))≤1/4 := by
  let μ := standardGaussian (n+1)
  let w := surfaceWeight N b B
  have hM := fun i=>standardGaussian_unit_moments (hN i)
  have hi1 (i : Fin (m+1)) : Integrable (fun v : Point (n+1)=>w i*|⟪N i,v⟫_ℝ|) μ := (hM i).1.const_mul _
  have hi2 (i : Fin (m+1)) : Integrable (fun v : Point (n+1)=>w i*⟪N i,v⟫_ℝ^2) μ := (hM i).2.1.const_mul _
  have hS1 := (integrable_finset_sum Finset.univ (fun i _=>hi1 i)).const_mul (1/2:ℝ)
  have hS2 := (integrable_finset_sum Finset.univ (fun i _=>hi2 i)).const_mul (1/4:ℝ)
  have hI : Integrable (surfaceSpeed N b B) μ := by
    convert hS1 using 1
    funext v
    exact surfaceSpeed_weights N b B v
  have hQ : Integrable (fun v=>(surfaceSpeed N b B v)^2) μ := by
    apply hS2.mono' ((surfaceSpeed_continuous N b B).pow 2).aestronglyMeasurable
    apply ae_of_all
    intro v
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact surfaceSpeed_sq_bound N b B hpos hA v
  have hmean : ∫ v,surfaceSpeed N b B v ∂μ=(Real.sqrt (2*Real.pi))⁻¹ := by
    simp_rw [surfaceSpeed_weights]
    rw [integral_const_mul,integral_finset_sum _ (fun i _=>hi1 i)]
    have hm1 (i : Fin (m+1)) : (∫ v,|⟪N i,v⟫_ℝ| ∂μ)=2/Real.sqrt (2*Real.pi) := (hM i).2.2.1
    simp_rw [integral_const_mul,hm1]
    rw [←Finset.sum_mul,surfaceWeight_sum N b B hpos hA,one_mul]
    ring
  refine ⟨hI,hQ,hmean,?_,?_⟩
  · have hh := gaussianReal_abs_moment_lt
    rw [gaussianReal_abs_moment] at hh
    rw [hmean]
    linarith [show 2/(Real.sqrt (2*Real.pi))=2*(Real.sqrt (2*Real.pi))⁻¹ by ring]
  · have hh := integral_mono hQ hS2 (surfaceSpeed_sq_bound N b B hpos hA)
    rw [integral_const_mul,integral_finset_sum _ (fun i _=>hi2 i)] at hh
    have hm2 (i : Fin (m+1)) : (∫ v,⟪N i,v⟫_ℝ^2 ∂μ)=1 := (hM i).2.2.2
    simp_rw [integral_const_mul,hm2,mul_one] at hh
    rw [surfaceWeight_sum N b B hpos hA,mul_one] at hh
    exact hh

end AcuteSets
