import AcuteSets.HeatArrowCount

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n : ℕ}

/-- Actual Gaussian product law is absolutely continuous with respect
to true product Lebesgue measure, by finite-dimensional induction. -/
theorem gaussianProduct_ac : ∀ n,gaussianProduct n≪(volume : Measure (R193.Actual.RealCoords n)) := by
  intro n
  induction n with
  | zero =>
    rw [gaussianProduct,Measure.pi_of_empty _ 0]
    have he : (volume : Measure (R193.Actual.RealCoords 0))=Measure.dirac 0 := by
      rw [show (volume : Measure (R193.Actual.RealCoords 0))=Measure.pi (fun _ : Fin 0=>(volume : Measure ℝ)) by rfl,Measure.pi_of_empty _ 0]
    rw [he]
  | succ n ih =>
    let g := gaussianProduct_cons n
    let v := cons_preserving (n:=n)
    have h : ((gaussianReal 0 1).prod (gaussianProduct n))≪((volume : Measure ℝ).prod (volume : Measure (R193.Actual.RealCoords n))) :=
      (gaussianReal_absolutelyContinuous 0 (by norm_num)).prod ih
    have hcomp := h.map (f:=fun p : ℝ×R193.Actual.RealCoords n=>(Fin.cons p.1 p.2 : R193.Actual.RealCoords (n+1))) g.measurable
    rw [g.map_eq,v.map_eq] at hcomp
    exact hcomp

theorem standardGaussian_ac (n : ℕ) : standardGaussian n≪(volume : Measure (Point n)) := by
  have h := (gaussianProduct_ac n).map (f:=(coord n).symm) (coord n).symm.continuous.measurable
  have hm := (coord_preserving n).symm (coord n).toHomeomorph.toMeasurableEquiv
  have he : Measure.map (coord n).symm (volume : Measure (R193.Actual.RealCoords n))=(volume : Measure (Point n)) := hm.map_eq
  rw [he] at h
  exact h

/-- Every fixed positive-scale Gaussian displacement gives zero mass to
any ambient Lebesgue null set, all x, not merely almost every x. -/
theorem gaussian_hit_null {A : Set (Point (n+1))} (hA : volume A=0) (x : Point (n+1))
    {t : ℝ} (ht : 0<t) :
    standardGaussian (n+1) ((fun g=>x+t • g) ⁻¹' A)=0 := by
  apply standardGaussian_ac (n+1)
  have he : (fun g=>x+t • g) ⁻¹' A=t⁻¹ • (({-x}:Set (Point (n+1)))+A) := by
    ext g;constructor
    · intro hg
      refine ⟨t • g,⟨-x,mem_singleton _,x+t • g,hg,by module⟩,?_⟩
      change t⁻¹ • (t • g)=g
      rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
    · rintro ⟨z,⟨y,hy,w,hw,rfl⟩,rfl⟩
      have h := mem_singleton_iff.mp hy;subst y
      change x+t • (t⁻¹ • (-x+w))∈A
      rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul,←add_assoc,add_neg_cancel,zero_add]
      exact hw
  rw [he,Measure.addHaar_smul,volume_translate,hA,mul_zero]

end AcuteSets
