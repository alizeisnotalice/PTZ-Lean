import AcuteSets.FacetSlack
import AcuteSets.OverlapLoss

noncomputable section
namespace AcuteSets
open MeasureTheory Set Metric
open scoped InnerProductSpace Pointwise ENNReal
variable {d m : ℕ}

/-- True inner parallel body using the actual finite supporting
halfspaces with unit normals. -/
def erodedBody (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) (r : ℝ) : Set (Point d) :=
  {x | ∀ i, ⟪N i,x⟫_ℝ≤b i-r}

theorem erodedBody_literal (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (hN : ∀ i, ‖N i‖=1) {r : ℝ} (hr : 0≤r) :
    erodedBody N b r={x | closedBall x r⊆halfspaceBody N b} := by
  ext x
  change (∀ i, ⟪N i,x⟫_ℝ≤b i-r) ↔ closedBall x r⊆halfspaceBody N b
  rw [halfspaceBody,ball_subset_halfspaces N b hN x hr]
  constructor <;> intro h i <;> linarith [h i]

theorem erodedBody_compact {N : Fin (m+1) → Point d} {b : Fin (m+1) → ℝ}
    (hC : IsCompact (halfspaceBody N b)) {r : ℝ} (hr : 0≤r) :
    IsCompact (erodedBody N b r) := by
  apply hC.of_isClosed_subset
  · have he : erodedBody N b r=⋂ i, {x | ⟪N i,x⟫_ℝ≤b i-r} := by ext x; simp [erodedBody]
    rw [he]
    exact isClosed_iInter fun i=>isClosed_le (continuous_const.inner continuous_id) continuous_const
  · intro x hx i
    exact (hx i).trans (sub_le_self _ hr)

/-- Erosion interpolation is an exact subset relation of actual bodies. -/
theorem erodedBody_mix (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (r s a c : ℝ) (ha : 0≤a) (hc : 0≤c) (hac : a+c=1) :
    a • erodedBody N b r+c • erodedBody N b s⊆erodedBody N b (a*r+c*s) := by
  rintro x ⟨u,⟨p,hp,rfl⟩,v,⟨q,hq,rfl⟩,rfl⟩ i
  change ⟪N i,a • p+c • q⟫_ℝ≤b i-(a*r+c*s)
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hp i) ha
  have h2 := mul_le_mul_of_nonneg_left (hq i) hc
  nlinarith [congrArg (fun t : ℝ=>t*b i) hac]

/-- Actual inner parallel volumes satisfy the multiplicative
log-concavity inequality. This is the real geometric part of the erosion
function F in Lemma 4.2, not an assumed distributional property. -/
theorem erodedBody_BM {N : Fin (m+1) → Point d} {b : Fin (m+1) → ℝ}
    (hC : IsCompact (halfspaceBody N b)) {r s a c : ℝ}
    (hr : 0≤r) (hs : 0≤s) (ha : 0<a) (hc : 0<c) (hac : a+c=1) :
    (volume.real (erodedBody N b r))^a*(volume.real (erodedBody N b s))^c≤
      volume.real (erodedBody N b (a*r+c*s)) :=
  BM_mul_euclidean_real (erodedBody_compact hC hr) (erodedBody_compact hC hs)
    (erodedBody_compact hC (by positivity)) ha hc hac (erodedBody_mix N b r s a c ha.le hc.le hac)

/-- The actual exterior parallel body C+sB, not an abstract scalar V. -/
def outerParallel (C : Set (Point d)) (s : ℝ) : Set (Point d) :=
  C+s • closedBall (0:Point d) 1

theorem outerParallel_compact {C : Set (Point d)} (hC : IsCompact C) (s : ℝ) :
    IsCompact (outerParallel C s) := hC.add ((isCompact_closedBall _ _).smul s)

/-- Minkowski interpolation between two true outer parallel bodies. -/
theorem outerParallel_mix {C : Set (Point d)} (hC : Convex ℝ C) {r s a b : ℝ}
    (hr : 0≤r) (hs : 0≤s) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a • outerParallel C r+b • outerParallel C s⊆outerParallel C (a*r+b*s) := by
  rintro x ⟨u,⟨p,⟨p',hp,z,⟨z',hz,rfl⟩,rfl⟩,rfl⟩,
      v,⟨q,⟨q',hq,w,⟨w',hw,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  have hpq := hC hp hq ha hb hab
  by_cases h0 : a*r+b*s=0
  · have har : a*r=0 := by nlinarith [mul_nonneg ha hr,mul_nonneg hb hs]
    have hbs : b*s=0 := by nlinarith [mul_nonneg ha hr,mul_nonneg hb hs]
    refine ⟨a • p'+b • q',hpq,0,?_,?_⟩
    · exact ⟨0,by simp,by simp⟩
    · have he : a • (r • z')=0 := by rw [smul_smul,har,zero_smul]
      have hf : b • (s • w')=0 := by rw [smul_smul,hbs,zero_smul]
      simp [smul_add,he,hf]
  · have ht : 0<a*r+b*s := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hco : a*r/(a*r+b*s)+b*s/(a*r+b*s)=1 := by rw [←add_div,div_self h0]
    have hh := (convex_closedBall (0:Point d) 1) hz hw
      (div_nonneg (mul_nonneg ha hr) ht.le) (div_nonneg (mul_nonneg hb hs) ht.le) hco
    refine ⟨a • p'+b • q',hpq,_,smul_mem_smul_set hh,?_⟩
    have h1 : (a*r+b*s)*(a*r/(a*r+b*s))=a*r := by field_simp [h0]
    have h2 : (a*r+b*s)*(b*s/(a*r+b*s))=b*s := by field_simp [h0]
    rw [smul_add,smul_smul,smul_smul,h1,h2]
    module

/-- Actual outer parallel volumes are log-concave. Combined with the
first-order facet prism estimate this yields the outer density bound. -/
theorem outerParallel_BM {C : Set (Point d)} (hC : IsCompact C) (hconv : Convex ℝ C)
    {r s a b : ℝ} (hr : 0≤r) (hs : 0≤s) (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    (volume.real (outerParallel C r))^a*(volume.real (outerParallel C s))^b≤
      volume.real (outerParallel C (a*r+b*s)) :=
  BM_mul_euclidean_real (outerParallel_compact hC r) (outerParallel_compact hC s)
    (outerParallel_compact hC _) ha hb hab (outerParallel_mix hconv hr hs ha.le hb.le hab)

end AcuteSets
