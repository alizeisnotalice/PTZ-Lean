import AcuteSets.InteriorDensity

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal
variable {n m : ℕ}

/-- Genuine zero-in-first-coordinate linear embedding of the tangential
real coordinate space. -/
def zeroConsLin : R193.Actual.RealCoords n →ₗ[ℝ] R193.Actual.RealCoords (n+1) where
  toFun := realCons 0
  map_add' x y := by funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [realCons]
  map_smul' a x := by funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [realCons]

def facetLinear (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (v : Point (n+1)) : R193.Actual.RealCoords n →ₗ[ℝ] ℝ :=
  (innerₗ (Point (n+1)) v).comp ((basisCoords B).symm.toLinearMap.comp zeroConsLin)

theorem facetPoint_decomp (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (h : ℝ) (z : R193.Actual.RealCoords n) :
    facetPoint B h z=h • B 0+(basisCoords B).symm (realCons 0 z) := by
  apply (basisCoords B).injective
  rw [facetPoint,map_add,map_smul,(basisCoords B).apply_symm_apply,(basisCoords B).apply_symm_apply,basisCoords_normal]
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [realCons]

theorem facetLinear_eval (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (v : Point (n+1))
    (h : ℝ) (z : R193.Actual.RealCoords n) : ⟪v,facetPoint B h z⟫_ℝ=h*⟪v,B 0⟫_ℝ+facetLinear B v z := by
  rw [facetPoint_decomp,inner_add_right,real_inner_smul_right]
  rfl

/-- A functional vanishing on every tangential direction is exactly a
multiple of the normal functional on the whole real Euclidean space. -/
theorem facetLinear_zero_pair (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (v : Point (n+1)) (hL : facetLinear B v=0) (x : Point (n+1)) :
    ⟪v,x⟫_ℝ=⟪v,B 0⟫_ℝ*⟪B 0,x⟫_ℝ := by
  let t := basisCoords B x 0
  let z := Fin.tail (basisCoords B x)
  have he : facetPoint B t z=x := by
    unfold facetPoint
    change (basisCoords B).symm (Fin.cons (basisCoords B x 0) (Fin.tail (basisCoords B x)))=x
    rw [Fin.cons_self_tail,(basisCoords B).symm_apply_apply]
  have hh := facetLinear_eval B v t z
  rw [hL,LinearMap.zero_apply,add_zero,he] at hh
  change ⟪v,x⟫_ℝ=(basisCoords B x 0)*⟪v,B 0⟫_ℝ at hh
  rw [basisCoords_first,mul_comm] at hh
  exact hh

/-- Affine nonzero linear level sets are null in the actual tangential
product Haar volume, without ambient-volume substitution. -/
theorem coords_affine_null {L : R193.Actual.RealCoords n →ₗ[ℝ] ℝ} (hL : L≠0) (c : ℝ) :
    volume {z | L z=c}=0 := by
  have hk : LinearMap.ker L≠⊤ := by
    intro h
    exact hL (LinearMap.ker_eq_top.mp h)
  have hnull := Measure.addHaar_submodule (volume : Measure (R193.Actual.RealCoords n)) (LinearMap.ker L) hk
  rcases eq_empty_or_nonempty {z : R193.Actual.RealCoords n | L z=c} with he|⟨y,hy⟩
  · rw [he,measure_empty]
  · have hs : {z : R193.Actual.RealCoords n | L z=c}=({y}:Set _)+(LinearMap.ker L : Set (R193.Actual.RealCoords n)) := by
      ext z;constructor
      · intro hz
        refine ⟨y,mem_singleton y,z-y,?_,by change y+(z-y)=z; rw [add_comm y (z-y),sub_add_cancel]⟩
        apply LinearMap.mem_ker.mpr
        change L (z-y)=0
        rw [map_sub,hz,hy,sub_self]
      · rintro ⟨a,ha,w,hw,rfl⟩
        have he := mem_singleton_iff.mp ha;subst a
        change L (y+w)=c
        rw [map_add,hy,LinearMap.mem_ker.mp hw,add_zero]
    rw [hs,coords_translate_volume,hnull]

/-- Distinct constraints meet an open-area facet only in a null set in
its own (d−1)-dimensional measure. Positive thresholds rule out opposite
parallel faces meeting; duplicate pairs have already been excluded. -/
theorem facet_constraint_tie_null (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hb : ∀ i,0<b i) (hp : Function.Injective (fun i=>(N i,b i)))
    {i j : Fin (m+1)} (hij : i≠j) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) :
    volume {z : R193.Actual.RealCoords n | ⟪N j,facetPoint B (b i) z⟫_ℝ=b j}=0 := by
  by_cases hL : facetLinear B (N j)=0
  · have he : {z : R193.Actual.RealCoords n | ⟪N j,facetPoint B (b i) z⟫_ℝ=b j}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have h := facetLinear_eval B (N j) (b i) z
      rw [hL,LinearMap.zero_apply,add_zero,hB,hz] at h
      have hc : 0<⟪N j,N i⟫_ℝ := by
        by_contra! hh
        have hbad := mul_nonpos_of_nonneg_of_nonpos (hb i).le hh
        linarith [hb j]
      have hself := facetLinear_zero_pair B (N j) hL (N j)
      rw [hB,real_inner_self_eq_norm_sq,hN j,one_pow,real_inner_comm (N j) (N i)] at hself
      have hc1 : ⟪N j,N i⟫_ℝ=1 := by
        have hs : ⟪N j,N i⟫_ℝ^2=1^2 := by nlinarith [hself]
        exact le_antisymm ((sq_le_sq₀ hc.le zero_le_one).mp hs.le) ((sq_le_sq₀ zero_le_one hc.le).mp hs.ge)
      have hn : ‖N j-N i‖^2=0 := by rw [norm_sub_sq_real,hN j,hN i,hc1];norm_num
      have hNi : N j=N i := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
      rw [hc1,mul_one] at h
      exact hij (hp (Prod.ext hNi.symm h.symm))
    rw [he,measure_empty]
  · have he : {z : R193.Actual.RealCoords n | ⟪N j,facetPoint B (b i) z⟫_ℝ=b j}=
      {z | facetLinear B (N j) z=b j-b i*⟪N j,B 0⟫_ℝ} := by
      ext z; change ⟪N j,facetPoint B (b i) z⟫_ℝ=b j ↔ facetLinear B (N j) z=b j-b i*⟪N j,B 0⟫_ℝ
      rw [facetLinear_eval]; constructor <;> intro h <;> linarith
    rw [he]
    exact coords_affine_null hL _

/-- Closed-face base, in literal facet-plane coordinates. -/
def closedFacetBase (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) : Set (R193.Actual.RealCoords n) :=
  {z | facetPoint B (b i) z∈halfspaceBody N b}

/-- True surface area agrees on the closed and relatively open facet
base. All face intersections have actually been shown null. -/
theorem closedFacetBase_ae_eq (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hb : ∀ i,0<b i) (hp : Function.Injective (fun i=>(N i,b i)))
    (i : Fin (m+1)) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) :
    closedFacetBase N b i B=ᵐ[(volume : Measure (R193.Actual.RealCoords n))] facetBase N b i B := by
  apply ae_eq_set.mpr
  constructor
  · apply measure_mono_null (t:=⋃ j : Fin (m+1), ⋃ _ : i≠j,{z : R193.Actual.RealCoords n | ⟪N j,facetPoint B (b i) z⟫_ℝ=b j})
    · intro z hz
      have hC : facetPoint B (b i) z∈halfspaceBody N b := hz.1
      have hn : ¬facetPoint B (b i) z∈openFacet N b i := hz.2
      by_contra hs
      apply hn
      refine ⟨by rw [←hB,facetPoint_plane],?_⟩
      intro j hj
      have hle := hC j
      apply lt_of_le_of_ne hle
      intro he
      exact hs (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj.symm,he⟩⟩)
    · apply measure_iUnion_null
      intro j
      apply measure_iUnion_null
      intro hj
      exact facet_constraint_tie_null N b hN hb hp hj B hB
  · have hs : facetBase N b i B⊆closedFacetBase N b i B := fun _ hz=>openFacet_subset_body N b i hz
    rw [diff_eq_empty.mpr hs,measure_empty]

end AcuteSets
