import AcuteSets.BetaThreshold
import Mathlib.Analysis.InnerProductSpace.Projection

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory Metric
open scoped InnerProductSpace Pointwise ENNReal
variable {n m : ℕ}

def normalPhi (s : ℝ) := gaussianPDFReal 0 1 s
def normalQ (s : ℝ) : ℝ := (gaussianReal 0 1).real (Ici s)

theorem normalPhi_pos (s : ℝ) : 0<normalPhi s := gaussianPDFReal_pos _ _ _ (by norm_num)
theorem normalQ_nonneg (s : ℝ) : 0≤normalQ s := measureReal_nonneg
theorem normalQ_le_one (s : ℝ) : normalQ s≤1 := measureReal_le_one
theorem normalQ_antitone : Antitone normalQ := fun _ _ h=>measureReal_mono (Ici_subset_Ici.mpr h)
theorem normalQ_measurable : Measurable normalQ := normalQ_antitone.measurable

theorem normalQ_integral (s : ℝ) :
    normalQ s=∫ z in Ici s,normalPhi z := by
  rw [normalQ,measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num)]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun z=>(normalPhi_pos z).le))

theorem normalQ_open (s : ℝ) :
    (gaussianReal 0 1).real (Ioi s)=normalQ s := by
  apply measureReal_congr
  apply ae_eq_set.mpr
  have he : Ioi s\Ici s=∅ := diff_eq_empty.mpr Ioi_subset_Ici_self
  rw [he,measure_empty]
  have hf : Ici s\Ioi s={s} := by ext z; simp
  rw [hf]
  exact ⟨rfl,gaussianReal_absolutelyContinuous 0 (v:=1) (by norm_num) (measure_singleton s)⟩

theorem gaussian_projection_tail {v : Point (n+1)} (hv : ‖v‖=1) (s : ℝ) :
    (standardGaussian (n+1)).real {g | s≤⟪v,g⟫_ℝ}=normalQ s := by
  have h := standardGaussian_unit_projection hv
  have hm : Measurable (fun g : Point (n+1)=>⟪v,g⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  have hh := congrArg (fun μ : Measure ℝ=>μ (Ici s)) h
  dsimp only at hh
  rw [Measure.map_apply hm measurableSet_Ici] at hh
  exact congrArg ENNReal.toReal hh

theorem gaussian_projection_tail_open {v : Point (n+1)} (hv : ‖v‖=1) (s : ℝ) :
    (standardGaussian (n+1)).real {g | s<⟪v,g⟫_ℝ}=normalQ s := by
  have h := standardGaussian_unit_projection hv
  have hm : Measurable (fun g : Point (n+1)=>⟪v,g⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  have hh := congrArg (fun μ : Measure ℝ=>μ (Ioi s)) h
  dsimp only at hh
  rw [Measure.map_apply hm measurableSet_Ioi] at hh
  exact (congrArg ENNReal.toReal hh).trans (normalQ_open s)

/-- True nearest supporting plane for every outside point of any compact
convex body, using actual nearest-point attainment and Hilbert projection. -/
theorem exterior_supporting_plane {C : Set (Point (n+1))} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {x : Point (n+1)} (hx : x∉C) :
    ∃ y∈C,∃ v : Point (n+1),‖v‖=1 ∧
      ⟪v,x-y⟫_ℝ=infDist x C ∧ ∀ z∈C,⟪v,z-y⟫_ℝ≤0 := by
  obtain ⟨y,hy,he⟩ := hC.exists_infDist_eq_dist hne x
  let d := infDist x C
  have hd : 0<d := (hC.isClosed.notMem_iff_infDist_pos hne).mp hx
  let v := d⁻¹ • (x-y)
  have hnorm : ‖x-y‖=d := by rw [←dist_eq_norm,←he]
  have hv : ‖v‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le),hnorm,inv_mul_cancel₀ hd.ne']
  refine ⟨y,hy,v,hv,?_,?_⟩
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hnorm]
    field_simp [hd.ne'] <;> dsimp only [d] <;> ring
  · have hmin : ‖x-y‖=⨅ w : C,‖x-w‖ := by
      rw [hnorm]
      dsimp only [d]
      rw [infDist_eq_iInf,show (fun w : C=>dist x w)=(fun w : C=>‖x-(w:Point (n+1))‖) by funext w;rw [dist_eq_norm]]
    have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hy).mp hmin
    intro z hz
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.le) (h z hz)

/-- Literal bound p_t(x)≤Q(s/t) for every exterior x. -/
theorem hitProbability_exterior_tail {C : Set (Point (n+1))} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {x : Point (n+1)} (hx : x∉C) {t : ℝ} (ht : 0<t) :
    hitProbability C t x≤normalQ (infDist x C/t) := by
  obtain ⟨y,hy,v,hv,he,hs⟩ := exterior_supporting_plane hC hconv hne hx
  have hnv : ‖-v‖=1 := by simpa using hv
  rw [←gaussian_projection_tail hnv]
  unfold hitProbability
  apply measureReal_mono _ (measure_ne_top _ _)
  intro g hg
  have h := hs (x+t • g) hg
  rw [show x+t • g-y=(x-y)+t • g by module,inner_add_right,real_inner_smul_right,he] at h
  change infDist x C/t≤⟪-v,g⟫_ℝ
  rw [inner_neg_left,div_le_iff₀ ht]
  linarith

/-- Literal interior inequality 1−p_t(x)≥Q(u/t), all true interior
points including boundaries, by a finite actual nearest facet. -/
theorem hitProbability_interior_tail (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) {x : Point (n+1)} (hx : x∈halfspaceBody N b)
    {t : ℝ} (ht : 0<t) :
    normalQ (infDist x (frontier (halfspaceBody N b))/t)≤1-hitProbability (halfspaceBody N b) t x := by
  let C := halfspaceBody N b
  obtain ⟨i,hi⟩ := minSlack_attained N b x
  rw [minSlack_eq_boundaryDist N b hN hC hx,hi,←gaussian_projection_tail_open (hN i)]
  let A := (fun g : Point (n+1)=>x+t • g) ⁻¹' C
  have hA : MeasurableSet A := hC.measurableSet.preimage (continuous_const.add (continuous_const.smul continuous_id)).measurable
  have hs : {g : Point (n+1) | slack N b i x/t<⟪N i,g⟫_ℝ}⊆Aᶜ := by
    intro g hg hgA
    have h := hgA i
    change ⟪N i,x+t • g⟫_ℝ≤b i at h
    rw [inner_add_right,real_inner_smul_right] at h
    change slack N b i x/t<⟪N i,g⟫_ℝ at hg
    have h' := (div_lt_iff₀ ht).mp hg
    unfold slack at h'
    linarith
  refine (measureReal_mono hs).trans_eq ?_
  rw [measureReal_compl hA,measureReal_univ_eq_one]
  rfl

end AcuteSets
