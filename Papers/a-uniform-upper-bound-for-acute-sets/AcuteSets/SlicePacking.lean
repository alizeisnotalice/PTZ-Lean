import AcuteSets.ProjectionLaw
import AcuteSets.CapComparison

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

def productCell (D : Set (R193.Actual.RealCoords (n+1))) (p : R193.Actual.RealCoords (n+1)) :
    Set (R193.Actual.RealCoords (n+1)) := (1/2:ℝ) • (({p}:Set _)+D)

/-- The section of a true parent cell at height v/2 is exactly the
translated and half-scaled section of D at height v-p₀. -/
theorem section_productCell (D : Set (R193.Actual.RealCoords (n+1)))
    (p : R193.Actual.RealCoords (n+1)) (v : ℝ) :
    sectionAt (productCell D p) (v/2) =
      (1/2:ℝ) • (({Fin.tail p}:Set (R193.Actual.RealCoords n))+sectionAt D (v-p 0)) := by
  ext z; constructor
  · intro hz
    obtain ⟨y,⟨q,hq,u,hu,rfl⟩,he⟩ := hz
    have hq' := mem_singleton_iff.mp hq
    subst q
    have h0 := congrFun he 0
    change (1/2:ℝ)*(p 0+u 0)=v/2 at h0
    have hU : u 0=v-p 0 := by linarith
    have hm : Fin.tail u∈sectionAt D (v-p 0) := by
      change Fin.cons (v-p 0) (Fin.tail u)∈D
      rw [←hU,Fin.cons_self_tail]; exact hu
    refine ⟨Fin.tail p+Fin.tail u,⟨Fin.tail p,mem_singleton _,Fin.tail u,hm,rfl⟩,?_⟩
    funext i
    exact congrFun he i.succ
  · rintro ⟨y,⟨q,hq,u,hu,rfl⟩,rfl⟩
    have hq' := mem_singleton_iff.mp hq
    subst q
    change realCons (v/2) ((1/2:ℝ) • (Fin.tail p+u))∈productCell D p
    refine ⟨p+realCons (v-p 0) u,⟨p,mem_singleton _,realCons (v-p 0) u,hu,rfl⟩,?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [realCons]; ring
    · simp [realCons,Fin.tail] <;> ring

/-- Exact Euclidean product (n-dimensional slice) translation volume. -/
theorem coords_translate_volume (p : R193.Actual.RealCoords n) (A : Set (R193.Actual.RealCoords n)) :
    volume (({p}:Set _)+A)=volume A := by
  have he : ({p}:Set (R193.Actual.RealCoords n))+A=(fun x : R193.Actual.RealCoords n => x+ -p) ⁻¹' A := by
    ext x;constructor
    · rintro ⟨y,hy,z,hz,rfl⟩
      have hp := mem_singleton_iff.mp hy; subst y
      change p+z+ -p∈A
      rwa [show p+z+ -p=z by abel]
    · intro hx
      refine ⟨p,mem_singleton _,x+ -p,hx,?_⟩
      simp [add_assoc,add_comm,add_left_comm]
  rw [he,measure_preimage_add_right]

theorem section_productCell_volume (D : Set (R193.Actual.RealCoords (n+1)))
    (p : R193.Actual.RealCoords (n+1)) (v : ℝ) :
    volume.real (sectionAt (productCell D p) (v/2))=(1/2:ℝ)^n*volume.real (sectionAt D (v-p 0)) := by
  rw [section_productCell,measureReal_def,Measure.addHaar_smul_of_nonneg _ (by norm_num),
    coords_translate_volume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←measureReal_def]
  congr 1
  simp [R193.Actual.RealCoords,Module.finrank_pi]

/-- Midpoint half-difference of two genuine B sections is in the
central D section, provided the actual Minkowski identity B−B=2D. -/
theorem central_slice_halfDiff {B D : Set (R193.Actual.RealCoords (n+1))}
    (he : B-B=(2:ℝ) • D) (t : ℝ) :
    (1/2:ℝ) • sectionAt B t+(1/2:ℝ) • (-sectionAt B t)⊆sectionAt D 0 := by
  rintro x ⟨u,⟨p,hp,rfl⟩,v,⟨q,hq,rfl⟩,rfl⟩
  have hq' : -q∈sectionAt B t := by simpa using hq
  have hh : realCons t p-realCons t (-q)∈B-B := sub_mem_sub hp hq'
  rw [he] at hh
  obtain ⟨z,hz,hzEq⟩ := hh
  have heq : realCons 0 ((1/2:ℝ) • p+(1/2:ℝ) • q)=z := by
    funext i
    have hi := congrFun hzEq i
    refine Fin.cases ?_ (fun j=>?_) i
    · have h0 := congrFun hzEq 0
      simp [realCons] at h0 ⊢
      linarith
    · have hj := congrFun hzEq j.succ
      simp [realCons] at hj ⊢
      linarith
  change realCons 0 _∈D
  rwa [heq]

/-- Section volume bound used in the packet estimate. The central D
section is a genuine (d−1)-dimensional volume, not ambient d-volume. -/
theorem central_slice_volume_bound {B D : Set (R193.Actual.RealCoords (n+1))}
    (hB : IsCompact B) (hD : IsCompact D) (he : B-B=(2:ℝ) • D) (t : ℝ) :
    volume (sectionAt B t)≤volume (sectionAt D 0) := by
  have hh := R193.Actual.actual_BM_mul (sectionAt_measurable hB.measurableSet t)
    (sectionAt_measurable hB.measurableSet t).neg (sectionAt_measurable hD.measurableSet 0)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)+1/2=1) (central_slice_halfDiff he t)
  rw [sectionVolume_reflect,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2=1 by norm_num,ENNReal.rpow_one] at hh
  exact hh

/-- True finite family of cells whose closed-cell pairwise intersections
are Haar null has a.e. pairwise-null intersections of its actual slices. -/
theorem slices_pairwise_ae {ι : Type*} [Fintype ι] (cells : ι→Set (R193.Actual.RealCoords (n+1)))
    (hm : ∀ i, MeasurableSet (cells i)) (hd : Pairwise fun i j=>volume (cells i∩cells j)=0) :
    ∀ᵐ t ∂(volume : Measure ℝ), Pairwise fun i j=>volume (sectionAt (cells i) t∩sectionAt (cells j) t)=0 := by
  classical
  have hh (i j : ι) : ∀ᵐ t ∂(volume : Measure ℝ), i≠j →
      volume (sectionAt (cells i) t∩sectionAt (cells j) t)=0 := by
    by_cases he : i=j
    · exact ae_of_all _ (fun _ hh=>False.elim (hh he))
    have hμ : volume (cells i∩cells j)=0 := hd he
    rw [sectionAt_lintegral ((hm i).inter (hm j))] at hμ
    have hzero := (lintegral_eq_zero_iff (sectionVolume_measurable ((hm i).inter (hm j)))).mp hμ
    filter_upwards [hzero] with t ht _
    exact ht
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hh i j))] with t ht i j hij
  exact ht i j hij

/-- Summation of actual cell slice volumes inside a true measurable
container B, for almost every section. -/
theorem slice_cell_sum_ae {ι : Type*} [Fintype ι] (cells : ι→Set (R193.Actual.RealCoords (n+1)))
    {B : Set (R193.Actual.RealCoords (n+1))} (hm : ∀ i, IsCompact (cells i))
    (hB : IsCompact B) (hs : ∀ i, cells i⊆B) (hd : Pairwise fun i j=>volume (cells i∩cells j)=0) :
    ∀ᵐ t ∂(volume : Measure ℝ), (∑ i, volume.real (sectionAt (cells i) t))≤volume.real (sectionAt B t) := by
  classical
  filter_upwards [slices_pairwise_ae cells (fun i => (hm i).measurableSet) hd] with t ht
  have hpair : Pairwise (fun i j=>AEDisjoint (volume : Measure (R193.Actual.RealCoords n))
      (sectionAt (cells i) t) (sectionAt (cells j) t)) := fun i j hij=>ht hij
  have hs0 : (⋃ i,sectionAt (cells i) t)⊆sectionAt B t := iUnion_subset fun i _ hz=>hs i hz
  have hmeas (i : ι) := (sectionAt_compact (hm i) t).measurableSet
  have h := measureReal_biUnion_finset₀ (μ:=volume) (s:=Finset.univ)
    (f:=fun i=>sectionAt (cells i) t) (fun i _ j _ hij=>hpair hij)
    (fun i _=>(hmeas i).nullMeasurableSet) (fun i _=>(sectionAt_compact (hm i) t).measure_ne_top)
  have he : (⋃ b∈(Finset.univ : Finset ι), sectionAt (cells b) t)=(⋃ i,sectionAt (cells i) t) := by simp
  rw [he] at h
  rw [←h]
  exact measureReal_mono hs0 (sectionAt_compact hB t).measure_ne_top

end AcuteSets
