import Caloric.JWTreeContent
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Transfer true unrestricted Hausdorff content and the quantitative
compact Frostman probability to the Euclidean metric. The sup-norm
binary chart is *not* declared isometric. The two explicit Mathlib
Lipschitz/antilipschitz constants handle the two separate directions.
Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators Classical
namespace Caloric.JWFrostman
open Set Filter MeasureTheory Metric Finset

theorem jwHausdorffContent_lipschitz {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {L : ℝ≥0} (hL : 0<L) {f : X→Y} (hf : LipschitzWith L f)
    (s : ℝ) (hs : 0≤s) (E : Set X) :
    jwHausdorffContent s (f '' E)≤(L:ℝ≥0∞)^s*jwHausdorffContent s E := by
  let B : ℝ≥0∞ := (L:ℝ≥0∞)^s
  have hB0 : B≠0 := (ENNReal.rpow_pos (by exact_mod_cast hL) ENNReal.coe_ne_top).ne'
  have hBtop : B≠∞ := ENNReal.rpow_ne_top_of_nonneg hs ENNReal.coe_ne_top
  change jwHausdorffContent s (f '' E)≤B*jwHausdorffContent s E
  unfold jwHausdorffContent
  rw [ENNReal.mul_iInf_of_ne hB0 hBtop]
  apply le_iInf
  intro T
  rw [ENNReal.mul_iInf_of_ne hB0 hBtop]
  apply le_iInf
  intro hT
  let S (n : ℕ) := f '' T n
  have hS : f '' E⊆⋃n,S n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩:=mem_iUnion.mp (hT hx)
    exact mem_iUnion.mpr ⟨n,mem_image_of_mem f hn⟩
  refine (iInf_le_of_le S (iInf_le _ hS)).trans ?_
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  apply iSup_le
  intro hn
  have hTn : (T n).Nonempty:=image_nonempty.mp hn
  have hd := ENNReal.rpow_le_rpow (hf.ediam_image_le (T n)) hs
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs] at hd
  exact hd.trans (mul_le_mul_right (le_iSup (fun _ : (T n).Nonempty=>ediam (T n)^s) hTn) B)

abbrev PlaneParam (D : ℕ) := EuclideanSpace ℝ (Fin D)
def jwEuclideanChart (D : ℕ) : Param D→PlaneParam D := WithLp.toLp 2

def jwEuclideanChartLipschitz (D : ℕ) : ℝ≥0 :=
  (Fintype.card (Fin D):ℝ≥0)^(1/(2:ℝ≥0∞)).toReal

theorem jwEuclideanChart_lip (D : ℕ) :
    LipschitzWith (jwEuclideanChartLipschitz D) (jwEuclideanChart D) :=
  PiLp.lipschitzWith_toLp 2 (fun (_ : Fin D)=>ℝ)

theorem jwEuclideanChart_inverse_lip (D : ℕ) :
    LipschitzWith 1 (@WithLp.ofLp 2 (Fin D→ℝ)) :=
  PiLp.lipschitzWith_ofLp 2 (fun (_ : Fin D)=>ℝ)

/-- Quantitative growth of an actual Euclidean probability on a
compact subset of the unit coordinate cube, controlled by the true
sup-coordinate Hausdorff content of the same compact. -/
theorem compact_frostman_euclidean_content {D : ℕ} (E : Set (PlaneParam D))
    (hE : IsCompact E)
    (hCube : WithLp.ofLp '' E⊆unitCube D)
    (t : NNReal) (hC : 0<jwHausdorffContent (t:ℝ) (WithLp.ofLp '' E)) :
    ∃σ:Measure (PlaneParam D),IsProbabilityMeasure σ∧σ Eᶜ=0∧
      ∀x:PlaneParam D,∀r:ℝ,0<r→σ (ball x r)≤
        (1+(jwHausdorffContent (t:ℝ) (WithLp.ofLp '' E))⁻¹*
          (7:ℝ≥0∞)^D*(2:ℝ≥0∞)^(t:ℝ))*ENNReal.ofReal (r^(t:ℝ)):=by
  let K : Set (Param D):=WithLp.ofLp '' E
  have hK : IsCompact K:=hE.image (jwEuclideanChart_inverse_lip D).continuous
  obtain ⟨ν,hν,hNull,hGrowth⟩:=compact_frostman_content_exact K hK hCube t hC
  letI:IsProbabilityMeasure ν:=hν
  let F:=jwEuclideanChart D
  let σ:=ν.map F
  have hF : Measurable F := (jwEuclideanChart_lip D).continuous.measurable
  refine ⟨σ,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance,?_,?_⟩
  · rw [Measure.map_apply hF hE.measurableSet.compl]
    apply measure_mono_null _ hNull
    intro y hy hyK
    obtain ⟨z,hz,rfl⟩:=hyK
    exact hy (by simpa [F,jwEuclideanChart] using hz)
  · intro x r hr
    rw [Measure.map_apply hF measurableSet_ball]
    apply (measure_mono (t:=ball (WithLp.ofLp x) r) ?_).trans (hGrowth _ _ hr)
    intro y hy
    have h1 : dist (F y) x<r:=hy
    have h2:= (jwEuclideanChart_inverse_lip D).dist_le_mul (F y) x
    simp only [NNReal.coe_one,one_mul] at h2
    simpa [F,jwEuclideanChart,one_mul] using h2.trans_lt h1

#print axioms jwHausdorffContent_lipschitz
#print axioms jwEuclideanChart_lip
#print axioms compact_frostman_euclidean_content
end Caloric.JWFrostman
