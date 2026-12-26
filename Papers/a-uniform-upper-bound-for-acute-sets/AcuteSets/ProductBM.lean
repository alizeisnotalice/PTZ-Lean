import AcuteSets.SecondSpread
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise
variable {n : ℕ}

/-- Actual product coordinates onto (d+d)-dimensional real coordinates,
with both product Euclidean volume factors preserved. -/
def pairCoords (d : ℕ) : (Point d×Point d) ≃L[ℝ] R193.Actual.RealCoords (d+d) :=
  ((coord d).prod (coord d)).trans
    ((ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin d) (Fin d) (fun _=>ℝ)).symm.trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (d+d)=>ℝ) finSumFinEquiv))

theorem pairCoords_preserving (d : ℕ) : MeasurePreserving (pairCoords d)
    ((volume : Measure (Point d)).prod (volume : Measure (Point d))) volume := by
  have h1 := (coord_preserving d).prod (coord_preserving d)
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d⊕Fin d=>ℝ)
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : Fin (d+d)=>ℝ) finSumFinEquiv
  exact h3.comp (h2.comp h1)

/-- True product-space Brunn–Minkowski, transferred to the exact pinned
full real product theorem, not a model of independent cells. -/
theorem BM_mul_product {A G D : Set (Point (n+1)×Point (n+1))}
    (hA : MeasurableSet A) (hG : MeasurableSet G) (hD : MeasurableSet D)
    {α β : ℝ} (ha : 0<α) (hb : 0<β) (hab : α+β=1)
    (hsub : α • A+β • G⊆D) :
    (volume A)^α*(volume G)^β≤volume D := by
  let T := pairCoords (n+1)
  have hpres : MeasurePreserving T.toHomeomorph volume volume := pairCoords_preserving (n+1)
  have hm := T.toHomeomorph.measurableEmbedding
  have hiA := hm.measurableSet_image.mpr hA
  have hiG := hm.measurableSet_image.mpr hG
  have hiD := hm.measurableSet_image.mpr hD
  have hTsub : α • (T '' A)+β • (T '' G)⊆T '' D := by
    rintro x ⟨y,⟨p,⟨a,ha',rfl⟩,rfl⟩,z,⟨q,⟨g,hg',rfl⟩,rfl⟩,rfl⟩
    refine ⟨α • a+β • g,hsub (add_mem_add (smul_mem_smul_set ha') (smul_mem_smul_set hg')),?_⟩
    rw [map_add,map_smul,map_smul]
  have hh := R193.Actual.actual_BM_mul hiA hiG hiD ha hb hab hTsub
  have hvol (U : Set (Point (n+1)×Point (n+1))) (hU : MeasurableSet U) : volume (T.toHomeomorph '' U)=volume U := by
    rw [←hpres.measure_preimage (hm.measurableSet_image.mpr hU).nullMeasurableSet,
      show T.toHomeomorph ⁻¹' (T.toHomeomorph '' U)=U from preimage_image_eq _ T.toHomeomorph.injective]
  rwa [hvol A hA,hvol G hG,hvol D hD] at hh

end AcuteSets
