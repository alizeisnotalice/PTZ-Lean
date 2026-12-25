import R136.BVCoordinateFubini
import R17.ConeFamily
import Mathlib.MeasureTheory.Integral.Prod

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {n:ℕ}

def lineChart (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i:Fin (n+1)) :
    (ℝ×(Fin n→ℝ)) ≃ᵐ X (n+1) :=
  (R136.coordSplit i).symm.trans e.measurableEquiv.symm

lemma lineChart_preserving (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) :
    MeasurePreserving (lineChart e i) :=
  e.measurePreserving_measurableEquiv.symm.comp (R136.coordSplit_preserving i).symm

lemma coordSplit_symm_apply_same (i:Fin (n+1)) (t:ℝ) (z:Fin n→ℝ):
    ((R136.coordSplit i).symm (t,z)) i=t := by
  change (Fin.insertNth (α:=fun _=>ℝ) i t z) i=t
  simp

lemma coordSplit_symm_apply_other (i:Fin (n+1)) (t:ℝ) (z:Fin n→ℝ) (j:Fin n):
    ((R136.coordSplit i).symm (t,z)) (i.succAbove j)=z j := by
  change (Fin.insertNth (α:=fun _=>ℝ) i t z) (i.succAbove j)=z j
  simp

/-- Actual line chart of every Euclidean direction in an orthonormal
basis: no Jacobian factor is omitted. -/
theorem lineChart_affine (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (t:ℝ) (z:Fin n→ℝ) :
    lineChart e i (t,z)=lineChart e i (0,z)+t • e i := by
  apply e.repr.injective
  change e.repr (e.repr.symm ((R136.coordSplit i).symm (t,z))) =
    e.repr (e.repr.symm ((R136.coordSplit i).symm (0,z))+t • e i)
  rw [map_add,map_smul,e.repr.apply_symm_apply,e.repr.apply_symm_apply,e.repr_self]
  ext j
  by_cases hj:j=i
  · subst j
    simp only [PiLp.add_apply,PiLp.smul_apply,coordSplit_symm_apply_same,
      EuclideanSpace.single_apply,Pi.single_eq_same,smul_eq_mul,mul_one,zero_add,ite_true]
  · obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [PiLp.add_apply,PiLp.smul_apply,coordSplit_symm_apply_other,
      EuclideanSpace.single_apply,Pi.single_eq_of_ne (Fin.succAbove_ne i j'),smul_eq_mul,mul_zero,add_zero,hj,ite_false]

/-- Exact affine Haar-preserving chart, obtained by genuine rotation
and coordinate decomposition of Lebesgue measure. -/
def affineLineChart (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)) : (ℝ×(Fin n→ℝ))→X (n+1):=
    fun p=>a+lineChart e i p

lemma affineLineChart_preserving (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)):
    MeasurePreserving (affineLineChart e i a) :=
  (measurePreserving_add_left volume a).comp (lineChart_preserving e i)

/-- Genuine section support estimate: physical ball support of radius R
forces every transverse coordinate to have magnitude ≤R. -/
theorem affineLineChart_ball_coords (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)) {t R:ℝ} {z:Fin n→ℝ}
    (h:affineLineChart e i a (t,z)∈closedBall a R):
    |t|≤R ∧ ∀ j,|z j|≤R := by
  have H : ‖lineChart e i (t,z)‖≤R:=by simpa [affineLineChart,mem_closedBall,dist_eq_norm] using h
  change ‖e.repr.symm ((R136.coordSplit i).symm (t,z))‖≤R at H
  rw [e.repr.symm.norm_map] at H
  constructor
  · have hb := PiLp.norm_apply_le ((R136.coordSplit i).symm (t,z)) i
    rw [coordSplit_symm_apply_same,Real.norm_eq_abs] at hb
    exact hb.trans H
  · intro j
    have hb:=PiLp.norm_apply_le ((R136.coordSplit i).symm (t,z)) (i.succAbove j)
    rw [coordSplit_symm_apply_other,Real.norm_eq_abs] at hb
    exact hb.trans H

/-- Exact oriented Fubini formula, using actual Euclidean Haar measure.
The product normalization comes from R136.coordinate split and
orthonormality; t is literal signed distance along the unit normal. -/
theorem integral_affine_line_sections (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)) {H:X (n+1)→ℝ} (hH:Integrable H volume):
    (∫ x,H x ∂volume)=
      ∫ z:Fin n→ℝ,∫ t:ℝ,H (a+lineChart e i (0,z)+t • e i) ∂volume := by
  let E := ((lineChart e i).trans (MeasurableEquiv.addLeft a))
  have hE : MeasurePreserving E := affineLineChart_preserving e i a
  have hI : Integrable (fun p:ℝ×(Fin n→ℝ)=>H (E p)) volume :=
    (hE.integrable_comp_emb E.measurableEmbedding).mpr hH
  have hEq:=hE.integral_comp E.measurableEmbedding H
  rw [←hEq]
  change (∫ p:ℝ×(Fin n→ℝ),H (affineLineChart e i a p) ∂(volume.prod volume))=_
  have hI' : Integrable (fun p:ℝ×(Fin n→ℝ)=>H (affineLineChart e i a p)) (volume.prod volume):=hI
  rw [integral_prod_symm _ hI']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change H (a+lineChart e i (t,z))=H (a+lineChart e i (0,z)+t • e i)
  rw [lineChart_affine]
  congr 1
  abel

end
end R17
