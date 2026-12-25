import R136.BVCoordinateFubini
import R136.BVCoordinateLine
import Mathlib.MeasureTheory.Integral.Prod

namespace R136
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {n:ℕ}

def lineChart (e:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1)) :
    (ℝ×(Fin n→ℝ)) ≃ᵐ BVSpace (n+1) :=
  (R136.coordSplit i).symm.trans e.measurableEquiv.symm

lemma lineChart_preserving (e:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)))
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
theorem lineChart_affine (e:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)))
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
def affineLineChart (e:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)))
    (i:Fin (n+1)) (a:BVSpace (n+1)) : (ℝ×(Fin n→ℝ))→BVSpace (n+1):=
    fun p=>a+lineChart e i p

lemma affineLineChart_preserving (e:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)))
    (i:Fin (n+1)) (a:BVSpace (n+1)):
    MeasurePreserving (affineLineChart e i a) :=
  (measurePreserving_add_left volume a).comp (lineChart_preserving e i)

/-- Genuine section support estimate: physical ball support of radius R
forces every transverse coordinate to have magnitude ≤R. -/
theorem affineLineChart_ball_coords (e:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)))
    (i:Fin (n+1)) (a:BVSpace (n+1)) {t R:ℝ} {z:Fin n→ℝ}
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
theorem integral_affine_line_sections (e:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)))
    (i:Fin (n+1)) (a:BVSpace (n+1)) {H:BVSpace (n+1)→ℝ} (hH:Integrable H volume):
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

variable {d:ℕ} [Nonempty (Fin d)]
theorem basis_with_unit_direction (n:BVSpace d) (hn:‖n‖=1) (i0:Fin d):
    ∃e:OrthonormalBasis (Fin d) ℝ (BVSpace d),e i0=n := by
  let v:Fin d→BVSpace d:=fun _=>n
  let S:Set (Fin d):={i0}
  have H:Orthonormal ℝ (S.restrict v):=by
    rw [orthonormal_iff_ite]
    intro i j
    have hi:i.1=i0:=i.2
    have hj:j.1=i0:=j.2
    have he:i=j:=Subtype.ext (hi.trans hj.symm)
    change @inner ℝ _ _ n n=(if i=j then 1 else 0)
    rw [if_pos he,real_inner_self_eq_norm_sq,hn,one_pow]
  obtain ⟨e,he⟩:=H.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin]:Module.finrank ℝ (BVSpace d)=Fintype.card (Fin d))
  exact ⟨e,he i0 (mem_singleton i0)⟩

end
end R136
