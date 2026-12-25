import R17.GlobalAngularCharge
import R17.DirectionBadLabels

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A genuine finite net on the actual Euclidean unit sphere. Its
cardinality depends only on the dimension and the chosen radius, not
on the gradient, number of levels, or spatial grid. -/
theorem finite_unit_net {δ:ℝ} (hδ:0<δ):
    ∃ P:Finset (sphere (0:X d) 1),P.Nonempty ∧
      ∀u:X d,‖u‖=1→ ∃j:↥P,‖u-(j.1.1:X d)‖≤δ := by
  have H:=isCompact_sphere (0:X d) 1
  let U:=fun z:sphere (0:X d) 1=>ball (z.1:X d) δ
  have hcover:sphere (0:X d) 1⊆⋃z,U z:=by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,by simpa [U] using hδ⟩
  obtain ⟨P,hP⟩:=H.elim_finite_subcover U (fun _=>isOpen_ball) hcover
  have hnet:∀u:X d,‖u‖=1→ ∃j:↥P,‖u-(j.1.1:X d)‖≤δ := by
    intro u hu
    have H:=hP (show u∈sphere (0:X d) 1 from by simpa using hu)
    obtain ⟨z,hz⟩:=mem_iUnion.mp H
    obtain ⟨hzP,hzU⟩:=mem_iUnion.mp hz
    refine ⟨⟨z,hzP⟩,?_⟩
    exact (show dist u (z.1:X d)<δ from hzU).le
  obtain ⟨i⟩:=‹Nonempty (Fin d)›
  obtain ⟨j,_⟩:=hnet (EuclideanSpace.single i 1) (by simp)
  exact ⟨P,⟨j.1,j.2⟩,hnet⟩

/-- Each fixed unit label can be used as a designated direction of
a genuine orthonormal basis, with exactly d basis vectors. -/
theorem basis_with_unit_direction (n:X d) (hn:‖n‖=1) (i0:Fin d):
    ∃e:OrthonormalBasis (Fin d) ℝ (X d),e i0=n := by
  let v:Fin d→X d:=fun _=>n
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
    (by simp [finrank_euclideanSpace_fin]:Module.finrank ℝ (X d)=Fintype.card (Fin d))
  exact ⟨e,he i0 (mem_singleton i0)⟩

end
end R17
