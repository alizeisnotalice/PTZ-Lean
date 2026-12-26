import Mathlib
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace
open scoped ENNReal NNReal Topology Classical Matrix
noncomputable section
def Ortho (d:ℕ):Type:=Matrix.orthogonalGroup (Fin d) ℝ
-- Use the actual subtype topology and group, not a formal abstract frame law.
abbrev O (d:ℕ):Type:=Matrix.orthogonalGroup (Fin d) ℝ
lemma ortho_entry_bound {d:ℕ}(Q:O d)(i j:Fin d):|Q i j|≤1:=by
  have he:star Q.val*Q.val=1:=Q.prop.1
  have h:=congr_fun (congr_fun he j) j
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at h
  have hsum:(∑ k:Fin d,(Q k j)^2)=1:=by
    simpa only [Matrix.star_apply,star_trivial,pow_two] using h
  have hB:(Q i j)^2≤∑ k:Fin d,(Q k j)^2:=Finset.single_le_sum (f:=fun k:Fin d=>(Q k j)^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  rw [hsum] at hB
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
lemma orthogonal_closed (d:ℕ):IsClosed (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)):=by
  have he:(Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ))={Q|star Q*Q=1}:=by
    ext Q
    exact Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ
  rw [he]
  refine isClosed_eq ?_ continuous_const
  apply continuous_matrix
  intro i j
  simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial]
  fun_prop
instance orthogonal_compactSpace (d:ℕ):CompactSpace (O d):=by
  apply isCompact_iff_compactSpace.mp
  let C:Set (Matrix (Fin d) (Fin d) ℝ):={Q|∀ i j:Fin d,Q i j∈Icc (-1:ℝ) 1}
  have hC:IsCompact C:=by
    change IsCompact ({Q:Fin d→Fin d→ℝ|∀ i j,Q i j∈Icc (-1:ℝ) 1})
    exact isCompact_pi_infinite (fun i:Fin d=>isCompact_pi_infinite (fun j:Fin d=>(isCompact_Icc (a:=(-1:ℝ)) (b:=1))))
  apply hC.of_isClosed_subset (orthogonal_closed d)
  intro Q hQ
  intro i j
  exact abs_le.mp (ortho_entry_bound (⟨Q,hQ⟩:O d) i j)
instance orthoMeasurable (d:ℕ):MeasurableSpace (O d):=borel _
instance orthoBorel (d:ℕ):BorelSpace (O d):=⟨rfl⟩
def orthoHaar (d:ℕ):Measure (O d):=Measure.haarMeasure (⊤:PositiveCompacts (O d))
instance orthoHaar_probability (d:ℕ):IsProbabilityMeasure (orthoHaar d):=by
  constructor
  rw [orthoHaar,←PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self
instance orthoHaar_leftInvariant (d:ℕ):Measure.IsMulLeftInvariant (orthoHaar d):=by
  unfold orthoHaar;infer_instance
instance orthoSecondCountable (d:ℕ):SecondCountableTopology (O d):=by
  letI:SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ):=by change SecondCountableTopology (Fin d→Fin d→ℝ);infer_instance
  change SecondCountableTopology {Q:Matrix (Fin d) (Fin d) ℝ // Q∈Matrix.orthogonalGroup (Fin d) ℝ}
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
instance orthoHaar_rightInvariant (d:ℕ):Measure.IsMulRightInvariant (orthoHaar d):=by
  constructor
  intro g
  let ν:=Measure.map (fun x:O d=>x*g) (orthoHaar d)
  letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map (measurable_id.mul_const g).aemeasurable
  letI:Measure.IsMulLeftInvariant ν:=isMulLeftInvariant_map_mul_right g
  have h:Measure.haarMeasure (⊤:PositiveCompacts (O d))=ν:=
    (Measure.haarMeasure_eq_iff _ ν).mpr (by rw [PositiveCompacts.coe_top];exact measure_univ)
  exact h.symm
end
end R324
