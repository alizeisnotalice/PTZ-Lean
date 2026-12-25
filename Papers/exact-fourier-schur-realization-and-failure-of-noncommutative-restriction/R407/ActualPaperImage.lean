import R407.ActualCbLabelEquiv
import R407.ActualAverageSeparation
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]

/-- Exact equivalence with the paper's standard rectangular matrix
amplifications, not just the finite cyclic labeling implementation. -/
theorem actualSchurCbBudget_iff_rectangular (m:Γ→ℂ)(B:ℝ):
    actualSchurCbBudget p m B↔0≤B ∧ ∀(n k:ℕ)(ι:Fin n↪Γ)(A:Matrix (Fin n×Fin k) (Fin n×Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤B*finiteSchatten p A:=by
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  constructor
  · intro h
    exact ⟨h.1,product_labels_to_rectangular_cb m hp h.2.2⟩
  · rintro ⟨hB,h⟩
    refine ⟨hB,?_,?_⟩
    · -- Ordinary label case is the k=1 rectangular test.
      intro F A
      let eF:=Fintype.equivFin F
      let ι:Fin (Fintype.card F)↪Γ:=eF.symm.toEmbedding.trans (Function.Embedding.subtype (fun g=>g∈F))
      let j:F↪Fin (Fintype.card F)×Fin 1:=⟨fun i=>(eF i,0),fun i j h=>eF.injective (congrArg Prod.fst h)⟩
      have heq:schurAmplify m ι (matrixZeroExtend j A)=matrixZeroExtend j (finiteLabelSchur m F A):=by
        apply schur_zero_extend
        intro i j'
        change m (i.val*j'.val⁻¹)=m ((eF.symm (eF i)).val*((eF.symm (eF j')).val)⁻¹)
        rw [eF.symm_apply_apply,eF.symm_apply_apply]
      have hh:=h _ _ ι (matrixZeroExtend j A)
      rw [heq] at hh
      simp only [finiteSchatten_decEq_canonical] at hh ⊢
      rw [finiteSchatten_zero_extend j _ hp,finiteSchatten_zero_extend j _ hp] at hh
      exact hh
    · intro k hk
      letI:=hk
      exact rectangular_cb_to_product_labels m hp h (AmpCyclic k)

theorem actualSchurCbBounded_iff_paper (m:Γ→ℂ):
    (∃B,actualSchurCbBudget p m B)↔SchurCoreCbBounded p m:=by
  unfold SchurCoreCbBounded
  exact exists_congr (actualSchurCbBudget_iff_rectangular p m)

include hDX hU in
/-- Exact equality of the ambient cb uniform bounds and Schur uniform
bounds for the constant extension. -/
theorem actual_constant_cb_budget_eq (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (m:Γ→ℂ){C:ℝ}(hC0:0≤C)(hm:∀g,‖m g‖≤C)(B:ℝ):
    actualFourierCbBudget D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) B
      ↔actualSchurCbBudget p m B:=by
  constructor
  · intro H
    have hc:∀g:Γ,Continuous (fun _:RealMat d=>m g):=fun g=>continuous_const
    exact actualFourierCbBudget_restrict D hD ρ hDX hU hdis e he p hDpos hHom (fun z=>m z.2)
      ((measurable_of_countable m).comp measurable_snd) hc hC0 (fun z=>hm z.2) H
  · exact actualSchurCbBudget_ambient D hD ρ hdis e he p hDpos m hm

include hDX hU in
/-- The exact all-symbol quotient image, without separately assuming
boundedness of the restricted symbol: finite Schur testing forces it. -/
theorem actual_quotient_budget_eq_all (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(m:Γ→ℂ):
    actualQuotientBudgets D hD ρ hdis e he p m={B|actualSchurCbBudget p m B}:=by
  ext B
  constructor
  · rintro ⟨M,hM,hMc,hMm,C,hC0,hC,h⟩
    have hF:=actualFourierCbBudget_restrict D hD ρ hDX hU hdis e he p hDpos hHom M hM hMc hC0 hC h
    rwa [show (fun g=>M (0,g))=m from funext hMm] at hF
  · intro h
    have hh:actualSchurCbBudget p m B:=h
    have hm:=finiteLabelSchurBound_symbol m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) hh.2.1
    refine ⟨fun z=>m z.2,(measurable_of_countable m).comp measurable_snd,fun g=>by change Continuous (fun _:RealMat d=>m g);exact continuous_const,
      fun g=>rfl,B,hh.1,fun z=>hm z.2,actualSchurCbBudget_ambient D hD ρ hdis e he p hDpos m hm hh⟩

include hDX hU in
theorem actual_quotient_norm_eq_all (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(m:Γ→ℂ):
    sInf (actualQuotientBudgets D hD ρ hdis e he p m)=actualSchurCbNorm p m:=by
  rw [actual_quotient_budget_eq_all D hD ρ hDX hU hdis e he p hDpos hHom m]
  rfl

/-- Construct the exact measurable homogeneous dual orbit identification
for any actual faithful closed-discrete matrix representation. -/
theorem homogeneous_dual_orbit_equiv (hρ:Injective ρ)[DiscreteTopology (Set.range (matRep ρ))](hd:0<d):
    ∃(D:Set (RealMat d))(e:D×Γ≃ᵐnonsingular d),
      MeasurableSet D ∧ D⊆nonsingular d ∧ 0<volume D ∧
      (∀x∈nonsingular d,∃! z:D×Γ,realDualAct ρ z.2 z.1.val=x) ∧
      (∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume) ∧
      (∀z:D×Γ,(e z).val=realDualAct ρ z.2 z.1.val) ∧ (∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D):=by
  obtain ⟨D,hD,hDX,hpos,hU,hdis,hHom⟩:=homogeneous_dual_domain ρ hρ hd
  have hU':∀x∈nonsingular d,∃! z:D×Γ,orbitMap (dualRep ρ) D z=x:=by
    simpa only [orbitMap,dualRep_act_eq] using hU
  let ee:=Equiv.ofBijective _ (orbitMap_bijective (dualRep ρ) D hDX hU')
  have hO:Measurable (fun z:D×Γ=>realDualAct ρ z.2 z.1.val):=
    measurable_from_prod_countable (fun g=>(realDualAct_measurable ρ g).comp measurable_subtype_coe)
  have hm:Measurable ee:=by
    have hm':Measurable (fun z:D×Γ=> (⟨realDualAct ρ z.2 z.1.val,by
      have hEq:matrixAction (dualRep ρ) z.2 z.1.val=realDualAct ρ z.2 z.1.val:=dualRep_act_eq ρ z.2 z.1.val;rw [←hEq];exact orbitMap_mem (dualRep ρ) D hDX z⟩:nonsingular d)):=hO.subtype_mk
    convert hm' using 1
    funext z
    apply Subtype.ext
    change matrixAction (dualRep ρ) z.2 z.1.val=realDualAct ρ z.2 z.1.val
    exact dualRep_act_eq ρ z.2 z.1.val
  letI:SecondCountableTopology Γ:=DiscreteTopology.secondCountableTopology_of_countable
  letI:StandardBorelSpace D:=hD.standardBorel
  letI:StandardBorelSpace (nonsingular d):=(measurableSet_det_ne d).standardBorel
  have hEmb:=hm.measurableEmbedding ee.injective
  let E:D×Γ≃ᵐnonsingular d:=⟨ee,hm,by rw [←hEmb.measurable_comp_iff];convert measurable_id;funext x;exact ee.apply_symm_apply x⟩
  refine ⟨D,E,hD,hDX,hpos,hU,hdis,?_,hHom⟩
  intro z
  change matrixAction (dualRep ρ) z.2 z.1.val=realDualAct ρ z.2 z.1.val
  exact dualRep_act_eq ρ z.2 z.1.val

end
end R407

namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}[TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

/-- The geometric data are actual, independently constructed by the
determinant-normalized Borel transversal theorem; they are not an
assumption of the paper statements below. -/
structure PaperRealizationDomain where
  D:Set (RealMat d)
  e:D×Γ≃ᵐnonsingular d
  hD:MeasurableSet D
  hDX:D⊆nonsingular d
  hpos:0<volume D
  hU:∀x∈nonsingular d,∃! z:D×Γ,realDualAct ρ z.2 z.1.val=x
  hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume
  he:∀z:D×Γ,(e z).val=realDualAct ρ z.2 z.1.val
  hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D

def paperRealizationDomain (hρ:Injective ρ)[DiscreteTopology (Set.range (matRep ρ))](hd:0<d):PaperRealizationDomain ρ:=by
  apply Classical.choice
  obtain ⟨D,e,hD,hDX,hpos,hU,hdis,he,hHom⟩:=homogeneous_dual_orbit_equiv ρ hρ hd
  exact ⟨⟨D,e,hD,hDX,hpos,hU,hdis,he,hHom⟩⟩

variable (hρ:Injective ρ)[DiscreteTopology (Set.range (matRep ρ))](hd:2≤d)
variable (p:ℝ)[Fact (1≤p)]

/-- R407 V6 Theorem 1.1, ordinary equality: for every bounded actual
Schur multiplier, the literal continuous constant extension has the
same true trace-Lp operator norm and is the unique actual physical
Fourier extension of this symbol. No CdS/GPPW premise. -/
theorem paperR407_ordinary (m:Γ→ℂ){C:ℝ}(hC:0≤C)(h:finiteLabelSchurBound m p C):
    let Q:=paperRealizationDomain ρ hρ (lt_of_lt_of_le (by norm_num:0<(2:ℕ)) hd)
    let hm:=finiteLabelSchurBound_symbol m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) h
    let T:=actualAmbientSchur Q.D Q.hD p m h
    IsActualFourierExtension Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
      ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) T
      ∧ ‖T‖=‖completedSchur m p h‖:=by
  intro Q hm T
  exact actual_constant_extension_norm Q.D Q.hD ρ Q.hdis Q.e Q.he p Q.hpos m hm h

/-- R407 V6 Theorem 1.1, exact completely bounded image and quotient.
The full operator-budget sets are equal; thus the exact infimum is
attained by the constant-in-vector symbol whenever finite. -/
theorem paperR407_quotient (m:Γ→ℂ):
    let Q:=paperRealizationDomain ρ hρ (lt_of_lt_of_le (by norm_num:0<(2:ℕ)) hd)
    actualQuotientBudgets Q.D Q.hD ρ Q.hdis Q.e Q.he p m={B|actualSchurCbBudget p m B}
      ∧ sInf (actualQuotientBudgets Q.D Q.hD ρ Q.hdis Q.e Q.he p m)=actualSchurCbNorm p m
      ∧ ((actualQuotientBudgets Q.D Q.hD ρ Q.hdis Q.e Q.he p m).Nonempty↔SchurCoreCbBounded p m):=by
  intro Q
  have hq:=actual_quotient_budget_eq_all Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m
  refine ⟨hq,actual_quotient_norm_eq_all Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m,?_⟩
  rw [hq]
  exact actualSchurCbBounded_iff_paper p m

/-- R407 V6 Theorem 1.1 completely bounded norm identity at every
uniform cap, for the specific constant extension (hence not merely
some optimizing extension). -/
theorem paperR407_constant_cb (m:Γ→ℂ){C:ℝ}(hC0:0≤C)(hm:∀g,‖m g‖≤C)(B:ℝ):
    let Q:=paperRealizationDomain ρ hρ (lt_of_lt_of_le (by norm_num:0<(2:ℕ)) hd)
    actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
      ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) B↔actualSchurCbBudget p m B:=by
  intro Q
  exact actual_constant_cb_budget_eq Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m hC0 hm B

end
end R407
