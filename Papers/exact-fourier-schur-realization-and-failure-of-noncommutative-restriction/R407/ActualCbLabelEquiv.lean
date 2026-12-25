import R407.ActualCbNorm
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ]

lemma finiteSchatten_decEq_canonical {I:Type*}[Fintype I](dec:DecidableEq I)(p:ℝ)(A:Matrix I I ℂ):
    @finiteSchatten I _ dec p A=@finiteSchatten I _ (Classical.decEq I) p A:=by
  rw [Subsingleton.elim dec (Classical.decEq I)]

/-- Zero-extension preserves the true Schur action provided the finite
label map intertwines the scalar matrix-entry symbol. -/
lemma schur_zero_extend {I J:Type*}[Fintype I][Fintype J](e:J↪I)(w:I→I→ℂ)(v:J→J→ℂ)
    (h:∀i j,v i j=w (e i) (e j))(A:Matrix J J ℂ):
    (fun i j=>w i j*matrixZeroExtend e A i j:Matrix I I ℂ)=
      matrixZeroExtend e (fun i j=>v i j*A i j:Matrix J J ℂ):=by
  ext i j
  by_cases hi:i∈Set.range e
  · obtain ⟨i',rfl⟩:=hi
    by_cases hj:j∈Set.range e
    · obtain ⟨j',rfl⟩:=hj
      rw [matrixZeroExtend_on,matrixZeroExtend_on,h]
    · rw [matrixZeroExtend_off_col _ _ _ _ hj,matrixZeroExtend_off_col _ _ _ _ hj,mul_zero]
  · rw [matrixZeroExtend_off_row _ _ _ _ hi,matrixZeroExtend_off_row _ _ _ _ hi,mul_zero]

/-- All finite matrix tests with repeated first group labels are exactly
controlled by the original rectangular-index paper amplification bound. -/
theorem rectangular_cb_to_product_labels (m:Γ→ℂ){p B:ℝ}(hp:0<p)
    (h:∀(n k:ℕ)(ι:Fin n↪Γ)(A:Matrix (Fin n×Fin k) (Fin n×Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤B*finiteSchatten p A)
    (K:Type*)[Group K][Fintype K]:
    finiteLabelSchurBound (fun z:Γ×K=>m z.1) p B:=by
  intro F A
  let L:Finset Γ:=F.image Prod.fst
  let eL:=Fintype.equivFin L
  let eK:=Fintype.equivFin K
  let ι:Fin (Fintype.card L)↪Γ:=eL.symm.toEmbedding.trans (Function.Embedding.subtype (fun g=>g∈L))
  let w:F→Fin (Fintype.card L)×Fin (Fintype.card K):=fun i=>(eL ⟨i.val.1,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩,eK i.val.2)
  have hw:Function.Injective w:=by
    intro i j hh
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (eL.injective (congrArg Prod.fst hh))
    · exact eK.injective (congrArg Prod.snd hh)
  let e:F↪Fin (Fintype.card L)×Fin (Fintype.card K):=⟨w,hw⟩
  have he (i:F):ι (e i).1=i.val.1:=by change (eL.symm (eL _)).val=_;rw [eL.symm_apply_apply]
  have hE:schurAmplify m ι (matrixZeroExtend e A)=matrixZeroExtend e (finiteLabelSchur (fun z:Γ×K=>m z.1) F A):=by
    apply schur_zero_extend
    intro i j
    change m (i.val.1*j.val.1⁻¹)=m (ι (e i).1*(ι (e j).1)⁻¹)
    rw [he,he]
  have hb:=h _ _ ι (matrixZeroExtend e A)
  rw [hE] at hb
  simp only [finiteSchatten_decEq_canonical] at hb ⊢
  rw [finiteSchatten_zero_extend e _ hp,finiteSchatten_zero_extend e _ hp] at hb
  exact hb

/-- Reverse zero-extension: all product-label tests at the cyclic
matrix index of size k>0 imply every ordinary rectangular k-amplified
test of the original paper. -/
theorem product_labels_to_rectangular_cb (m:Γ→ℂ){p B:ℝ}(hp:0<p)
    (h:∀(k:ℕ)[NeZero k],finiteLabelSchurBound (fun z:Γ×AmpCyclic k=>m z.1) p B):
    ∀(n k:ℕ)(ι:Fin n↪Γ)(A:Matrix (Fin n×Fin k) (Fin n×Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤B*finiteSchatten p A:=by
  intro n k ι A
  by_cases hk:k=0
  · subst k
    have hA:A=0:=Subsingleton.elim _ _
    have hB:schurAmplify m ι A=0:=Subsingleton.elim _ _
    rw [hB,hA,finiteSchatten_zero hp,mul_zero]
  · letI:NeZero k:=⟨hk⟩
    let j:Fin n×Fin k↪Γ×AmpCyclic k:=ι.prodMap (ampCyclicEquiv (l:=k)).toEmbedding
    let F:Finset (Γ×AmpCyclic k):=Finset.univ.map j
    let e:Fin n×Fin k↪F:={
      toFun:=fun i=>⟨j i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      inj':=fun i j' heq=>j.injective (congrArg Subtype.val heq)}
    have hE:finiteLabelSchur (fun z:Γ×AmpCyclic k=>m z.1) F (matrixZeroExtend e A)=
      matrixZeroExtend e (schurAmplify m ι A):=by
      apply schur_zero_extend
      intro i j'
      rfl
    have hb:=h k F (matrixZeroExtend e A)
    rw [hE] at hb
    simp only [finiteSchatten_decEq_canonical] at hb ⊢
    rw [finiteSchatten_zero_extend e _ hp,finiteSchatten_zero_extend e _ hp] at hb
    exact hb

theorem finiteLabelSchurBound_symbol (m:Γ→ℂ){p B:ℝ}(hp:0<p)
    (h:finiteLabelSchurBound m p B):∀g,‖m g‖≤B:=by
  intro g
  let F:Finset Γ:={g,1}
  let t:F:=⟨g,by simp [F]⟩
  let s:F:=⟨1,by simp [F]⟩
  let A:Matrix F F ℂ:=fun i j=>if i=t∧j=s then 1 else 0
  have hA:A≠0:=by
    intro hzero
    have h1:=congrArg (fun X:Matrix F F ℂ=>X t s) hzero
    simp [A] at h1
  have hpos:0<finiteSchatten p A:=lt_of_le_of_ne (finiteSchatten_nonneg p A)
    (fun hzero=>hA ((finiteSchatten_definite A hp).mp hzero.symm))
  have he:finiteLabelSchur m F A=m g•A:=by
    ext i j
    by_cases hij:i=t∧j=s
    · rcases hij with ⟨rfl,rfl⟩
      simp [finiteLabelSchur,A,t,s]
    · simp [finiteLabelSchur,A,hij]
  have hb:=h F A
  rw [he,finiteSchatten_smul _ _ hp] at hb
  exact le_of_mul_le_mul_right hb hpos

end
end R407
