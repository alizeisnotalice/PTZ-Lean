import R339.CSWZLocalSumPacking
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 5000000
variable {I J F G E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma packingSize_image_transport [NormedAddCommGroup F][NormedAddCommGroup G]
    (P:Finset I)(t:I→J)(ht:Function.Injective t)(f:I→F)(g:J→G)(ρ σ:ℝ)
    (hEq:∀x y:I,ρ<‖f x-f y‖↔σ<‖g (t x)-g (t y)‖):
    packingSize (P.image t) g σ=packingSize P f ρ:=by
  apply le_antisymm
  · let U:=maxSepSet (P.image t) g σ
    let V:=P.filter (fun x=>t x∈U)
    have hU:=maxSepSet_spec (P.image t) g σ
    have hV:V.image t=U:=by
      ext y
      constructor
      · intro hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x,hx,he⟩:=Finset.mem_image.mp (hU.1 hy)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he.symm ▸ hy⟩,he⟩
    have hCard:U.card=V.card:=by rw [←hV,Finset.card_image_of_injective _ ht]
    have hSep:separatedSubset f ρ V:=by
      intro x hx y hy hne
      exact (hEq x y).mpr (hU.2.1 _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 (fun he=>hne (ht he)))
    change U.card≤packingSize P f ρ
    rw [hCard]
    exact (maxSepSet_spec P f ρ).2.2 V (Finset.filter_subset _ _) hSep
  · let U:=maxSepSet P f ρ
    have hU:=maxSepSet_spec P f ρ
    have hSep:separatedSubset g σ (U.image t):=by
      intro x hx y hy hne
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
      exact (hEq u v).mp (hU.2.1 u hu v hv (fun H=>hne (congrArg t H)))
    have H:=(maxSepSet_spec (P.image t) g σ).2.2 (U.image t) (Finset.image_subset_image hU.1) hSep
    rw [Finset.card_image_of_injective _ ht] at H
    exact H

def affineScalePoint (s:ℝ)(u x:E):E:=u+s•x
lemma affineScalePoint_injective {s:ℝ}(hs:0<s)(u:E):Function.Injective (affineScalePoint s u):=by
  intro x y h
  have H:s•x=s•y:=add_left_cancel h
  have H':=congrArg (fun v:E=>s⁻¹•v) H
  simpa [smul_smul,inv_mul_cancel₀ hs.ne'] using H'
lemma projectionPacking_affine (P:Finset E)(W:Submodule ℝ E)(ρ:ℝ){s:ℝ}(hs:0<s)(u:E):
    packingSize (P.image (affineScalePoint s u)) (perpProjection W) (s*ρ)=packingSize P (perpProjection W) ρ:=by
  apply packingSize_image_transport P (affineScalePoint s u) (affineScalePoint_injective hs u)
  intro x y
  unfold affineScalePoint
  simp only [←map_sub]
  rw [add_sub_add_left_eq_sub,←smul_sub,map_smul,norm_smul,Real.norm_of_nonneg hs.le]
  exact ⟨fun h=>mul_lt_mul_of_pos_left h hs,fun h=>lt_of_mul_lt_mul_left h hs.le⟩
lemma projectionPack_affine (P:Finset E)(r:ℕ)(ρ:ℝ){s:ℝ}(hs:0<s)(u:E):
    projectionPack (P.image (affineScalePoint s u)) (s*ρ) r=projectionPack P ρ r:=by
  apply le_antisymm
  · obtain ⟨W,hW,hPack⟩:=projectionPack_spec P ρ r
    exact (projectionPack_min _ _ _ W hW).trans ((projectionPacking_affine P W ρ hs u).le.trans hPack)
  · obtain ⟨W,hW,hPack⟩:=projectionPack_spec (P.image (affineScalePoint s u)) (s*ρ) r
    exact (projectionPack_min _ _ _ W hW).trans ((projectionPacking_affine P W ρ hs u).ge.trans hPack)

end
end R339.CSWZ
