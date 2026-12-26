import R339.CSWZStickyWindow
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Exact finite weighted approximate-fiber projection assertion.
Not assumed as an axiom; used only as a proposition for the
induction and local-to-global proof. -/
def StickyAverageAt (k m j:ℕ)(s t σ e:ℝ):Prop:=
  ∀ (P:Finset (Param (k+m))) (μ:Param (k+m) → ℝ),
  (∀p∈P,p∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-e)) → 
  ∀{I:Type} (center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ),
  F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → 
  (∀i∈F,∀a,|center i a| ≤ 1) → (∀i∈F,(cells i).Nonempty) → 
  (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) → 
  WeightedIndexedLiteralSpread j cells F ν s ((dyScale j)^(-e)) → 
    (∑i∈F,ν i*finiteMass (highFiberSet P (center i) (dyScale j) 1 ((dyScale j)^(-σ))) μ) ≤ (dyScale j)^e

def StickyAverage (k m:ℕ)(s t σ:ℝ):Prop:=
  ∃e:ℝ,0 < e∧∃J:ℕ,∀j ≥ J,StickyAverageAt k m j s t σ e

lemma finite_regular_mono_constant {d:ℕ}{P:Finset (Param d)}{μ:Param d → ℝ}{δ t C C':ℝ}
    (hδ:0 < δ)(h:C ≤ C')(H:FiniteStickyRegular P μ δ t C):FiniteStickyRegular P μ δ t C':=by
  refine ⟨H.1,?_,?_⟩
  · intro x r hr
    exact (H.2.1 x r hr).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hδ.trans_le hr).le _))
  · intro x r R hr hR
    exact (H.2.2 x r R hr hR).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (div_nonneg ((hδ.trans_le hr).trans_le hR).le (hδ.trans_le hr).le) _))

lemma local_window_mass_le {k m:ℕ}(P:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hμ:∀p∈P,0 ≤ μ p)(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {r R L M δ' σ t:ℝ}(hr:0 < r)(hR:r ≤ R)(hL:(m:ℝ)+3 ≤ L)
    (haE:windowScale L R*r=δ')(hM:δ'^(-σ) ≤ M/(7:ℝ)^m)(u:Actual.Lattice (k+m)):
    let c:=gridCenter R u
    let a:=windowScale L R
    let W:=windowSupport P L R c
    let μ':=fun x=> a^t*affineWeight a (windowTranslation L R c) μ x
    a^t*finiteMass ((highFiberSet P θ r R M).filter fun p=> gridIndex R p=u) μ ≤ 
      finiteMass (highFiberSet W θ δ' 1 (δ'^(-σ))) μ':=by
  let c:=gridCenter R u
  let a:=windowScale L R
  let W:=windowSupport P L R c
  let μ':=fun x=> a^t*affineWeight a (windowTranslation L R c) μ x
  let Q:=(highFiberSet P θ r R M).filter fun p=> gridIndex R p=u
  have ha:=window_scale_pos (show 0 < L by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hr.trans_le hR)
  have hSub:Q.image (affineGridMap a (windowTranslation L R c))⊆highFiberSet W θ δ' 1 (δ'^(-σ)):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hp,hpC⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp,hpM⟩:=highFiberSet_mem.mp hp
    have H:=local_high_to_window P θ hθ hr hR hL u p hp hpC hpM
    have H':affineGridMap a (windowTranslation L R c) p∈highFiberSet W θ (a*r) 1 (M/(7:ℝ)^m):=H
    change a*r=δ' at haE
    rw [haE] at H'
    exact highFiberSet_mem.mpr ⟨(highFiberSet_mem.mp H').1,hM.trans (highFiberSet_mem.mp H').2⟩
  have hμ':∀p∈highFiberSet W θ δ' 1 (δ'^(-σ)),0 ≤ μ' p:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (highFiberSet_mem.mp hp).1
    unfold μ'
    rw [affineWeight_map ha]
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (hμ q (closedPart_mem.mp hq).1)
  change a^t*finiteMass Q μ ≤ _
  rw [←finiteMass_affine_scale ha (windowTranslation L R c) Q μ t]
  exact finiteMass_mono hSub hμ'

/-- Local-to-global expectation at actual fixed window radii.
The caller must supply only the inductive global projection estimate
at the NEW scale j', plus explicit scale and exponent inequalities.
No local high multiplicity theorem is assumed. -/
theorem local_high_average_from_global {k m j j':ℕ}{s t σ e C D r R L M:ℝ}(hj':j' ≤ j)
    (hδr:dyScale j ≤ r)(hrR:r ≤ R)(hL:(m:ℝ)+3 ≤ L)(haE:windowScale L R*r=dyScale j')
    (hC:0 ≤ C)(hD:0 ≤ D)(hRegC:(7:ℝ)^(k+m)*C ≤ (dyScale j')^(-e))(hDirC:D ≤ (dyScale j')^(-e))
    (hM:(dyScale j')^(-σ) ≤ M/(7:ℝ)^m)
    (hGlobal:StickyAverageAt k m j' s t σ e)
    (P:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)(hReg:FiniteStickyRegular P μ (dyScale j) t C)
    {I:Type}(center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ)
    (hF:F.Nonempty)(hν:∀i∈F,0 ≤ ν i)(hMass:∑i∈F,ν i=1)(hCenter:∀i∈F,∀a,|center i a| ≤ 1)
    (hCells:∀i∈F,(cells i).Nonempty)(hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)
    (hSpread:WeightedIndexedLiteralSpread j cells F ν s D):
    ∑i∈F,ν i*finiteMass (highFiberSet P (center i) r R M) μ ≤ 
      (projectionCoverCount R P:ℝ)*(windowScale L R)^(-t)*(dyScale j')^e:=by
  let δ:=dyScale j
  let δ':=dyScale j'
  let a:=windowScale L R
  let U:=P.image (gridIndex R)
  have hr:0 < r:=(dyScale_pos j).trans_le hδr
  have ha:0 < a:=window_scale_pos (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hr.trans_le hrR)
  have h0:a*δ ≤ δ':=(mul_le_mul_of_nonneg_left hδr ha.le).trans_eq haE
  have hDir:WeightedIndexedLiteralSpread j' cells F ν s (δ'^(-e)):=
    weightedIndexedSpread_mono_constant hDirC (weighted_indexed_coarsen cells F ν s D hj' hSpread)
  have hBound:∀u∈U,∑i∈F,ν i*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ ≤ a^(-t)*δ'^e:=by
    intro u hu
    let c:=gridCenter R u
    let W:=windowSupport P L R c
    let μ':=fun x=> a^t*affineWeight a (windowTranslation L R c) μ x
    have hRegW:FiniteStickyRegular W μ' δ' t (δ'^(-e)):=
      finite_regular_mono_constant (dyScale_pos j') hRegC
        (finite_regular_coarsen h0 (finite_regular_affine (dyScale_pos j) ha hC (finite_regular_restrict (Finset.filter_subset _ _) hReg) (windowTranslation L R c)))
    have hBox:=window_box P (show 0 < L by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hr.trans_le hrR) c
    have H:=hGlobal W μ' hBox hRegW center cells F ν hF hν hMass hCenter hCells
      (fun i hi θ hθ=> (hCell i hi θ hθ).trans (dyScale_le _ _ hj')) hDir
    have hM':∀i∈F,a^t*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ ≤ 
        finiteMass (highFiberSet W (center i) δ' 1 (δ'^(-σ))) μ':=
      fun i hi=> local_window_mass_le P μ hReg.1 (center i) (hCenter i hi) hr hrR hL haE hM u
    have H1:a^t*(∑i∈F,ν i*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ) ≤ δ'^e:=by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum ?_).trans H
      intro i hi
      rw [←mul_assoc,mul_comm (a^t) (ν i),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hM' i hi) (hν i hi)
    apply (mul_le_mul_left (Real.rpow_pos_of_pos ha t)).mp
    refine H1.trans_eq ?_
    rw [←mul_assoc,←Real.rpow_add ha,show t+(-t)=0 by ring,Real.rpow_zero,one_mul]
  have hEq:∀i∈F,finiteMass (highFiberSet P (center i) r R M) μ=
      ∑u∈U,finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ:=by
    intro i hi
    unfold finiteMass
    exact (Finset.sum_fiberwise_of_maps_to (fun p hp=> Finset.mem_image_of_mem _ (highFiberSet_mem.mp hp).1) μ).symm
  calc
    _=∑i∈F,∑u∈U,ν i*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hEq i hi,Finset.mul_sum]
    _=∑u∈U,∑i∈F,ν i*finiteMass ((highFiberSet P (center i) r R M).filter fun p=> gridIndex R p=u) μ:=Finset.sum_comm
    _ ≤ ∑_u∈U,a^(-t)*δ'^e:=Finset.sum_le_sum hBound
    _=_:=by simp [U,projectionCoverCount];ring

end
end R339.CSWZ
