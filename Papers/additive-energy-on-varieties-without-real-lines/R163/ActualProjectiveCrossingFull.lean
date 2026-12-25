import R163.ActualHypersurfaceMixedCrossing

/-! Exact original B^n D^(k−1) crossing proposition for every dimension
and degree in V10. No real component-count theorem is an input: labels
are counted on the genuine low-degree projected translated intersection. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def sharpCrossingConstant (n:ℕ):ℕ:=5^n+2*n*8^n

theorem actual_projective_crossing_full {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V))
    (hk:2 ≤ k):
    ∃ M:Fin k  →  RealCoords n,
      (complexMatrixProjection M) '' V=univ ∧ 
      (∀ y,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite ∧ (V∩(complexMatrixProjection M)⁻¹'{y}).ncard ≤ B) ∧ 
      ∀ (D:ℕ) (q:MvPolynomial (Fin k) ℝ),1 ≤ D → q.totalDegree ≤ D → 
        ∀ t:RealCoords n,t≠0 → 
        let S:=projectedCrossLabels ((realMatrixProjection M) '' (realPart V∩{x|x-t∈realPart V}))
          (polynomialComplement q) (realMatrixProjection M t)
        S.Finite ∧ S.ncard ≤ sharpCrossingConstant n*B^n*D^(k-1) := by
  obtain ⟨M,hM,hfib,hann⟩:=actual_projected_translation_annihilator hV hp hl
  refine ⟨M,hM,hfib,?_⟩
  intro D q hD hq t ht
  have hkn:k ≤ n:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  have hB:1 ≤ B:=hV.2.2.1
  let π:=realMatrixProjection M
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (π t)
  by_cases hsmall:D ≤ B^2
  · let T:=projectedCrossLabels univ (polynomialComplement q) (π t)
    have hST:S⊆T:=image_mono (by intro z hz;exact ⟨⟨mem_univ _,hz.1.2⟩,hz.2⟩)
    obtain ⟨hTf,hTc⟩:=actual_all_cross_labels_bound q (π t)
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    calc
      _ ≤ (5*D)^k:=Nat.pow_le_pow_left (by omega) _
      _=5^k*D*D^(k-1):=by
        obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
        rw [mul_pow,pow_succ (D:ℕ) j,Nat.add_sub_cancel]
        ring
      _ ≤ sharpCrossingConstant n*B^n*D^(k-1):=by
        have h5:5^k ≤ sharpCrossingConstant n:=(Nat.pow_le_pow_right (by decide) hkn).trans (Nat.le_add_right _ _)
        have hB2:D ≤ B^n:=hsmall.trans (Nat.pow_le_pow_right hB (by omega))
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 hB2)
  · obtain ⟨F,hFn,hFd,hF⟩:=hann t ht
    obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
    let T:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) (π t)
    have hST:S⊆T:=by
      apply image_mono
      intro x hx
      refine ⟨⟨?_,hx.1.2⟩,hx.2⟩
      obtain ⟨y,hy,rfl⟩:=hx.1.1
      exact hF y hy
    obtain ⟨hTf,hTc⟩:=actual_hypersurface_crossing_mixed F q hFn (π t) D hD (hFd.trans (by omega)) hq
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    have hh:(j+1) ≤ n:=hkn
    have hB2:B^2 ≤ B^n:=Nat.pow_le_pow_right hB (by omega)
    have h8:8^j ≤ 8^n:=Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ (j+1)*(2*B^2)*(8*D)^j:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFd))
      _=(2*(j+1)*8^j)*B^2*D^j:=by rw [mul_pow];ring
      _ ≤ sharpCrossingConstant n*B^n*D^j:=by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul _ hB2
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hh) h8).trans (Nat.le_add_left _ _)

theorem actual_labelled_partition_cross_energy {n k:ℕ} {V:Set (ComplexCoords n)}
    (π:RealCoords n →ₗ[ℝ] RealCoords k) (U:Set (RealCoords k)) {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (cell:ι → Finset (RealCoords n)) (label:ι → Set (RealCoords k))
    (hlabel:Set.InjOn label (I:Set ι)) (hdisj:(I:Set ι).PairwiseDisjoint cell)
    (hcell:∀ i∈I,∀ x∈cell i,x∈realPart V ∧ π x∈U ∧ connectedComponentIn U (π x)=label i)
    (K:ℕ)
    (hcross:∀ t:RealCoords n,t≠0 → 
      let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) U (π t)
      S.Finite ∧ S.ncard ≤ K):
    (addEnergy (I.biUnion cell):ℝ) ≤ (1+(K:ℝ))*((I.biUnion cell).card:ℝ)^2+
      (K:ℝ)^2*∑ i∈I,(addEnergy (cell i):ℝ):=by
  classical
  apply addEnergy_partition_cross_bound I cell hdisj (K:ℝ) (by positivity)
  intro t ht
  obtain ⟨hf,hK⟩:=hcross t ht
  let T:=(I ×ˢ I).filter (fun p=>0 < diffCount (cell p.1) (cell p.2) t)
  let f:=fun p:ι×ι=>(label p.1,label p.2)
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) U (π t)
  have hf_in:∀ p∈T,f p∈S:=by
    intro p hp
    obtain ⟨hpI,hpos⟩:=Finset.mem_filter.mp hp
    obtain ⟨⟨x,y⟩,hxy⟩:=Finset.card_pos.mp hpos
    obtain ⟨hmem,hxy⟩:=Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩:=Finset.mem_product.mp hmem
    obtain ⟨hi,hj⟩:=Finset.mem_product.mp hpI
    obtain ⟨hxV,hxU,hxL⟩:=hcell p.1 hi x hx
    obtain ⟨hyV,hyU,hyL⟩:=hcell p.2 hj y hy
    have hyx:x-t=y:=by rw [←hxy];abel
    have hπyx:π x-π t=π y:=by rw [←map_sub,hyx]
    refine ⟨π x,⟨⟨⟨x,⟨hxV,by change x-t∈realPart V;rw [hyx];exact hyV⟩,rfl⟩,hxU⟩,?_⟩,?_⟩
    · change π x-π t∈U
      rwa [hπyx]
    · change (connectedComponentIn U (π x),connectedComponentIn U (π x-π t))=_
      rw [hπyx,hxL,hyL]
  have hinj2:Set.InjOn f (T:Set (ι×ι)):=by
    intro p hp q hq he
    have hp':=Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hq':=Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext (hlabel hp'.1 hq'.1 (congrArg Prod.fst he)) (hlabel hp'.2 hq'.2 (congrArg Prod.snd he))
  have hh:T.card ≤ hf.toFinset.card:=Finset.card_le_card_of_injOn f (fun p hp=>hf.mem_toFinset.mpr (hf_in p hp)) hinj2
  rw [←Set.ncard_eq_toFinset_card _ hf] at hh
  exact_mod_cast hh.trans hK

/-- The exact original energy proposition for actual cells and real
projective normalization, at K=C_n B^n D^(k−1). N=|Y| is stronger than
the paper's N=|A|. The identical normalization works for all D and q. -/
theorem paper_R163_crossing_proposition {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V))
    (hk:2 ≤ k):
    ∃ M:Fin k → RealCoords n,
      (complexMatrixProjection M) '' V=univ ∧ 
      (∀ y,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite ∧ (V∩(complexMatrixProjection M)⁻¹'{y}).ncard ≤ B) ∧ 
      ∀ (D:ℕ) (q:MvPolynomial (Fin k) ℝ),1 ≤ D → q.totalDegree ≤ D → 
      ∀ (I:Finset ℕ) (cell:ℕ → Finset (RealCoords n)) (label:ℕ → Set (RealCoords k)),
        Set.InjOn label (I:Set ℕ) → (I:Set ℕ).PairwiseDisjoint cell → 
        (∀ i∈I,∀ x∈cell i,x∈realPart V ∧ realMatrixProjection M x∈polynomialComplement q ∧ 
          connectedComponentIn (polynomialComplement q) (realMatrixProjection M x)=label i) → 
      let K:ℝ:=(sharpCrossingConstant n:ℝ)*(B:ℝ)^n*(D:ℝ)^(k-1)
      (addEnergy (I.biUnion cell):ℝ) ≤ (1+K)*((I.biUnion cell).card:ℝ)^2+
        K^2*∑ i∈I,(addEnergy (cell i):ℝ):=by
  obtain ⟨M,hM,hF,hcross⟩:=actual_projective_crossing_full hV hp hl hk
  refine ⟨M,hM,hF,?_⟩
  intro D q hD hq I cell label hlabel hdisj hcell
  simpa only [Nat.cast_mul,Nat.cast_pow] using
    actual_labelled_partition_cross_energy (realMatrixProjection M) (polynomialComplement q) I cell label
      hlabel hdisj hcell (sharpCrossingConstant n*B^n*D^(k-1)) (hcross D q hD hq)

end
end R163.Actual
