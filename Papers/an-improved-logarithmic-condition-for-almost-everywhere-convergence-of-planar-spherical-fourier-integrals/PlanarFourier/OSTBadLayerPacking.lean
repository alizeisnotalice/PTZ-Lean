import PlanarFourier.OSTBadLayers
namespace PlanarFourier.OST
open Set Finset MeasureTheory Filter Metric Real
open scoped ENNReal Classical BigOperators
noncomputable section

theorem badLayer_maximal_repr {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}(A:Finset Dyadic)
    (hA:∀ I∈A,badLayer F lam ℓ I):
    ∃ R:Finset Dyadic,R⊆A ∧ (R:Set Dyadic).PairwiseDisjoint Dyadic.cell ∧
      ∑ I∈A,I.len≤4*(∑ I∈R,I.len):=by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hne:A.Nonempty
    · obtain ⟨I,hI,hmax⟩:=A.exists_max_image Dyadic.len hne
      let U:=A.filter (fun J=>(J.cell∩I.cell).Nonempty)
      let V:=A\U
      have hUI:I∈U:=mem_filter.mpr ⟨hI,⟨I.lo,⟨le_rfl,I.lo_lt_hi⟩,⟨le_rfl,I.lo_lt_hi⟩⟩⟩
      have hU:U⊆A:=filter_subset _ _
      have hV:V⊂A:=by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset,?_⟩
        intro he
        exact (mem_sdiff.mp (show I∈V from he.symm ▸ hI)).2 hUI
      obtain ⟨R,hR,hRD,hRS⟩:=ih V hV (fun J hJ=>hA J (mem_sdiff.mp hJ).1)
      have hlen:=nested_badLayer_length U I (hA I hI) (fun J hJ=>hA J (hU hJ))
        (fun J hJ=>Dyadic.subset_of_nondisjoint_scale_le
          ((zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp (hmax J (hU hJ))) (mem_filter.mp hJ).2)
      have hIR:I∉R:=fun h=>(mem_sdiff.mp (hR h)).2 hUI
      refine ⟨insert I R,insert_subset hI (hR.trans sdiff_subset),?_,?_⟩
      · intro J hJ K hK hne
        have hdis (J:Dyadic)(hJ:J∈R):Disjoint J.cell I.cell:=by
          apply Set.disjoint_left.mpr
          intro x hxJ hxI
          have hj:=mem_sdiff.mp (hR hJ)
          exact hj.2 (mem_filter.mpr ⟨hj.1,⟨x,hxJ,hxI⟩⟩)
        change J∈insert I R at hJ
        change K∈insert I R at hK
        rcases mem_insert.mp hJ with heJ|hJR
        · subst J
          rcases mem_insert.mp hK with heK|hKR
          · subst K
            exact (hne rfl).elim
          · exact (hdis K hKR).symm
        · rcases mem_insert.mp hK with heK|hKR
          · subst K
            exact hdis J hJR
          · exact hRD hJR hKR hne
      · have he:U∪V=A:=by
          ext J
          simp only [V,Finset.mem_union,Finset.mem_sdiff]
          constructor
          · rintro (h|⟨h,_⟩);exact hU h;exact h
          · intro h
            by_cases hju:J∈U
            · exact Or.inl hju
            · exact Or.inr ⟨h,hju⟩
        have hd:Disjoint U V:=Finset.disjoint_sdiff
        rw [←he,sum_union hd,sum_insert hIR,mul_add]
        exact add_le_add hlen hRS
    · have h:A=∅:=not_nonempty_iff_eq_empty.mp hne
      subst A
      exact ⟨∅,by simp,by simp,by simp⟩

theorem badLayer_length_measure {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}(A:Finset Dyadic)
    (hA:∀ I∈A,badLayer F lam ℓ I):
    ∑ I∈A,ENNReal.ofReal I.len≤4*volume (fullMaxBad F lam):=by
  obtain ⟨R,hR,hD,hLen⟩:=badLayer_maximal_repr A hA
  have hsub:(⋃ I∈R,I.cell)⊆fullMaxBad F lam:=by
    intro x hx
    obtain ⟨I,hI,hx⟩:=mem_iUnion₂.mp hx
    have h:= (hA I (hR hI)).1
    apply h
    rw [←dyadic_dilate_one] at hx
    exact dilate_subset_mono (one_le_pow₀ (by norm_num:(1:ℝ)≤2)) hx
  have hh:=measure_mono (μ:=volume) hsub
  rw [measure_biUnion_finset hD (fun _ _=>Dyadic.cell_measurable _)] at hh
  simp_rw [Dyadic.cell_volume] at hh
  calc
    _≤4*(∑ I∈R,ENNReal.ofReal I.len):=by
      have h:=ENNReal.ofReal_le_ofReal hLen
      rwa [ENNReal.ofReal_sum_of_nonneg (fun I _=>I.len_pos.le),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun I _=>I.len_pos.le)] at h
    _≤_:=mul_le_mul_left' hh _

lemma badLayer_good_point {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}{I:Dyadic}(h:badLayer F lam ℓ I):
    ∃ x∈I.dilate ((2:ℝ)^(ℓ+1)),x∉fullMaxBad F lam:=by
  by_contra! hh
  exact h.2 hh

lemma badLayer_large_mass {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}{I:Dyadic}(hlam:0<lam)
    (h:badLayer F lam ℓ I)(j:ℕ):
    volume (F∩I.dilate ((2:ℝ)^j))≤ENNReal.ofReal (lam*(2:ℝ)^(ℓ+1)*(2:ℝ)^j*I.len):=by
  obtain ⟨x,hx,hgood⟩:=badLayer_good_point h
  let k:=ℓ+1+j
  have hpow1:(2:ℝ)^(ℓ+1)≤(2:ℝ)^k:=pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow2:(2:ℝ)^j≤(2:ℝ)^k:=pow_le_pow_right₀ (by norm_num) (by omega)
  have hx' : x∈Icc (I.center-(2:ℝ)^k*I.len/2) (I.center+(2:ℝ)^k*I.len/2):=by
    have hh:=dilate_subset_mono hpow1 hx
    exact ⟨hh.1,hh.2.le⟩
  have hball:I.dilate ((2:ℝ)^j)⊆Icc (I.center-(2:ℝ)^k*I.len/2) (I.center+(2:ℝ)^k*I.len/2):=by
    intro y hy
    have hh:=dilate_subset_mono hpow2 hy
    exact ⟨hh.1,hh.2.le⟩
  have hmass:=good_interval_bound hlam (show I.center-(2:ℝ)^k*I.len/2<I.center+(2:ℝ)^k*I.len/2 by
    linarith [mul_pos (pow_pos (by norm_num:(0:ℝ)<2) k) I.len_pos]) hx' hgood
  refine (measure_mono (inter_subset_inter_right _ hball)).trans (hmass.trans_eq ?_)
  congr 1
  dsimp [k]
  rw [pow_add]
  ring

theorem badLayer_weighted_mass {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}{I:Dyadic}(hlam:0<lam)
    (h:badLayer F lam ℓ I):
    (∫⁻ x in F,timeWeight I 4 x)≤ENNReal.ofReal (1024*lam*(2:ℝ)^ℓ):=by
  have hh:=normalized_weight4_from_mass I F (lam*(2:ℝ)^(ℓ+1)) (by positivity)
    (fun j=>by have hmass:=badLayer_large_mass hlam h j;simpa [mul_assoc] using hmass)
  refine hh.trans_eq ?_
  congr 1
  rw [pow_succ]
  ring

end
end PlanarFourier.OST
