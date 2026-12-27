import PlanarFourier.OSTDensityCluster
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real
open scoped ENNReal Classical BigOperators
noncomputable section

theorem enlarged_representatives (S:Finset TreeTop)(ℓ:ℕ)
    (hD:(S:Set TreeTop).PairwiseDisjoint TreeTop.phase):
    ∃ R:Finset TreeTop,R⊆S ∧ (R:Set TreeTop).PairwiseDisjoint (enlargedPhase ℓ) ∧
      ∑ T∈S,T.len≤(2:ℝ)^(ℓ+3)*(∑ T∈R,T.len) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne:S.Nonempty
    · obtain ⟨T,hT,hmax⟩:=S.exists_max_image TreeTop.len hne
      let A:=S.filter (fun U=>(enlargedPhase ℓ U∩enlargedPhase ℓ T).Nonempty)
      let B:=S\A
      have hA:A⊆S:=filter_subset _ _
      have hTA:T∈A:=by
        apply mem_filter.mpr
        refine ⟨hT,⟨(T.time.center,T.freq),?_,?_⟩⟩ <;>
          exact ⟨by unfold Dyadic.dilate;constructor <;> nlinarith [T.time.len_pos,pow_pos (by norm_num:(0:ℝ)<2) ℓ],T.freq_mem_band⟩
      have hB:B⊂S:=by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset,?_⟩
        intro he
        exact (mem_sdiff.mp (show T∈B from he.symm ▸ hT)).2 hTA
      obtain ⟨R,hR,hRD,hRS⟩:=ih B hB (fun U hU V hV hne=>hD (mem_sdiff.mp hU).1 (mem_sdiff.mp hV).1 hne)
      have hC:=density_cluster_len A T ℓ (fun U hU V hV hne=>hD (hA hU) (hA hV) hne) (fun U hU=>hmax U (hA hU)) (fun U hU=>(mem_filter.mp hU).2)
      have hTR:T∉R:=fun hh=>(mem_sdiff.mp (hR hh)).2 hTA
      refine ⟨insert T R,insert_subset hT (hR.trans sdiff_subset),?_,?_⟩
      · intro U hU V hV hne
        change U∈insert T R at hU
        change V∈insert T R at hV
        rcases mem_insert.mp hU with heU|hUR
        · subst U
          rcases mem_insert.mp hV with heV|hVR
          · subst V
            exact (hne rfl).elim
          · have hVA:V∉A:=(mem_sdiff.mp (hR hVR)).2
            apply Set.disjoint_left.mpr
            intro p hpT hpV
            exact hVA (mem_filter.mpr ⟨(mem_sdiff.mp (hR hVR)).1,⟨p,hpV,hpT⟩⟩)
        · rcases mem_insert.mp hV with heV|hVR
          · subst V
            have hUA:U∉A:=(mem_sdiff.mp (hR hUR)).2
            apply Set.disjoint_left.mpr
            intro p hpU hpT
            exact hUA (mem_filter.mpr ⟨(mem_sdiff.mp (hR hUR)).1,⟨p,hpU,hpT⟩⟩)
          · exact hRD hUR hVR hne
      · have he:A∪B=S:=by
          ext U
          simp only [B,Finset.mem_union,Finset.mem_sdiff]
          constructor
          · rintro (h|⟨h,_⟩);exact hA h;exact h
          · intro h
            by_cases hu:U∈A
            · exact Or.inl hu
            · exact Or.inr ⟨h,hu⟩
        have hd:Disjoint A B:=Finset.disjoint_sdiff
        rw [←he,sum_union hd,sum_insert hTR,mul_add]
        exact add_le_add hC hRS
    · have h:S=∅:=not_nonempty_iff_eq_empty.mp hne
      subst S
      exact ⟨∅,by simp,by simp,by simp⟩

theorem density_same_dilate_packing {N:ℕ}(S:Finset TreeTop)(ℓ:ℕ)(E:Set ℝ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q d:ℝ)
    (hξ:∀ i,Measurable (ξ i))(ha:∀ i,Measurable (a i))
    (hbudget:∀ x,∑ i:Fin N,‖a i x‖^q≤1)
    (hd:0<d)
    (hD:(S:Set TreeTop).PairwiseDisjoint TreeTop.phase)
    (hm:∀ T∈S,ENNReal.ofReal (d*T.len)≤(512:ℝ≥0∞)*(1/8:ℝ≥0∞)^ℓ*dilateMass T ℓ E ξ a q):
    (∑ T∈S,ENNReal.ofReal T.len)≤
      ((4096:ℝ≥0∞)*(1/4:ℝ≥0∞)^ℓ*(ENNReal.ofReal d)⁻¹)*volume E:=by
  obtain ⟨R,hR,hRD,hRS⟩:=enlarged_representatives S ℓ hD
  have hd' : ENNReal.ofReal d≠0:=(ENNReal.ofReal_pos.mpr hd).ne'
  have hRlen : (∑ T∈R,ENNReal.ofReal T.len)≤
      ((512:ℝ≥0∞)*(1/8:ℝ≥0∞)^ℓ*(ENNReal.ofReal d)⁻¹)*volume E:=by
    have hterm (T:TreeTop)(hT:T∈R):
        ENNReal.ofReal T.len≤((512:ℝ≥0∞)*(1/8:ℝ≥0∞)^ℓ*(ENNReal.ofReal d)⁻¹)*dilateMass T ℓ E ξ a q:=by
      have h:=hm T (hR hT)
      rw [ENNReal.ofReal_mul hd.le] at h
      have h' := mul_le_mul_left' h (ENNReal.ofReal d)⁻¹
      rw [←mul_assoc,ENNReal.inv_mul_cancel hd' ENNReal.ofReal_ne_top,one_mul] at h'
      exact h'.trans_eq (by ac_rfl)
    calc
      _≤∑ T∈R,((512:ℝ≥0∞)*(1/8:ℝ≥0∞)^ℓ*(ENNReal.ofReal d)⁻¹)*dilateMass T ℓ E ξ a q:=
        sum_le_sum hterm
      _≤_:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_left' (disjoint_marginal_sum R ℓ E ξ a q hξ ha hbudget hRD) _
  have hsum : (∑ T∈S,ENNReal.ofReal T.len)≤(2:ℝ≥0∞)^(ℓ+3)*(∑ T∈R,ENNReal.ofReal T.len):=by
    have hh:=ENNReal.ofReal_le_ofReal hRS
    rw [ENNReal.ofReal_sum_of_nonneg (fun T _=>T.len_pos.le),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_sum_of_nonneg (fun T _=>T.len_pos.le)] at hh
    exact hh
  apply hsum.trans
  refine (mul_le_mul_left' hRlen _).trans_eq ?_
  rw [pow_add]
  norm_num
  have he:(1/4:ℝ≥0∞)=2*(1/8):=by
    rw [one_div,one_div,show (8:ℝ≥0∞)=2*4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)),
      ←mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul]
  simp only [one_div] at he
  rw [he,mul_pow]
  have hnum:(8:ℝ≥0∞)*512=4096:=by exact_mod_cast (show (8:ℕ)*512=4096 by decide)
  calc
    _=(8*512)*(2^ℓ*8⁻¹^ℓ)*((ENNReal.ofReal d)⁻¹*volume E):=by ac_rfl
    _=_:=by rw [hnum];ac_rfl

/-- True weighted phase-plane packing from pairwise disjoint
original top rectangles and their actual density lower bounds. -/
theorem disjoint_density_packing {N:ℕ}(S:Finset TreeTop)(E:Set ℝ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q d:ℝ)
    (hξ:∀ i,Measurable (ξ i))(ha:∀ i,Measurable (a i))
    (hbudget:∀ x,∑ i:Fin N,‖a i x‖^q≤1)(hd:0<d)
    (hD:(S:Set TreeTop).PairwiseDisjoint TreeTop.phase)
    (h:∀ T∈S,ENNReal.ofReal (d*T.len)<densityMass T E ξ a q):
    (∑ T∈S,ENNReal.ofReal T.len)≤(8192:ℝ≥0∞)*(ENNReal.ofReal d)⁻¹*volume E:=by
  classical
  let ℓ (T:TreeTop):ℕ:=if hT:T∈S then Classical.choose (densityMass_pigeonhole T E ξ a q d hξ ha hd (h T hT)) else 0
  have hℓ (T:TreeTop)(hT:T∈S):ENNReal.ofReal (d*T.len)≤(512:ℝ≥0∞)*(1/8:ℝ≥0∞)^(ℓ T)*dilateMass T (ℓ T) E ξ a q:=by
    unfold ℓ
    rw [dif_pos hT]
    exact (Classical.choose_spec (densityMass_pigeonhole T E ξ a q d hξ ha hd (h T hT))).le
  let A (j:ℕ):Finset TreeTop:=S.filter (fun T=>ℓ T=j)
  let C:ℝ≥0∞:= (4096:ℝ≥0∞)*(ENNReal.ofReal d)⁻¹*volume E
  have hA (j:ℕ): (∑ T∈A j,ENNReal.ofReal T.len)≤C*(1/4:ℝ≥0∞)^j:=by
    have hh:=density_same_dilate_packing (A j) j E ξ a q d hξ ha hbudget hd (fun U hU V hV hne=>hD (mem_filter.mp hU).1 (mem_filter.mp hV).1 hne)
      (fun T hT=>by have hh:=hℓ T (mem_filter.mp hT).1;rw [(mem_filter.mp hT).2] at hh;exact hh)
    exact hh.trans_eq (by unfold C;ac_rfl)
  calc
    _=∑ j∈S.image ℓ,∑ T∈A j,ENNReal.ofReal T.len:=by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun T hT=>mem_image.mpr ⟨T,hT,rfl⟩) _
    _≤∑ j∈S.image ℓ,C*(1/4:ℝ≥0∞)^j:=sum_le_sum (fun j _=>hA j)
    _≤∑' j:ℕ,C*(1/4:ℝ≥0∞)^j:=ENNReal.sum_le_tsum _
    _≤_:=by
      rw [ENNReal.tsum_mul_left]
      have hfrac:(1/4:ℝ≥0∞)≤1/2:=by
        rw [one_div,one_div]
        exact ENNReal.inv_le_inv.mpr (by norm_num)
      have hgeom : (∑' j:ℕ,(1/4:ℝ≥0∞)^j)≤2:=by
        calc
          _≤∑' j:ℕ,(1/2:ℝ≥0∞)^j:=ENNReal.tsum_le_tsum (fun j:ℕ=>pow_le_pow_left' hfrac j)
          _=2:=by rw [ENNReal.tsum_geometric,one_div,ENNReal.one_sub_inv_two,inv_inv]
      refine (mul_le_mul_left' hgeom C).trans_eq ?_
      unfold C
      have hnum:(2:ℝ≥0∞)*4096=8192:=by exact_mod_cast (show (2:ℕ)*4096=8192 by decide)
      calc
        _=(2*4096)*((ENNReal.ofReal d)⁻¹*volume E):=by ac_rfl
        _=_:=by rw [hnum,mul_assoc]

end
end PlanarFourier.OST
