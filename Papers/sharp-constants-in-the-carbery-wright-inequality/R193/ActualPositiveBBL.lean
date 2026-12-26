import R193.ActualPowerRearrangement

/-! Real positive-parameter Borell–Brascamp–Lieb. The compact-set
one-dimensional addition lemma is retained from our earlier PL port
(Apache 2.0, Anthropic PBC / Abdulrahman Diaa, source recorded in provenance).
Here all densities and integrals are actual Lebesgue measures. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 4000000

private theorem bm_real_compact {K L C : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hK0 : K.Nonempty) (hL0 : L.Nonempty) (h : ∀ x∈K, ∀ y∈L, x+y∈C) :
    volume K+volume L≤volume C := by
  obtain ⟨k,hk,hkg⟩ := hK.exists_isGreatest hK0
  obtain ⟨l,hl,hll⟩ := hL.exists_isLeast hL0
  rw [←measure_preimage_add_right volume (-l) K,←measure_preimage_add_right volume (-k) L,
    ←measure_union₀ (hL.measurableSet.preimage (by fun_prop)).nullMeasurableSet]
  · exact measure_mono fun z hz=>hz.elim (fun hz=>by simpa using h _ hz _ hl)
      (fun hz=>by simpa [add_comm] using h _ hk _ hz)
  · apply measure_mono_null _ (measure_singleton (k+l))
    intro z hz
    apply mem_singleton_iff.mpr
    have h1 : z+ -l≤k := hkg hz.1
    have h2 : l≤z+ -k := hll hz.2
    linarith

private theorem bm_real_measurable {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) (h : ∀ x∈A, ∀ y∈B, x+y∈C) :
    volume A+volume B≤volume C := by
  obtain ⟨x,hx⟩ := hA0
  obtain ⟨y,hy⟩ := hB0
  rw [hA.measure_eq_iSup_isCompact volume,hB.measure_eq_iSup_isCompact volume]
  simp only [iSup_and',iSup_subtype']
  have : Nonempty {K : Set ℝ // K⊆A ∧ IsCompact K} := ⟨⟨∅,by simp⟩⟩
  have : Nonempty {K : Set ℝ // K⊆B ∧ IsCompact K} := ⟨⟨∅,by simp⟩⟩
  refine ENNReal.iSup_add_iSup_le fun ⟨K,hKA,hKc⟩ ⟨L,hLB,hLc⟩ =>
    (add_le_add (measure_mono (subset_insert x K)) (measure_mono (subset_insert y L))).trans ?_
  exact bm_real_compact (hKc.insert x) (hLc.insert y) (insert_nonempty _ _) (insert_nonempty _ _)
    (fun u hu v hv=>h u (insert_subset hx hKA hu) v (insert_subset hy hLB hv))


private theorem density_div_mass {f : ℝ→ℝ} (hf : Measurable f) (hn : ∀ x,0≤f x)
    {F : ℝ} (hF : 0<F) :
    realDensityLaw (fun x=>f x/F) univ=ENNReal.ofReal (1/F)*realDensityLaw f univ := by
  rw [realDensityLaw_apply (hf.div_const F) MeasurableSet.univ,realDensityLaw_apply hf MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [←lintegral_const_mul _ hf.ennreal_ofReal]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/F)]
  congr 1
  ring

private theorem powerBBL_layer {f g h : ℝ→ℝ} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hnf : ∀ x,0≤f x) (hng : ∀ x,0≤g x) (hnh : ∀ x,0≤h x)
    (hf1 : sSup (Set.range f)=1) (hg1 : sSup (Set.range g)=1)
    (hfb : ∀ x,f x≤1) (hgb : ∀ x,g x≤1)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (H : ∀ x y t,0<t → t≤f x → t≤g y → t≤h (a*x+b*y)) :
    ENNReal.ofReal a *realDensityLaw f univ+ENNReal.ofReal b*realDensityLaw g univ≤realDensityLaw h univ := by
  rw [densityLaw_layercake hf hnf MeasurableSet.univ,
      densityLaw_layercake hg hng MeasurableSet.univ,densityLaw_layercake hh hnh MeasurableSet.univ]
  simp only [univ_inter]
  have hm {v : ℝ→ℝ} : Measurable (fun t : ℝ=>volume {x | t≤v x}) :=
    Antitone.measurable fun _ _ hst=>measure_mono fun _ hx=>hst.trans hx
  rw [←lintegral_const_mul _ hm,←lintegral_const_mul _ hm,←lintegral_add_left (hm.const_mul _)]
  refine setLIntegral_mono_ae' measurableSet_Ioi ?_
  filter_upwards [measure_zero_iff_ae_notMem.1 (measure_singleton (1:ℝ))] with t ht1 ht
  rcases lt_or_gt_of_ne (mem_singleton_iff.not.1 ht1) with hlt|hgt
  · have hmeasA : MeasurableSet (a • {x | t≤f x}) :=
      (measurableSet_le measurable_const hf).const_smul₀ a
    have hmeasB : MeasurableSet (b • {x | t≤g x}) :=
      (measurableSet_le measurable_const hg).const_smul₀ b
    have hAne : (a • {x | t≤f x}).Nonempty := by
      apply Set.Nonempty.smul_set
      by_contra h
      have hle : sSup (Set.range f)≤t := csSup_le (Set.range_nonempty f) (by
        rintro _ ⟨x,rfl⟩
        exact le_of_not_ge (fun hx=>h ⟨x,hx⟩))
      linarith
    have hBne : (b • {x | t≤g x}).Nonempty := by
      apply Set.Nonempty.smul_set
      by_contra h
      have hle : sSup (Set.range g)≤t := csSup_le (Set.range_nonempty g) (by
        rintro _ ⟨x,rfl⟩
        exact le_of_not_ge (fun hx=>h ⟨x,hx⟩))
      linarith
    have hm' := bm_real_measurable hmeasA hmeasB hAne hBne
      (C:={x | t≤h x}) (fun _ ⟨x,hx,hxe⟩ _ ⟨y,hy,hye⟩=>by
        exact hxe ▸ hye ▸ H x y t ht hx hy)
    simpa [Measure.addHaar_smul,abs_of_pos,ha,hb] using hm'
  · have hle {v : ℝ→ℝ} (hv : ∀ x,v x≤1) : {x | t≤v x}=∅ :=
      eq_empty_of_forall_notMem fun x hx=>not_le_of_gt hgt (hx.trans (hv x))
    simp [hle hfb,hle hgb]

/-- Positive BBL in one true dimension; no assumption on h where
an input density vanishes. All three total masses are finite. -/
theorem actual_BBL_real {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1)
    {f g h : ℝ→ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hnf : ∀ x,0≤f x) (hng : ∀ x,0≤g x) (hnh : ∀ x,0≤h x)
    (hfb : BddAbove (Set.range f)) (hgb : BddAbove (Set.range g))
    (hfpos : ∃ x,0<f x) (hfa : realDensityLaw f univ≠⊤) (hg0 : 0<(realDensityLaw g).real univ)
    (hfin : realDensityLaw h univ≠⊤) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (H : ∀ x y,0<f x → 0<g y →
      a*(f x)^(σ/(1-σ))+b*(g y)^(σ/(1-σ))≤(h (a*x+b*y))^(σ/(1-σ))) :
    a*((realDensityLaw f).real univ)^σ+b*((realDensityLaw g).real univ)^σ≤
      ((realDensityLaw h).real univ)^σ := by
  let γ := σ/(1-σ)
  have hγ : 0<γ := div_pos hσ (sub_pos.mpr hσ1)
  let F := sSup (Set.range f)
  let G := sSup (Set.range g)
  let X := a*F^γ+b*G^γ
  let J := X^(1/γ)
  let A := (realDensityLaw f).real univ
  let B := (realDensityLaw g).real univ
  let C := (realDensityLaw h).real univ
  have hFle : ∀ x,f x≤F := fun x=>le_csSup hfb (Set.mem_range_self x)
  have hGle : ∀ x,g x≤G := fun x=>le_csSup hgb (Set.mem_range_self x)
  obtain ⟨x,hfx⟩ := hfpos
  have hF : 0<F := hfx.trans_le (hFle x)
  have hf0 : 0≤A := measureReal_nonneg
  have hG : 0<G := by
    by_contra! hG
    have he : g=fun _=>0 := funext fun x=>le_antisymm ((hGle x).trans hG) (hng x)
    rw [he,realDensityLaw] at hg0
    simp at hg0
  have hX : 0<X := add_pos (mul_pos ha (Real.rpow_pos_of_pos hF _))
    (mul_pos hb (Real.rpow_pos_of_pos hG _))
  have hJ : 0<J := Real.rpow_pos_of_pos hX _
  have hn1 : sSup (Set.range (fun x=>f x/F))=1 := by
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x,rfl⟩
      exact (div_le_one hF).2 (hFle x)
    · by_contra! hc
      let z := sSup (Set.range (fun x=>f x/F))
      have hz : ∀ x,f x/F≤z := fun x=>le_csSup ⟨1,by rintro _ ⟨y,rfl⟩; exact (div_le_one hF).2 (hFle y)⟩ (Set.mem_range_self x)
      have h := csSup_le (Set.range_nonempty f) (show ∀ x∈Set.range f,x≤z*F from by
        rintro _ ⟨x,rfl⟩
        exact (div_le_iff₀ hF).1 (hz x))
      change F≤z*F at h
      exact (not_le_of_gt (mul_lt_mul_of_pos_right hc hF)) (by simpa using h)
  have hn2 : sSup (Set.range (fun x=>g x/G))=1 := by
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x,rfl⟩
      exact (div_le_one hG).2 (hGle x)
    · by_contra! hc
      let z := sSup (Set.range (fun x=>g x/G))
      have hz : ∀ x,g x/G≤z := fun x=>le_csSup ⟨1,by rintro _ ⟨y,rfl⟩; exact (div_le_one hG).2 (hGle y)⟩ (Set.mem_range_self x)
      have h := csSup_le (Set.range_nonempty g) (show ∀ x∈Set.range g,x≤z*G from by
        rintro _ ⟨x,rfl⟩
        exact (div_le_iff₀ hG).1 (hz x))
      change G≤z*G at h
      exact (not_le_of_gt (mul_lt_mul_of_pos_right hc hG)) (by simpa using h)
  have hlevel : ∀ x y t,0<t → t≤f x/F → t≤g y/G → t≤h (a*x+b*y)/J := by
    intro x y t ht hx hy
    have hx' : t*F≤f x := (le_div_iff₀ hF).1 hx
    have hy' : t*G≤g y := (le_div_iff₀ hG).1 hy
    have H' := H x y ((mul_pos ht hF).trans_le hx') ((mul_pos ht hG).trans_le hy')
    change _≤(h (a*x+b*y))^γ at H'
    have H'' := (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg ht.le hF.le) hx' hγ.le) ha.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg ht.le hG.le) hy' hγ.le) hb.le)).trans H'
    apply (le_div_iff₀ hJ).2
    apply (Real.rpow_le_rpow_iff (mul_nonneg ht.le hJ.le) (hnh _) hγ).1
    rw [Real.mul_rpow ht.le hJ.le,show J^γ=X by
      dsimp [J]; rw [←Real.rpow_mul hX.le,show 1/γ*γ=1 by field_simp,Real.rpow_one]]
    rw [Real.mul_rpow ht.le hF.le,Real.mul_rpow ht.le hG.le] at H''
    change t^γ*(a*F^γ+b*G^γ)≤_
    convert H'' using 1 <;> ring
  have Hm := powerBBL_layer (hf.div_const F) (hg.div_const G) (hh.div_const J)
    (fun x=>div_nonneg (hnf x) hF.le) (fun x=>div_nonneg (hng x) hG.le)
    (fun x=>div_nonneg (hnh x) hJ.le) hn1 hn2
    (fun x=>(div_le_one hF).2 (hFle x)) (fun x=>(div_le_one hG).2 (hGle x)) ha hb hlevel
  rw [density_div_mass hf hnf hF,density_div_mass hg hng hG,density_div_mass hh hnh hJ] at Hm
  have hga : realDensityLaw g univ≠⊤ := by intro ht; simp [measureReal_def,ht] at hg0
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) Hm
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfa))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hga)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hb.le,ENNReal.toReal_ofReal (by positivity : 0≤1/F),
    ENNReal.toReal_ofReal (by positivity : 0≤1/G),ENNReal.toReal_ofReal (by positivity : 0≤1/J)] at hR
  let Y := a*(A/F)+b*(B/G)
  have hY : 0<Y := add_pos_of_nonneg_of_pos (mul_nonneg ha.le (div_nonneg hf0 hF.le)) (mul_pos hb (div_pos hg0 hG))
  have hC : J*Y≤C := by
    have H := mul_le_mul_of_nonneg_left hR hJ.le
    have he : J*(1/J*C)=C := by field_simp
    change J*(a*(1/F*A)+b*(1/G*B))≤J*(1/J*C) at H
    rw [he] at H
    convert H using 1 <;> dsimp [Y] <;> ring
  have hmul : γ*(1-σ)=σ := by dsimp [γ]; field_simp [sub_ne_zero.mpr (Ne.symm hσ1.ne)]
  have hterm (c U V : ℝ) (hc : 0<c) (hU : 0<U) (hV : 0≤V) :
      (c*U^γ)^(1-σ)*(c*(V/U))^σ=c*V^σ := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hU.le _),Real.mul_rpow hc.le (div_nonneg hV hU.le),
      ←Real.rpow_mul hU.le,hmul,Real.div_rpow hV hU.le]
    have he : c^(1-σ)*c^σ=c := by rw [←Real.rpow_add hc,show 1-σ+σ=1 by ring,Real.rpow_one]
    calc
      _= (c^(1-σ)*c^σ)*(U^σ*(V^σ/U^σ)) := by ring
      _=c*V^σ := by rw [he]; field_simp [(Real.rpow_pos_of_pos hU σ).ne']
  have Hsum := weighted_geom_superadd hσ.le hσ1.le
    (mul_nonneg ha.le (Real.rpow_nonneg hF.le γ))
    (mul_nonneg ha.le (div_nonneg hf0 hF.le))
    (mul_nonneg hb.le (Real.rpow_nonneg hG.le γ))
    (mul_nonneg hb.le (div_nonneg hg0.le hG.le)) hX hY
  rw [hterm a F A ha hF hf0,hterm b G B hb hG hg0.le] at Hsum
  have he : J^σ=X^(1-σ) := by
    dsimp [J]
    rw [←Real.rpow_mul hX.le,show 1/γ*σ=1-σ by dsimp [γ]; field_simp]
  change a*A^σ+b*B^σ≤C^σ
  change a*A^σ+b*B^σ≤X^(1-σ)*Y^σ at Hsum
  rw [←he,←Real.mul_rpow hJ.le hY.le] at Hsum
  exact Hsum.trans (Real.rpow_le_rpow (mul_nonneg hJ.le hY.le) hC hσ.le)

end
end R193.Actual
