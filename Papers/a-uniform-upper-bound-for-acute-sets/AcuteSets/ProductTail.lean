import AcuteSets.ProductBM

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise
variable {n : ℕ}

def pairHeight (a : Point (n+1)) (z : Point (n+1)×Point (n+1)) : ℝ := ⟪a,z.1-z.2⟫_ℝ

theorem pairHeight_continuous (a : Point (n+1)) : Continuous (pairHeight a) :=
  continuous_const.inner (continuous_fst.sub continuous_snd)

theorem pairHeight_swap (a : Point (n+1)) (z : Point (n+1)×Point (n+1)) : pairHeight a z.swap= -pairHeight a z := by
  change ⟪a,z.2-z.1⟫_ℝ= -⟪a,z.1-z.2⟫_ℝ
  simp only [inner_sub_right]; ring

theorem pairHeight_neg (a : Point (n+1)) (z : Point (n+1)×Point (n+1)) : pairHeight a (-z)= -pairHeight a z := by
  unfold pairHeight; simp only [Prod.fst_neg,Prod.snd_neg,inner_sub_right,inner_neg_right]; ring

theorem pairHeight_mix (a : Point (n+1)) (r s : ℝ) (p q : Point (n+1)×Point (n+1)) :
    pairHeight a (r • p+s • q)=r*pairHeight a p+s*pairHeight a q := by
  change ⟪a,(r • p.1+s • q.1)-(r • p.2+s • q.2)⟫_ℝ=r*⟪a,p.1-p.2⟫_ℝ+s*⟪a,q.1-q.2⟫_ℝ
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
  ring

def pairCap (C : Set (Point (n+1))) (a : Point (n+1)) (t : ℝ) := (C×ˢC)∩{z | t≤pairHeight a z}
def pairNegCap (C : Set (Point (n+1))) (a : Point (n+1)) (t : ℝ) := (C×ˢC)∩{z | pairHeight a z≤-t}

theorem pairCap_measurable {C : Set (Point (n+1))} (hC : MeasurableSet C) (a : Point (n+1)) (t : ℝ) :
    MeasurableSet (pairCap C a t) := (hC.prod hC).inter (measurableSet_le measurable_const (pairHeight_continuous a).measurable)

theorem pairNegCap_measurable {C : Set (Point (n+1))} (hC : MeasurableSet C) (a : Point (n+1)) (t : ℝ) :
    MeasurableSet (pairNegCap C a t) := (hC.prod hC).inter (measurableSet_le (pairHeight_continuous a).measurable measurable_const)

/-- Exact equal cap mass under swapping two genuine independent samples. -/
theorem pairCaps_equal {C : Set (Point (n+1))} (hC : MeasurableSet C) (a : Point (n+1)) (t : ℝ) :
    volume (pairNegCap C a t)=volume (pairCap C a t) := by
  have he : pairNegCap C a t=Prod.swap ⁻¹' pairCap C a t := by
    ext z
    change (z.1∈C ∧ z.2∈C) ∧ pairHeight a z≤-t ↔ (z.2∈C ∧ z.1∈C) ∧ t≤pairHeight a z.swap
    rw [pairHeight_swap]
    constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨h2,h1⟩,by linarith⟩
  rw [he]
  exact (Measure.measurePreserving_swap (μ:=(volume:Measure (Point (n+1)))) (ν:=(volume:Measure (Point (n+1))))).measure_preimage
    (pairCap_measurable hC a t).nullMeasurableSet

theorem product_volume_neg (C : Set (Point (n+1)×Point (n+1))) (hC : MeasurableSet C) : volume (-C)=volume C := by
  have he : -C=(fun x : Point (n+1)×Point (n+1)=>-x) ⁻¹' C := by ext x; simp
  rw [he]
  have hm : MeasurePreserving (fun x : Point (n+1)×Point (n+1)=>-x) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure (Point (n+1)))).prod (Measure.measurePreserving_neg (volume : Measure (Point (n+1))))
  exact hm.measure_preimage hC.nullMeasurableSet

theorem halfDiff_mem {B D : Set (Point (n+1))} (hBD : B-B=(2:ℝ) • D) {p q : Point (n+1)} (hp : p∈B) (hq : q∈B) :
    (1/2:ℝ) • (p-q)∈D := by
  have h : p-q∈B-B := sub_mem_sub hp hq
  rw [hBD] at h
  obtain ⟨z,hz,he⟩ := h
  rw [←he,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
  exact hz

/-- Actual pair-cap Brunn–Minkowski bound, with full 2d-product volume. -/
theorem product_pair_cap_bound {V B D : Set (Point (n+1))}
    (hV : MeasurableSet V) (hD : MeasurableSet D) (hVB : V⊆B)
    (hBD : B-B=(2:ℝ) • D) (a : Point (n+1)) (t : ℝ) :
    volume (pairCap V a t)≤volume (pairCap D a t) := by
  let A := pairCap V a t
  let G := pairNegCap V a t
  have hA := pairCap_measurable hV a t
  have hG := pairNegCap_measurable hV a t
  have hX := pairCap_measurable hD a t
  have hsub : (1/2:ℝ) • A+(1/2:ℝ) • (-G)⊆pairCap D a t := by
    rintro x ⟨u,⟨p,hp,rfl⟩,v,⟨q,hq,rfl⟩,rfl⟩
    have hn : -q∈G := by simpa using hq
    have hp' : p.1∈V ∧ p.2∈V := hp.1
    have hq' : (-q).1∈V ∧ (-q).2∈V := hn.1
    have h1 := halfDiff_mem hBD (hVB hp'.1) (hVB hq'.1)
    have h2 := halfDiff_mem hBD (hVB hp'.2) (hVB hq'.2)
    refine ⟨?_,?_⟩
    · change ((1/2:ℝ) • p.1+(1/2:ℝ) • q.1)∈D ∧ ((1/2:ℝ) • p.2+(1/2:ℝ) • q.2)∈D
      constructor
      · simpa [Prod.fst_neg,sub_neg_eq_add,smul_add] using h1
      · simpa [Prod.snd_neg,sub_neg_eq_add,smul_add] using h2
    · change t≤pairHeight a ((1/2:ℝ) • p+(1/2:ℝ) • q)
      have h3 : t≤pairHeight a p := hp.2
      have h4 : pairHeight a (-q)≤-t := hn.2
      rw [pairHeight_neg] at h4
      rw [pairHeight_mix]
      linarith
  have hh := BM_mul_product hA hG.neg hX (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)+1/2=1) hsub
  rw [product_volume_neg G hG,pairCaps_equal hV a t,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2=1 by norm_num,ENNReal.rpow_one] at hh
  exact hh

/-- Both sides of the actual absolute pair-height tails are disjoint
for positive t and have equal volumes by swapping. -/
theorem pair_abs_tail_volume {C : Set (Point (n+1))} (hC : MeasurableSet C) (a : Point (n+1)) {t : ℝ} (ht : 0<t) :
    volume ((C×ˢC)∩{z | t≤|pairHeight a z|})=2*volume (pairCap C a t) := by
  have he : (C×ˢC)∩{z | t≤|pairHeight a z|}=pairCap C a t∪pairNegCap C a t := by
    ext x; constructor
    · rintro ⟨hx,hy⟩
      change t≤|pairHeight a x| at hy
      rcases le_or_gt 0 (pairHeight a x) with hh|hh
      · exact Or.inl ⟨hx,by change t≤pairHeight a x; rwa [abs_of_nonneg hh] at hy⟩
      · exact Or.inr ⟨hx,by change pairHeight a x≤-t; rw [abs_of_neg hh] at hy; linarith⟩
    · rintro (hx|hx)
      · refine ⟨hx.1,?_⟩
        exact (show t≤pairHeight a x from hx.2).trans (le_abs_self _)
      · refine ⟨hx.1,?_⟩
        have h : pairHeight a x≤-t := hx.2
        exact (show t≤-pairHeight a x from by linarith).trans (neg_le_abs _)
  have hd : Disjoint (pairCap C a t) (pairNegCap C a t) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h1 : t≤pairHeight a x := hx.2
    have h2 : pairHeight a x≤-t := hy.2
    linarith
  rw [he,measure_union hd (pairNegCap_measurable hC a t),pairCaps_equal hC a t,two_mul]

/-- Tail-volume domination for every positive squared pair height. -/
theorem product_squared_tail_bound {V B D : Set (Point (n+1))}
    (hV : MeasurableSet V) (hD : MeasurableSet D) (hVB : V⊆B)
    (hBD : B-B=(2:ℝ) • D) (a : Point (n+1)) {t : ℝ} (ht : 0<t) :
    volume ((V×ˢV)∩{z | t≤pairHeight a z^2})≤volume ((D×ˢD)∩{z | t≤pairHeight a z^2}) := by
  have he : {z : Point (n+1)×Point (n+1) | t≤pairHeight a z^2}={z | Real.sqrt t≤|pairHeight a z|} := by
    ext z; change t≤pairHeight a z^2 ↔ Real.sqrt t≤|pairHeight a z|
    rw [←sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _),Real.sq_sqrt ht.le,sq_abs]
  rw [he,pair_abs_tail_volume hV a (Real.sqrt_pos.mpr ht),pair_abs_tail_volume hD a (Real.sqrt_pos.mpr ht)]
  exact mul_le_mul_left' (product_pair_cap_bound hV hD hVB hBD a (Real.sqrt t)) 2

/-- Layer cake integrates the genuine squared pair-height tail bound to
an inequality for the actual ordinary Lebesgue second-moment integrals. -/
theorem product_second_integral_bound {V B D : Set (Point (n+1))}
    (hV : IsCompact V) (hD : IsCompact D) (hVB : V⊆B)
    (hBD : B-B=(2:ℝ) • D) (a : Point (n+1)) :
    (∫ z in V×ˢV,pairHeight a z^2)≤∫ z in D×ˢD,pairHeight a z^2 := by
  let μ : Measure (Point (n+1)×Point (n+1)) := volume.restrict (V×ˢV)
  let ν : Measure (Point (n+1)×Point (n+1)) := volume.restrict (D×ˢD)
  let F := fun z : Point (n+1)×Point (n+1)=>pairHeight a z^2
  have hF : Continuous F := (pairHeight_continuous a).pow 2
  have hnn (z : Point (n+1)×Point (n+1)) : 0≤F z := sq_nonneg _
  have hνi : Integrable F ν := hF.continuousOn.integrableOn_compact (hD.prod hD)
  have hfin := hνi.lintegral_lt_top
  have hcmp : ∫⁻ z,ENNReal.ofReal (F z) ∂μ≤∫⁻ z,ENNReal.ofReal (F z) ∂ν := by
    rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ hnn) hF.measurable.aemeasurable,
      lintegral_eq_lintegral_meas_le ν (ae_of_all _ hnn) hF.measurable.aemeasurable]
    apply lintegral_mono_ae
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro t ht
    unfold μ ν
    rw [Measure.restrict_apply (measurableSet_le measurable_const hF.measurable),
      Measure.restrict_apply (measurableSet_le measurable_const hF.measurable),inter_comm _ (V×ˢV),inter_comm _ (D×ˢD)]
    exact product_squared_tail_bound hV.measurableSet hD.measurableSet hVB hBD a ht
  change (∫ z,F z ∂μ)≤∫ z,F z ∂ν
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hF.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hF.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin.ne hcmp

end AcuteSets
