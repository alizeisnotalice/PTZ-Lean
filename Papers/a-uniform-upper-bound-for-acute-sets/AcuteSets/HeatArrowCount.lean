import AcuteSets.HeatPackingGeometry

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {S : Finset (Point (n+1))}

def sourceSet (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (x : Point (n+1)) : Finset (Point (n+1)) :=
  (arrows W lam S x).image Prod.fst

theorem sourceSet_subset (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (x : Point (n+1)) :
    sourceSet W lam S x⊆S := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  exact (mem_arrows_iff.mp he).1

theorem sourceSet_card (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x : Point (n+1)} (hx : x∉secondBody W lam S) :
    (sourceSet W lam S x).card=(arrows W lam S x).card := by
  apply Finset.card_image_iff.mpr
  intro e he f hf hef
  have he1 := mem_arrows_iff.mp he
  have hf1 := mem_arrows_iff.mp hf
  have hf2 : HasArrow W lam S x e.1 f.2 := hef.symm ▸ hf1
  exact Prod.ext hef (arrow_sameSource W hlam hS he1 hf2)

/-- Exact endpoint count: a translated source lies in the union of open
packing cells if and only if it is the source of an actual arrow. -/
theorem mem_openPacking_source (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    {p : Point (n+1)} (hp : p∈S) (x : Point (n+1)) :
    secondMap W lam p+x∈openPacking W lam S↔p∈sourceSet W lam S x := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    have hh := (mem_packCell_interior_iff W lam q (secondMap W lam p+x)).mp hq
    have he : secondMap W lam p+x-secondMap W lam q=x-secondMap W lam (q-p) := by rw [map_sub];module
    rw [he] at hh
    exact Finset.mem_image.mpr ⟨(p,q),mem_arrows_iff.mpr ⟨hp,q.property,hh⟩,rfl⟩
  · intro h
    obtain ⟨⟨a,q⟩,ha,he⟩ := Finset.mem_image.mp h
    change a=p at he;subst a
    have hh := mem_arrows_iff.mp ha
    apply mem_iUnion.mpr
    refine ⟨⟨q,hh.2.1⟩,(mem_packCell_interior_iff W lam q _).mpr ?_⟩
    rw [show secondMap W lam p+x-secondMap W lam q=x-secondMap W lam (q-p) by rw [map_sub];module]
    exact hh.2.2

theorem source_survival_count (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x : Point (n+1)} (hx : x∉secondBody W lam S) :
    (∑ p : ↥S, if secondMap W lam p+x∉openPacking W lam S then (1:ℝ) else 0)=
      (S.card:ℝ)-(arrows W lam S x).card := by
  classical
  have h (p : ↥S) : (if secondMap W lam p+x∉openPacking W lam S then (1:ℝ) else 0)=
      if (p:Point (n+1))∉sourceSet W lam S x then 1 else 0 := by
    by_cases hp : (p:Point (n+1))∈sourceSet W lam S x
    · have hh := (mem_openPacking_source W lam p.property x).mpr hp
      simp [hp,hh]
    · have hh : secondMap W lam p+x∉openPacking W lam S := fun h=>hp ((mem_openPacking_source W lam p.property x).mp h)
      simp [hp,hh]
  simp_rw [h]
  rw [Finset.univ_eq_attach]
  have hattach := Finset.sum_attach S (fun p : Point (n+1)=>if p∉sourceSet W lam S x then (1:ℝ) else 0)
  change (∑ p∈S.attach, (if (p:Point (n+1))∉sourceSet W lam S x then (1:ℝ) else 0))=∑ p∈S, (if p∉sourceSet W lam S x then (1:ℝ) else 0) at hattach
  rw [hattach]
  have he : ∑ p∈S,(if p∉sourceSet W lam S x then (1:ℝ) else 0)=
      ((S\sourceSet W lam S x).card:ℝ) := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have heq : S.filter (fun p=>p∉sourceSet W lam S x)=S\sourceSet W lam S x := by ext p; simp
    rw [heq]
  rw [he,Finset.card_sdiff (sourceSet_subset W lam x),Nat.cast_sub (Finset.card_le_card (sourceSet_subset W lam x)),sourceSet_card W hlam hS hx]

def endpointMass (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (x : Point (n+1)) : ℝ :=
  2*(arrows W lam S x).card/(2:ℝ)^(n+1)

def packingRho (S : Finset (Point (n+1))) : ℝ := S.card/(2:ℝ)^(n+1)

theorem endpointMass_nonneg (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (x : Point (n+1)) :
    0≤endpointMass W lam S x := by unfold endpointMass; positivity

theorem endpointMass_le_rho (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x : Point (n+1)} (hx : x∉secondBody W lam S) :
    endpointMass W lam S x≤packingRho S := by
  unfold endpointMass packingRho
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast arrows_card_bound W hlam hS hx

theorem arrow_pred_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    (p q : Point (n+1)) :
    MeasurableSet {x | HasArrow W lam S x p q} := by
  by_cases hp : p∈S
  · by_cases hq : q∈S
    · have he : {x | HasArrow W lam S x p q}=(fun x=>x-secondMap W lam (q-p)) ⁻¹' interior (secondBody W lam S) := by
        ext x; simp [HasArrow,hp,hq]
      rw [he];exact isOpen_interior.measurableSet.preimage (continuous_id.sub continuous_const).measurable
    · simp [HasArrow,hq]
  · simp [HasArrow,hp]

theorem arrows_card_sum (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (x : Point (n+1)) :
    ((arrows W lam S x).card:ℝ)=∑ e∈S.product S, (if HasArrow W lam S x e.1 e.2 then (1:ℝ) else 0) := by
  classical
  rw [arrows,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem endpointMass_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) :
    Measurable (endpointMass W lam S) := by
  unfold endpointMass
  simp_rw [arrows_card_sum]
  exact ((Finset.measurable_sum _ (fun (e : Point (n+1)×Point (n+1)) _=>measurable_const.piecewise (arrow_pred_measurable W lam e.1 e.2) measurable_const)).const_mul 2).div_const _

end AcuteSets
