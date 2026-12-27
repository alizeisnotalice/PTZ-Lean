import Caloric.ActualPlanarPerronCandidates
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Actual classical planar PWB resolutivity and uniqueness of the
representing finite Borel measure for arbitrary bounded open planar
domains. Connectedness is not needed. The classical test is the
Laplacian on the complex chart. No Kellogg regularity or analytic
identity assumed. All prior source modules await kernel checking;
this terminal draft is not an acceptance record. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
set_option maxHeartbeats 2400000

theorem planarBounded_compl_nonempty {D:Set (Spatial 2)}(hB:Bornology.IsBounded D):
    Dᶜ.Nonempty:=by
  by_contra h
  have he:D=univ:=by
    ext y
    simp only [mem_univ,iff_true]
    by_contra hy
    exact h ⟨y,hy⟩
  rw [he] at hB
  exact NormedSpace.unbounded_univ ℝ (Spatial 2) hB

private theorem planarEReal_le_of_add {a:EReal}{b:ℝ}
    (h:∀ε>0,a≤((b+ε:ℝ):EReal)):a≤(b:EReal):=by
  by_contra! H
  have hTop:a≠⊤:=ne_top_of_le_ne_top (EReal.coe_ne_top _) (h 1 zero_lt_one)
  have hBot:a≠⊥:=ne_bot_of_gt H
  have he:(a.toReal:EReal)=a:=EReal.coe_toReal hTop hBot
  have hB:b<a.toReal:=EReal.coe_lt_coe_iff.mp (he.symm ▸ H)
  have hGap:=h ((a.toReal-b)/2) (by linarith)
  rw [←he,EReal.coe_le_coe_iff] at hGap
  simp only [EReal.toReal_coe] at hGap
  linarith

private theorem planarEReal_ge_of_sub {a:EReal}{b:ℝ}
    (h:∀ε>0,((b-ε:ℝ):EReal)≤a):(b:EReal)≤a:=by
  apply EReal.neg_le_neg_iff.mp
  apply planarEReal_le_of_add (b:=-b)
  intro ε hε
  have hE:=EReal.neg_le_neg_iff.mpr (h ε hε)
  rw [←EReal.coe_neg] at hE
  convert hE using 1 <;> congr 1 <;> ring

theorem actual_planar_upper_resolutive {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D)(f:Spatial 2→ᵇℝ){x:Spatial 2}(hx:x∈D):
    planarPerronUpper D f x=((ellipticRealExit D f x:ℝ):EReal):=by
  have hC:=planarBounded_compl_nonempty hB
  apply le_antisymm
  · apply planarEReal_le_of_add
    intro η hη
    obtain ⟨V,hVc,hVS,⟨M,hM⟩,hVB,hVE⟩:=planarUpper_candidate_approx hD hC hB f hx hη
    have hVBound:∃L:ℝ,∀y∈D,L≤V y:=by
      refine ⟨-M,?_⟩
      intro y hy
      have H:=hM y
      rw [Real.norm_eq_abs,abs_le] at H
      exact H.1
    exact (planarPerronUpper_le_member (planarUpper_strict_candidate hVc hVS hVBound hVB) x).trans
      (EReal.coe_le_coe_iff.mpr hVE)
  · apply le_sInf
    rintro a ⟨v,hv,rfl⟩
    apply planarEReal_ge_of_sub
    intro η hη
    let g:Spatial 2→ᵇℝ:=-f
    obtain ⟨V,hVc,hVS,⟨M,hM⟩,hVB,hVE⟩:=planarUpper_candidate_approx hD hC hB g hx hη
    let W(y:Spatial 2):ℝ:=-V y
    have hWc:ContinuousOn W D:=hVc.neg
    have hWS:planarStrictSubmean D W:=by
      intro c r hr hSub
      have P:=hVS c r hr hSub
      change -V c<ellipticRealExit (ball c r) (fun y=>-V y) c
      rw [ellipticRealExit,integral_neg]
      exact neg_lt_neg P
    have hWB:planarBoundaryUpper D f W:=planarBoundaryUpper_neg hVB
    have hComp:=planarUpper_dominates_strictSubmean hD hB hv hWc hWS hWB hx
    have hWE:ellipticRealExit D f x-η≤W x:=by
      change V x≤ellipticRealExit D (fun y=>-f y) x+η at hVE
      rw [ellipticRealExit,integral_neg] at hVE
      change V x≤-ellipticRealExit D f x+η at hVE
      unfold W
      change ellipticRealExit D f x-η≤ -V x
      linarith
    exact (EReal.coe_le_coe_iff.mpr hWE).trans hComp

theorem actual_planar_resolutive {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D)(f:Spatial 2→ᵇℝ){x:Spatial 2}(hx:x∈D):
    planarPerronUpper D f x=((ellipticRealExit D f x:ℝ):EReal)∧
      planarPerronLower D f x=((ellipticRealExit D f x:ℝ):EReal):=by
  refine ⟨actual_planar_upper_resolutive hD hB f hx,?_⟩
  rw [planarPerronLower,show (fun y=>-f y)=(-f:Spatial 2→ᵇℝ) from rfl,
    actual_planar_upper_resolutive hD hB (-f) hx]
  rw [ellipticRealExit,show (fun y=>(-f:Spatial 2→ᵇℝ) y)=(fun y=>-f y) from rfl,
    integral_neg,EReal.coe_neg,neg_neg]
  rfl

theorem planarPerronUpper_frontier_congr {D:Set (Spatial 2)}{f g:Spatial 2→ℝ}
    (hfg:EqOn f g (frontier D))(x:Spatial 2):
    planarPerronUpper D f x=planarPerronUpper D g x:=by
  have hEq:∀v,planarUpperClass D f v↔planarUpperClass D g v:=by
    intro v
    constructor
    · intro hv
      refine ⟨hv.1,hv.2.1,hv.2.2.1,?_⟩
      intro e he ε hε
      have H:=hv.2.2.2 e he ε hε
      simpa only [hfg he] using H
    · intro hv
      refine ⟨hv.1,hv.2.1,hv.2.2.1,?_⟩
      intro e he ε hε
      have H:=hv.2.2.2 e he ε hε
      simpa only [hfg he] using H
  unfold planarPerronUpper
  congr 1
  ext a
  simp only [mem_setOf_eq]
  exact exists_congr fun v=>and_congr_left (fun _=>hEq v)

def planarBoundaryDatum (D:Set (Spatial 2))(f:frontier D→ᵇℝ)(y:Spatial 2):ℝ:=
  if h:y∈frontier D then f ⟨y,h⟩ else 0

/-- Every bounded continuous boundary datum, including irregular
boundary points. Tietze is applied only to the closed frontier and
does not presume regularity of the domain. -/
theorem actual_planar_boundary_resolutive {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D)(f:frontier D→ᵇℝ){x:Spatial 2}(hx:x∈D):
    ∃F:Spatial 2→ᵇℝ,(∀(e:Spatial 2)(he:e∈frontier D),F e=f ⟨e,he⟩)∧
      planarPerronUpper D (planarBoundaryDatum D f) x=((ellipticRealExit D F x:ℝ):EReal)∧
      planarPerronLower D (planarBoundaryDatum D f) x=((ellipticRealExit D F x:ℝ):EReal):=by
  obtain ⟨F,_,hF⟩:=BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed f isClosed_frontier
  have hFE:∀e(h:e∈frontier D),F e=f ⟨e,h⟩:=fun e he=>
    congrArg (fun H:frontier D→ᵇℝ=>H ⟨e,he⟩) hF
  have hEq:EqOn (planarBoundaryDatum D f) F (frontier D):=by
    intro e he
    simp [planarBoundaryDatum,he,hFE e he]
  have hR:=actual_planar_resolutive hD hB F hx
  refine ⟨F,hFE,(planarPerronUpper_frontier_congr hEq x).trans hR.1,?_⟩
  rw [planarPerronLower,planarPerronUpper_frontier_congr (show
    EqOn (fun y=>-planarBoundaryDatum D f y) (fun y=>-F y) (frontier D) from
      fun y hy=>congrArg Neg.neg (hEq hy))]
  exact hR.2

/-- The finite representing measure is unique. The hypothesis
describes a candidate analytic PWB representing law, not a Brownian
identification premise: the actual Brownian law itself satisfies the
representation by the independently proved theorem above. -/
theorem actual_planar_representation_unique {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D){x:Spatial 2}(hx:x∈D)
    (μ:Measure (Spatial 2))[IsFiniteMeasure μ]
    (hμ:∀f:Spatial 2→ᵇℝ,planarPerronUpper D f x=((∫y,f y∂μ:ℝ):EReal)):
    μ=harmonicMeasure D x:=by
  letI:IsProbabilityMeasure (harmonicMeasure D x):=ellipticMeasure_probability_all (by norm_num) hD hB x
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact EReal.coe_eq_coe_iff.mp ((hμ f).symm.trans (actual_planar_upper_resolutive hD hB f hx))

theorem actual_planar_representing_probability {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D){x:Spatial 2}(hx:x∈D):
    ∃μ:Measure (Spatial 2),IsProbabilityMeasure μ∧μ (frontier D)ᶜ=0∧
      (∀f:Spatial 2→ᵇℝ,planarPerronUpper D f x=((∫y,f y∂μ:ℝ):EReal)∧
        planarPerronLower D f x=((∫y,f y∂μ:ℝ):EReal))∧
      μ=harmonicMeasure D x:=by
  exact ⟨harmonicMeasure D x,ellipticMeasure_probability_all (by norm_num) hD hB x,
    ellipticMeasure_frontier_full hD hx,fun f=>actual_planar_resolutive hD hB f hx,rfl⟩

#print axioms actual_planar_upper_resolutive
#print axioms actual_planar_resolutive
#print axioms actual_planar_boundary_resolutive
#print axioms actual_planar_representation_unique
#print axioms actual_planar_representing_probability
end Caloric.Actual
