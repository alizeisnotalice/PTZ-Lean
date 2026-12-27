import Caloric.ActualRenewalComparisonVariation
import Caloric.ActualRenewalRestrictedSiblingBounds
import Caloric.ActualRenewalCorrectionStrong

/-! Same actual positive Hahn–Jordan comparison joint has the
literal open-transport L7 strong bound. No sign cancellation
is used to estimate its row/column or Lp norms.
Source-only pending restricted physical row/column compile. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

/-- Generic positive measure two-row addition where the two
actual row shapes agree. Both positive joints receive the
same weighting, and their shared row gives a direct weighted
column bound even for infinite input energy. -/
theorem actual_variation_two_common_row {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (ν:Measure Y)(μ:Measure X)(R S T:Measure (Y×X))(hR:R≤S+T)
    (A:Y→ℝ≥0∞)(hA:Measurable A)
    (hS:S.fst≤ν.withDensity A)(hT:T.fst≤ν.withDensity A)
    (B:ℝ≥0∞)
    (hColS:∀(h:X→ℝ≥0∞),Measurable h→(∫⁻v,(A v.1)^(1/2:ℝ)*h v.2∂S)≤B*∫⁻x,h x∂μ)
    (hColT:∀(h:X→ℝ≥0∞),Measurable h→(∫⁻v,(A v.1)^(1/2:ℝ)*h v.2∂T)≤B*∫⁻x,h x∂μ):
    R.fst≤ν.withDensity (fun y=>A y+A y)∧
      ∀(h:X→ℝ≥0∞),Measurable h→
        (∫⁻v,(A v.1+A v.1)^(1/2:ℝ)*h v.2∂R)≤4*B*∫⁻x,h x∂μ:=by
  constructor
  · have hm:=Measure.map_mono hR (measurable_fst:Measurable (Prod.fst:Y×X→Y))
    change R.fst≤Measure.map Prod.fst (S+T) at hm
    rw [Measure.map_add _ _ measurable_fst] at hm
    change R.fst≤S.fst+T.fst at hm
    have h:=hm.trans (add_le_add hS hT)
    rw [←withDensity_add_left hA A] at h
    exact h
  · intro h hh
    let F:Y×X→ℝ≥0∞:=fun v=>(A v.1)^(1/2:ℝ)*h v.2
    have hF:Measurable F:=((hA.comp measurable_fst).pow_const _).mul (hh.comp measurable_snd)
    have hBound(v:Y×X):(A v.1+A v.1)^(1/2:ℝ)*h v.2≤2*F v:=by
      rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ))]
      have h2:(2:ℝ≥0∞)^(1/2:ℝ)≤2:=by
        simpa only [ENNReal.rpow_one] using
          (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ≥0∞)) (by norm_num: (1/2:ℝ)≤1))
      change _≤2*((A v.1)^(1/2:ℝ)*h v.2)
      rw [mul_assoc]
      exact mul_le_mul_left h2 _
    calc
      _≤∫⁻v,(A v.1+A v.1)^(1/2:ℝ)*h v.2∂(S+T):=lintegral_mono' hR le_rfl
      _≤∫⁻v,2*F v∂(S+T):=lintegral_mono hBound
      _=2*((∫⁻v,F v∂S)+∫⁻v,F v∂T):=by rw [lintegral_const_mul _ hF,lintegral_add_measure]
      _≤2*(B*(∫⁻x,h x∂μ)+B*(∫⁻x,h x∂μ)):=
        mul_le_mul_right (add_le_add (hColS h hh) (hColT h hh)) _
      _=4*B*∫⁻x,h x∂μ:=by rw [←two_mul,←mul_assoc,←mul_assoc];norm_num

theorem renewalComparisonVariation_row_column {n k K₀:ℕ}(hK₀:16≤K₀)
    {a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hInd:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hCarrier:renewalNormalizedCarrier (renewalYoungestLength (2*K₀) a n) C=actualRescaledCantor ρ (k+1))
    (x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)(hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hGroup:∀i x,x∈G i→(√(renewalYoungestLength (2*K₀) a n:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i)
    (hSupp:∀p:RenewalFamily n,∀v:ListInput (n-n) (k+1),
      ∀ᵐx∂renewalNormalizedLabelInput (le_rfl:n≤n) (renewalYoungestLength (2*K₀) a n) K C x₀ p w₀ v,
        x∈actualSpatialGroup ρ v.2.2):
    let B:=2*K₀
    let d:=renewalYoungestLength B a n
    let A:=renewalPhysicalL7Row (B:=B) (m:=n) (n:=n) (k:=k+1) le_rfl a
    let R:=renewalComparisonVariationJoint d hρ (by have h:=hSmall;norm_num at h;linarith) K hC x₀ w₀
    let ν:Measure (RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):=
      (renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod Measure.count)
    let μ:Measure (RenewalOldInput n×(Fin (k+1)→Bool)):=(renewalOldParameterLaw n).prod Measure.count
    R.fst≤ν.withDensity (fun y=>A y+A y)∧
      ∀(h:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞),Measurable h→
        (∫⁻v,(A v.1+A v.1)^(1/2:ℝ)*h v.2∂R)≤
          4*ENNReal.ofReal ((2:ℝ)^90)*∫⁻x,h x∂μ:=by
  intro B d A R ν μ
  have hB:0<B:=by unfold B;omega
  have hd:0<d:=renewalYoungestLength_pos hB ha n
  have hρ3:ρ≤1/3:=by have h:=hSmall;norm_num at h;linarith
  let S:=renewalProjectedAggregateLiveTail (B:=B) a ρ K C x₀ n
  let T:=renewalComparisonIsolatedOpenJoint d ρ K hC x₀ w₀
  have hR:R≤S+T:=renewalComparisonVariation_le_open_sum hB ha hρ hρ3 K hInd hC hCarrier x₀ w₀
    G hG hGC hKS hGroup
  have hA:Measurable A:=renewalPhysicalL7Row_measurable le_rfl a
  have hS:S.fst≤ν.withDensity A:=renewalPhysicalProjectedL7_row le_rfl hK₀ (by omega) ha hρ hSmall hSepρ
    K hInd hC hCarrier x₀ w₀ hSupp
  have hAlign:renewalIsolatedPhysicalRow (n:=n) (k:=k) B d=A:=
    funext (renewalIsolatedPhysicalRow_eq_full a)
  have hT:T.fst≤ν.withDensity A:=by
    rw [←hAlign]
    exact renewalIsolatedPhysical_row hK₀ hd hρ hSmall hSepρ K hC x₀ w₀
  have hSCol(h:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hh:Measurable h):
      (∫⁻v,(A v.1)^(1/2:ℝ)*h v.2∂S)≤ENNReal.ofReal ((2:ℝ)^90)*∫⁻x,h x∂μ:=by
    have he:=renewalPhysicalProjectedL7_column le_rfl hK₀ (by omega:0<k+1) ha hρ hSmall hSepρ
      K hInd hC hCarrier x₀ w₀ hSupp h hh
    have hScale:√(normalizedListScale B (n-n+1):ℝ)=1:=by
      rw [show n-n+1=1 by omega]
      change √((B:ℝ)^(1-1:ℕ))=1
      norm_num
    change (∫⁻v,(A v.1)^(1/2:ℝ)*h v.2∂S)≤
      ENNReal.ofReal ((2:ℝ)^90 * (√(normalizedListScale B (n-n+1):ℝ))^3)*∫⁻x,h x∂μ at he
    rw [hScale,one_pow,mul_one] at he
    exact he
  have hTCol(h:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hh:Measurable h):
      (∫⁻v,(A v.1)^(1/2:ℝ)*h v.2∂T)≤ENNReal.ofReal ((2:ℝ)^90)*∫⁻x,h x∂μ:=by
    rw [←hAlign]
    exact renewalIsolatedPhysical_column hK₀ hd hρ hSmall hSepρ K hC x₀ w₀ h hh
  exact actual_variation_two_common_row ν μ R S T hR A hA hS hT _ hSCol hTCol

/-- Strong energy coefficient from the actual common-row
transport. This generic receiver also accepts infinite input
energy; no assumed density or hidden count factor. -/
theorem actual_variation_common_row_energy {X Y:Type*}[MeasurableSpace X][StandardBorelSpace X][Nonempty X]
    [MeasurableSpace Y](ν:Measure Y)[SigmaFinite ν](μ:Measure X)
    (R:Measure (Y×X))(A:Y→ℝ≥0∞)(hA:Measurable A)(hAF:∀ᵐy∂ν,A y≠⊤)
    (hRow:R.fst≤ν.withDensity (fun y=>A y+A y))
    (hCol:∀(h:X→ℝ≥0∞),Measurable h→
      (∫⁻v,(A v.1+A v.1)^(1/2:ℝ)*h v.2∂R)≤4*ENNReal.ofReal ((2:ℝ)^90)*∫⁻x,h x∂μ)
    {f:X→ℝ≥0∞}(hf:Measurable f):
    ∃g:Y→ℝ≥0∞,Measurable g∧
      Measure.map Prod.fst (R.withDensity (f∘Prod.snd))=ν.withDensity g∧
      actualPositiveEnergy ν (3/2) g≤(ENNReal.ofReal ((2:ℝ)^101))^(3/2:ℝ)*actualPositiveEnergy μ (3/2) f:=by
  let P:Y→ℝ≥0∞:=fun y=>A y+A y
  have hP:Measurable P:=hA.add hA
  have hPF:∀ᵐy∂ν,P y≠⊤:=hAF.mono (fun y hy=>ENNReal.add_ne_top.mpr ⟨hy,hy⟩)
  have hCol'(h:X→ℝ≥0∞)(hh:Measurable h):
      (∫⁻v,(P v.1)^(3/2-1:ℝ)*h v.2∂R)≤4*ENNReal.ofReal ((2:ℝ)^90)*∫⁻x,h x∂μ:=by
    rw [show (3/2-1:ℝ)=1/2 by norm_num]
    exact hCol h hh
  obtain ⟨g,hg,he,hE⟩:=actual_positive_transport_energy R ν μ hP hPF hRow
    (p:=3/2) (by norm_num) (4*ENNReal.ofReal ((2:ℝ)^90)) hCol' hf
  have hB:4*ENNReal.ofReal ((2:ℝ)^90)≤(ENNReal.ofReal ((2:ℝ)^101))^(3/2:ℝ):=by
    calc
      _≤ENNReal.ofReal ((2:ℝ)^101):=by
        rw [show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      _≤_:=by
        calc
          ENNReal.ofReal ((2:ℝ)^101)=(ENNReal.ofReal ((2:ℝ)^101))^(1:ℝ):=(ENNReal.rpow_one _).symm
          _≤_:=ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact ⟨g,hg,he,hE.trans (mul_le_mul_left hB _)⟩

end Caloric.Actual
