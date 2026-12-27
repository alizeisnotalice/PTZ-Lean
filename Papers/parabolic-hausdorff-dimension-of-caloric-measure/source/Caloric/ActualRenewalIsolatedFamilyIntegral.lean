import Caloric.ActualRenewalIsolatedRecordedTest

/-! Exact normalized-family conditional law implies the true
physical weighted recorded-joint marginal, including both output
sides and immediate hits. No finite time-window approximation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

theorem renewalIsolatedSimpleTest_section {n k:ℕ}{d:ℝ≥0}(hd:0<d){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (hD:√(d:ℝ)=ρ^k)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hf:Measurable f)
    (H:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞)(hH:Measurable H)
    (z:RenewalSiblingFamily n k×RenewalPhase):
    let a:=actualCantorSiblingCenter ρ z.1.2
    let F:=fun t=>renewalSiblingInput f false (z.1,t)
    let G:=fun t=>renewalSiblingInput f true (z.1,t)
    let L:=fun b=>physicalSiblingOutput hd a z.2 false b F+physicalSiblingOutput hd a z.2 true b G
    (∫⁻v,renewalIsolatedSimpleTest d ρ f H (((z.1.1,v.1),actualCantorChild z.1.2 v.2),z.2)
      ∂(volume:Measure ℝ).prod (Measure.count:Measure Bool))=
      (∫⁻s,H (renewalSiblingOutput z s false)∂L false)+
      ∫⁻s,H (renewalSiblingOutput z s true)∂L true:=by
  intro a F G L
  let Q:ℝ×Bool→ℝ≥0∞:=fun v=>renewalIsolatedSimpleTest d ρ f H
    (((z.1.1,v.1),actualCantorChild z.1.2 v.2),z.2)
  have hChild:Measurable (fun b:Bool=>actualCantorChild z.1.2 b):=measurable_of_countable _
  have hQ:Measurable Q:=(renewalIsolatedSimpleTest_measurable d ρ hf hH).comp
    (((measurable_const.prodMk measurable_fst).prodMk (hChild.comp measurable_snd)).prodMk measurable_const)
  let J(i:Bool):ℝ→ℝ≥0∞:=fun t=>H (renewalSiblingOutput z t i)
  have hJ(i:Bool):Measurable (J i):=hH.comp (renewalSiblingOutput_measurable.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  let K(i b:Bool):ℝ→ℝ≥0∞:=fun t=>∫⁻v,physicalSiblingTest d a b (J b) v
    ∂physicalSiblingStateKernel hd a z.2 i t
  have hK(i b:Bool):Measurable (K i b):=
    ((physicalSiblingTest_measurable d a b (hJ b)).comp measurable_snd :
      Measurable (fun v:ℝ×SpaceTime 1=>physicalSiblingTest d a b (J b) v.2)).lintegral_kernel_prod_right'
  have hF:Measurable F:=(renewalSiblingInput_measurable hf false).comp (measurable_const.prodMk measurable_id)
  have hG:Measurable G:=(renewalSiblingInput_measurable hf true).comp (measurable_const.prodMk measurable_id)
  have he₀:∀t,Q (t,false)=F t*(K false false t+K false true t):=
    fun t=>renewalIsolatedSimpleTest_sibling hd hρ hρ3 hD f H hH z t false
  have he₁:∀t,Q (t,true)=G t*(K true false t+K true true t):=
    fun t=>renewalIsolatedSimpleTest_sibling hd hρ hρ3 hD f H hH z t true
  change (∫⁻v,Q v∂(volume:Measure ℝ).prod (Measure.count:Measure Bool))=
    (∫⁻s,J false s∂L false)+∫⁻s,J true s∂L true
  rw [lintegral_prod_symm' _ hQ,lintegral_count,tsum_fintype,Fintype.sum_bool]
  simp only [he₀,he₁,mul_add]
  have hFF:Measurable (fun t:ℝ=>F t*K false false t):=hF.mul (hK false false)
  have hGF:Measurable (fun t:ℝ=>G t*K true false t):=hG.mul (hK true false)
  rw [lintegral_add_left hFF,lintegral_add_left hGF]
  unfold L
  rw [lintegral_add_measure,lintegral_add_measure]
  rw [physicalSiblingOutput_test hd a z.2 false false hF (hJ false),
    physicalSiblingOutput_test hd a z.2 true false hG (hJ false),
    physicalSiblingOutput_test hd a z.2 false true hF (hJ true),
    physicalSiblingOutput_test hd a z.2 true true hG (hJ true)]
  change _ = (∫⁻t,F t*K false false t)+(∫⁻t,G t*K true false t)+
    ((∫⁻t,F t*K false true t)+∫⁻t,G t*K true true t)
  ac_rfl

/-- The true old-clock×parent section has the full L6 conditional
law. For an arbitrary measurable output test the phase remains
retained; equality is an actual measure equality before taking norms. -/
theorem renewalIsolatedWeighted_density {n k:ℕ}{d:ℝ≥0}(hd:0<d){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (hD:√(d:ℝ)=ρ^k)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hf:Measurable f)
    (hMass:∀b:Bool,∀ᵐz∂renewalSiblingFamilyMeasure n k,
      (∫⁻s,renewalSiblingInput f b (z,s)∂volume)≠⊤):
    Measure.map Prod.fst ((renewalComparisonIsolatedJoint d ρ K hC x₀ w₀).withDensity (f∘Prod.snd))=
      ((renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure (Fin (k+1)→Bool)))).withDensity
        (renewalIsolatedDensity d f):=by
  apply Measure.ext_of_lintegral
  intro H hH
  rw [renewalIsolatedWeighted_simple_test d hρ hρ3 K hC x₀ w₀ f hf H hH,
    lintegral_withDensity_eq_lintegral_mul _ (renewalIsolatedDensity_measurable d hf) hH]
  let μ:=renewalSiblingFamilyMeasure n k
  let F:=renewalSiblingInput f false
  let G:=renewalSiblingInput f true
  have hF:Measurable F:=renewalSiblingInput_measurable hf false
  have hG:Measurable G:=renewalSiblingInput_measurable hf true
  have hQ:Measurable (renewalIsolatedSimpleTest d ρ f H):=renewalIsolatedSimpleTest_measurable d ρ hf hH
  let P:((RenewalSiblingFamily n k×RenewalPhase)×(ℝ×Bool))→ℝ≥0∞:=
    fun z=>renewalIsolatedSimpleTest d ρ f H (((z.1.1.1,z.2.1),actualCantorChild z.1.1.2 z.2.2),z.1.2)
  have hC':Measurable (fun z:(Fin k→Bool)×Bool=>actualCantorChild z.1 z.2):=measurable_of_countable _
  have hP:Measurable P:=hQ.comp (((measurable_fst.fst.fst.prodMk measurable_snd.fst).prodMk
    (hC'.comp (measurable_fst.fst.snd.prodMk measurable_snd.snd))).prodMk measurable_fst.snd)
  change (∫⁻z,renewalIsolatedSimpleTest d ρ f H z∂(((renewalEnvironment n).prod (volume:Measure ℝ)).prod
    (Measure.count:Measure (Fin (k+1)→Bool))).prod renewalClockMeasure)=_
  rw [actualSiblingRecordPhase_lintegral (renewalEnvironment n) renewalClockMeasure k _ hQ]
  let R:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞:=fun v=>renewalIsolatedDensity d f v*H v
  have hR:Measurable R:=(renewalIsolatedDensity_measurable d hf).mul hH
  change _=∫⁻v,R v∂(renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure (Fin (k+1)→Bool)))
  rw [renewalSiblingOutput_lintegral R hR]
  let U:((RenewalSiblingFamily n k×RenewalPhase)×(ℝ×Bool))→ℝ≥0∞:=
    fun z=>R (renewalSiblingOutput z.1 z.2.1 z.2.2)
  have hU:Measurable U:=hR.comp renewalSiblingOutput_measurable
  change (∫⁻z,P z∂(μ.prod renewalClockMeasure).prod ((volume:Measure ℝ).prod Measure.count))=
    ∫⁻z,U z∂(μ.prod renewalClockMeasure).prod ((volume:Measure ℝ).prod Measure.count)
  rw [lintegral_prod _ hP.aemeasurable,lintegral_prod _ hU.aemeasurable]
  let a:RenewalSiblingFamily n k→Spatial 1:=fun w=>actualCantorSiblingCenter ρ w.2
  have hLaw b:=physicalSiblingSplit_family_conditional μ hd a b hF hG (hMass false) (hMass true)
  apply lintegral_congr_ae
  filter_upwards [hLaw false,hLaw true] with z hz₀ hz₁
  let J(i:Bool):ℝ→ℝ≥0∞:=fun s=>H (renewalSiblingOutput z s i)
  have hJ(i:Bool):Measurable (J i):=hH.comp (renewalSiblingOutput_measurable.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  let S(i:Bool):ℝ→ℝ≥0∞:=fun s=>physicalPairFamilyDensity d i F G (z.1,(z.2,s))
  have hS(i:Bool):Measurable (S i):=(physicalPairFamilyDensity_measurable d i hF hG).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hUz:Measurable (fun v:ℝ×Bool=>U (z,v)):=hU.comp (measurable_const.prodMk measurable_id)
  change (∫⁻v,P (z,v)∂(volume:Measure ℝ).prod (Measure.count:Measure Bool))=
    ∫⁻v,U (z,v)∂(volume:Measure ℝ).prod (Measure.count:Measure Bool)
  change (∫⁻v,renewalIsolatedSimpleTest d ρ f H (((z.1.1,v.1),actualCantorChild z.1.2 v.2),z.2)∂
    (volume:Measure ℝ).prod (Measure.count:Measure Bool))=_
  rw [renewalIsolatedSimpleTest_section hd hρ hρ3 hD f hf H hH z]
  change (∫⁻s,J false s∂(physicalSiblingOutput hd (a z.1) z.2 false false (fun s=>F (z.1,s))+
      physicalSiblingOutput hd (a z.1) z.2 true false (fun s=>G (z.1,s))))+
    (∫⁻s,J true s∂(physicalSiblingOutput hd (a z.1) z.2 false true (fun s=>F (z.1,s))+
      physicalSiblingOutput hd (a z.1) z.2 true true (fun s=>G (z.1,s))))=_
  rw [hz₀,hz₁,lintegral_withDensity_eq_lintegral_mul _ (hS false) (hJ false),
    lintegral_withDensity_eq_lintegral_mul _ (hS true) (hJ true),
    lintegral_prod_symm' _ hUz,lintegral_count,tsum_fintype,Fintype.sum_bool]
  have hT(i:Bool): ∀s,U (z,(s,i))=S i s*J i s:=by
    intro s
    change renewalIsolatedDensity d f (renewalSiblingOutput z s i)*J i s=_
    rw [renewalIsolatedDensity_sibling]
  simp only [hT]
  change (∫⁻s,S false s*J false s)+(∫⁻s,S true s*J true s)=
    (∫⁻s,S true s*J true s)+(∫⁻s,S false s*J false s)
  exact add_comm _ _

end Caloric.Actual
