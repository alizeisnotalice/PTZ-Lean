import Directional.CircularTube
namespace Directional
open Set MeasureTheory Bornology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (μ:Measure V) [μ.IsAddHaarMeasure]

def tubeUnion (S:Finset (ActualTube V)) (A:ℝ):Set V :=
  ⋃ P∈S,P.set A

lemma tubeUnion_measurable (S:Finset (ActualTube V)) (A:ℝ):MeasurableSet (tubeUnion S A):=by
  classical
  unfold tubeUnion
  exact MeasurableSet.biUnion S.countable_toSet (fun P _=>
    (circularTube_closed P.center P.displacement P.radius A).measurableSet)

lemma tubeUnion_bounded (S:Finset (ActualTube V)) (A:ℝ):IsBounded (tubeUnion S A):=
  (isBounded_biUnion_finset S).mpr (fun P _=>circularTube_bounded P.center P.displacement P.radius A)

lemma actualTube_positive {P:ActualTube V} {δ:ℝ} (hP:P.admissible δ):
    0<μ.real (P.set 1):=by
  have hv:P.displacement≠0:=by intro h; have H:=hP.1;rw [h,norm_zero] at H;norm_num at H
  have hcore: (strictTube P.center P.displacement P.radius 1).Nonempty:=by
    refine ⟨P.center,?_⟩
    have H:=extended_segment_strict (c:=P.center) hv hP.2.1 (show |(0:ℝ)|<1/2 by norm_num)
    simpa using H
  have hμp:0<μ (strictTube P.center P.displacement P.radius 1):=
    (strictTube_open _ _ _ _).measure_pos μ hcore
  have hμP:0<μ (P.set 1):=hμp.trans_le (measure_mono (strictTube_subset _ _ _ _))
  exact ENNReal.toReal_pos hμP.ne' ((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne

lemma tubeUnion_positive {S:Finset (ActualTube V)} {δ:ℝ} (hne:S.Nonempty)
    (hS:∀ P∈S,P.admissible δ):0<μ.real (tubeUnion S 1):=by
  obtain ⟨P,hP⟩:=hne
  exact (actualTube_positive μ (hS P hP)).trans_le (measureReal_mono
    (show P.set 1⊆tubeUnion S 1 from fun _ hx=>mem_iUnion.mpr ⟨P,mem_iUnion.mpr ⟨hP,hx⟩⟩)
    ((tubeUnion_bounded S 1).measure_lt_top (μ:=μ)).ne)

lemma compact_fraction {F:Set V} (hF:IsOpen F) (hFb:IsBounded F) (hFp:0<μ.real F)
    {γ:ℝ} (hγ:0<γ) (hγ1:γ<1):
    ∃ K:Set V,K⊆F ∧ IsCompact K ∧ (1-γ)*μ.real F<μ.real K:=by
  have hFfin:(μ F)≠⊤:=(hFb.measure_lt_top (μ:=μ)).ne
  have hpos:0<(1-γ)*μ.real F:=mul_pos (by linarith) hFp
  have hlt:(1-γ)*μ.real F<μ.real F:=by nlinarith
  have hr:ENNReal.ofReal ((1-γ)*μ.real F)<μ F:=by
    rw [←ENNReal.ofReal_toReal hFfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hFp).mpr hlt
  obtain ⟨K,hKF,hK,hrK⟩:=hF.measurableSet.exists_lt_isCompact_of_ne_top hFfin hr
  refine ⟨K,hKF,hK,?_⟩
  have H:=ENNReal.toReal_lt_toReal (ENNReal.ofReal_ne_top) (hK.measure_lt_top (μ:=μ)).ne |>.mpr hrK
  rw [ENNReal.toReal_ofReal hpos.le] at H
  exact H

/-- Actual finite circular-cylinder thickening, after transportation to
the original metric and common dilation to lengths at least one.
The supplied segment axes are the only directions used. -/
theorem actual_finite_thickening {I:Type*} (v:I→V) (hv:∀ i,1≤‖v i‖)
    {E F:Set V} (hE:IsOpen E) (hF:IsOpen F) (hEb:IsBounded E) (hFb:IsBounded F)
    (hEp:0<μ.real E) (hFp:0<μ.real F) {A δ γ:ℝ} (hA:1≤A) (hδ:0<δ)
    (hγ:0<γ) (hγ1:γ<1)
    (hseg:∀ z∈F,∃ i c,centeredSegment c (v i)⊆E ∧ ∃ t:ℝ,|t|<A/2 ∧ z=c+t•v i):
    ∃ S:Finset (ActualTube V), S.Nonempty ∧
      (∀ P∈S,P.admissible δ ∧ ∃ i,P.displacement=v i) ∧
      0<μ.real (tubeUnion S 1) ∧
      (1-γ)*(μ.real F/μ.real E)≤μ.real (tubeUnion S A)/μ.real (tubeUnion S 1):=by
  classical
  obtain ⟨K,hKF,hK,hKvol⟩:=compact_fraction μ hF hFb hFp hγ hγ1
  have hKpos:0<μ.real K:=(mul_pos (by linarith) hFp).trans hKvol
  have hKne:K.Nonempty:=by by_contra! h;rw [h] at hKpos;simp at hKpos
  have hchoice:∀ z:K,∃ P:ActualTube V,P.admissible δ ∧
      (∃ i,P.displacement=v i) ∧ P.set 1⊆E ∧ z.val∈strictTube P.center P.displacement P.radius A:=by
    intro z
    obtain ⟨i,c,hI,t,ht,heq⟩:=hseg z.val (hKF z.property)
    obtain ⟨P,hc,hvP,hAdm,hPE⟩:=tube_exists_thickening hE hI (hv i) hδ
    have hvne:v i≠0:=by intro h;have H:=hv i;rw [h,norm_zero] at H;norm_num at H
    refine ⟨P,hAdm,⟨i,hvP⟩,hPE,?_⟩
    rw [hc,hvP,heq]
    exact extended_segment_strict hvne hAdm.2.1 ht
  choose tube htAdm htAxis htIn htStrict using hchoice
  let U:K→Set V:=fun z=>strictTube (tube z).center (tube z).displacement (tube z).radius A
  have hU:∀ z,IsOpen (U z):=fun _=>strictTube_open _ _ _ _
  have hcover:K⊆⋃ z:K,U z:=fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,htStrict ⟨z,hz⟩⟩
  obtain ⟨T,hT⟩:=hK.elim_finite_subcover U hU hcover
  let S:=T.image tube
  have hS:∀ P∈S,P.admissible δ ∧ ∃ i,P.displacement=v i:=by
    intro P hP
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hP
    exact ⟨htAdm z,htAxis z⟩
  have hSE:tubeUnion S 1⊆E:=by
    intro x hx
    obtain ⟨P,hP,hxP⟩:=mem_iUnion.mp hx |>.imp (fun _ H=>mem_iUnion.mp H)
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hP
    exact htIn z hxP
  have hSK:K⊆tubeUnion S A:=by
    intro x hx
    obtain ⟨z,hz,hxz⟩:=mem_iUnion.mp (hT hx) |>.imp (fun _ H=>mem_iUnion.mp H)
    exact mem_iUnion.mpr ⟨tube z,mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩,
      strictTube_subset _ _ _ _ hxz⟩⟩
  have hne:S.Nonempty:=by
    obtain ⟨x,hx⟩:=hKne
    obtain ⟨P,hP,_⟩:=mem_iUnion.mp (hSK hx) |>.imp (fun _ H=>mem_iUnion.mp H)
    exact ⟨P,hP⟩
  have hSpos:=tubeUnion_positive μ hne (fun P hP=>(hS P hP).1)
  have hEbound:μ.real (tubeUnion S 1)≤μ.real E:=measureReal_mono hSE (hEb.measure_lt_top (μ:=μ)).ne
  have hFbound:μ.real K≤μ.real (tubeUnion S A):=measureReal_mono hSK ((tubeUnion_bounded S A).measure_lt_top (μ:=μ)).ne
  refine ⟨S,hne,hS,hSpos,?_⟩
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ hEp hSpos).mpr
  calc
    _≤((1-γ)*μ.real F)*μ.real E:=mul_le_mul_of_nonneg_left hEbound (mul_nonneg (by linarith) hFp.le)
    _≤μ.real (tubeUnion S A)*μ.real E:=mul_le_mul_of_nonneg_right (hKvol.le.trans hFbound) hEp.le

end
end Directional
