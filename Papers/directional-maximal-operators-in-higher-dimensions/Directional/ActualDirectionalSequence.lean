import Directional.ActualCoordinateStrong
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

def AllLineEnergy (S:Set (EVec d))(p:ℝ)(B:ℝ≥0∞):Prop:=
  ∀ f:EVec d→ℝ≥0∞,Measurable f→(∫⁻ x,lineMax S f x^p)≤B*(∫⁻ x,f x^p)

theorem allLineEnergy_of_strong (S:Set (EVec d)){p C:ℝ}(hp:1<p)(hC:1≤C)
    (h:StrongEnergy (lineMax S) volume p C):
    AllLineEnergy S p (ENNReal.ofReal (C^p)):=by
  intro f hf
  by_cases ht:(∫⁻ x,f x^p)=⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne']
    exact le_top
  exact (h f hf.aemeasurable ht).2

/-- Crude actual finite-family strong energy, giving a finite initial
norm for the nonlinear bootstrap, independent of any localization. -/
theorem actual_finite_line_energy (S:Finset (EVec d)){p:ℝ}(hp:1<p):
    AllLineEnergy (↑S:Set (EVec d)) p ((S.card:ℝ≥0∞)*ENNReal.ofReal ((realStrongC p)^p)):=by
  classical
  intro f hf
  let F:↑S→(EVec d→ℝ≥0∞)→EVec d→ℝ≥0∞:=fun u=>lineMax {u.val}
  let g:↑S→EVec d→ℝ≥0∞:=fun _=>f
  have hEq:lineMax (↑S:Set (EVec d)) f=seqSup F g:=by
    funext x
    exact lineMax_as_singletons _ _ _
  have h:=seqSup_energy_sum volume F (fun i=>lineMax_measurable_data (countable_singleton _))
    g (fun _=>hf) (by linarith:0<p) (ENNReal.ofReal ((realStrongC p)^p))
    (fun i=>kernelAxisStrong hp i.val hf)
  rw [hEq]
  refine h.trans_eq ?_
  simp only [g,Finset.sum_const,Fintype.card_coe,nsmul_eq_mul,lintegral_const_mul _ (hf.pow_const p)]
  simp only [Finset.card_univ,Fintype.card_coe]
  ac_rfl

def augmentedLine (S:Set (EVec d)) (f:EVec d→ℝ≥0∞)(x:EVec d):ℝ≥0∞:=
  lineMax S f x+coordinateStrong d f x

lemma augmentedLine_measurable (S:Set (EVec d))(hS:S.Countable):PositiveMeasurable (augmentedLine S):=
  fun hf=>(actual_lineMax_countable_measurable S hS hf).add (coordinateStrong_measurable d hf)
lemma augmentedLine_multiplicative (S:Set (EVec d)):PositiveMultiplicative (augmentedLine S):=
  PositiveMultiplicative.add (lineMax_multiplicative S) (coordinateStrong_multiplicative d)
lemma augmentedLine_monoAxes {S T:Set (EVec d)}(hST:S⊆T)(f:EVec d→ℝ≥0∞)(x:EVec d):
    augmentedLine S f x≤augmentedLine T f x:=add_le_add_right (lineMax_mono hST f x) _

def augmentedEnergyC (d:ℕ)(p:ℝ)(B:ℝ≥0∞):ℝ≥0∞:=(2:ℝ≥0∞)^p*(B+coordinateEnergyC d p)

lemma ennreal_add_rpow_upper (x y:ℝ≥0∞){p:ℝ}(hp:0≤p):
    (x+y)^p≤(2:ℝ≥0∞)^p*(x^p+y^p):=by
  rcases le_total x y with h|h
  · calc
      _≤(y+y)^p:=ENNReal.rpow_le_rpow (add_le_add_right h _) hp
      _=(2:ℝ≥0∞)^p*y^p:=by rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ hp]
      _≤_:=mul_le_mul_left' le_add_self _
  · calc
      _≤(x+x)^p:=ENNReal.rpow_le_rpow (add_le_add_left h _) hp
      _=(2:ℝ≥0∞)^p*x^p:=by rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ hp]
      _≤_:=mul_le_mul_left' le_self_add _

lemma augmentedLine_energy (S:Set (EVec d))(hS:S.Countable){p:ℝ}(hp:1<p)
    {B:ℝ≥0∞}(hB:AllLineEnergy S p B)(f:EVec d→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ x,augmentedLine S f x^p)≤augmentedEnergyC d p B*(∫⁻ x,f x^p):=by
  have h1:=hB f hf
  have h2:=coordinateStrong_energy d hp f hf
  have hM:Measurable (fun x=>lineMax S f x^p):=(actual_lineMax_countable_measurable S hS hf).pow_const _
  have hG:Measurable (fun x=>coordinateStrong d f x^p):=(coordinateStrong_measurable d hf).pow_const _
  have H:∀ x,augmentedLine S f x^p≤(2:ℝ≥0∞)^p*(lineMax S f x^p+coordinateStrong d f x^p):=
    fun x=>ennreal_add_rpow_upper _ _ (by linarith)
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const_mul _ (hM.add hG),lintegral_add_left hM]
  exact (mul_le_mul_left' (add_le_add h1 h2) _).trans_eq (by unfold augmentedEnergyC;rw [←add_mul,←mul_assoc])

def directionalSequenceFactor (d:ℕ)(p:ℝ)(A B:ℝ≥0∞):ℝ≥0∞:=
  if 2≤p then augmentedEnergyC d p B else (augmentedEnergyC d p B)^(p/2)*(augmentedEnergyC d p A)^(1-p/2)

/-- Actual source nonlinear sequence interpolation for every finite
index collection: each retained slice shares the same coordinate kernel
maximal operator and is dominated by the full finite directional family. -/
theorem actual_directional_sequence_bound {I:Type*}[Fintype I]
    (S:Set (EVec d))(hS:S.Countable)(sl:I→Set (EVec d))(hsl:∀ i,sl i⊆S)
    {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:AllLineEnergy S p A)(hB:∀ i,AllLineEnergy (sl i) p B)
    (g:I→EVec d→ℝ≥0∞)(hg:∀ i,Measurable (g i))(hgFin:∀ i x,g i x≠⊤):
    (∫⁻ x,(seqSup (fun i=>augmentedLine (sl i)) g x)^p) ≤ directionalSequenceFactor d p A B*(∫⁻ x,(seqSquare g x)^p):=by
  classical
  let T:=fun i=>augmentedLine (sl i)
  let U:=augmentedLine S
  have hc:∀ i,(sl i).Countable:=fun i=>hS.mono (hsl i)
  have hm:∀ i,PositiveMeasurable (T i):=fun i=>augmentedLine_measurable _ (hc i)
  have hmU:PositiveMeasurable U:=augmentedLine_measurable _ hS
  have hM:∀ i,PositiveMultiplicative (T i):=fun i=>augmentedLine_multiplicative _
  have hDom:∀ i f x,T i f x≤U f x:=fun i f x=>augmentedLine_monoAxes (hsl i) f x
  have hAE:∀ f:EVec d→ℝ≥0∞,Measurable f→(∫⁻ x,U f x^p)≤augmentedEnergyC d p A*(∫⁻ x,f x^p):=
    fun f hf=>augmentedLine_energy S hS hp hA f hf
  have hBE:∀ i (f:EVec d→ℝ≥0∞),Measurable f→(∫⁻ x,T i f x^p)≤augmentedEnergyC d p B*(∫⁻ x,f x^p):=
    fun i f hf=>augmentedLine_energy _ (hc i) hp (hB i) f hf
  unfold directionalSequenceFactor
  split_ifs with h2
  · have H:=seqSup_energy_sum volume T hm g hg (by linarith:0<p) (augmentedEnergyC d p B) (fun i=>hBE i _ (hg i))
    exact H.trans (mul_le_mul_left' (lintegral_mono (seqSquare_dominates_lp h2)) _)
  · exact positive_sequence_interpolation volume T U hm hmU hM hDom g hg hgFin hp (lt_of_not_ge h2)
      (augmentedEnergyC d p A) (augmentedEnergyC d p B) hAE hBE
end
end Directional
