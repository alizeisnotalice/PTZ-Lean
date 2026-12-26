import Directional.SurvivalMass
import Mathlib.MeasureTheory.Constructions.Pi
namespace Directional
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure Phase) := ⟨by simp⟩

/-- One distinct index per internal vertex of a full balanced tree. -/
def NodeIndex : ℕ→Type
  | 0=>Empty
  | n+1=>Option (NodeIndex n ⊕ NodeIndex n)

instance nodeFintype : (n:ℕ)→Fintype (NodeIndex n)
  | 0=>inferInstanceAs (Fintype Empty)
  | n+1=>by
    letI:=nodeFintype n
    exact inferInstanceAs (Fintype (Option (NodeIndex n ⊕ NodeIndex n)))

lemma nodeIndex_card (n:ℕ):Fintype.card (NodeIndex n)=2^n-1:=by
  induction n with
  | zero=>simp [NodeIndex]
  | succ n ih=>
    change Fintype.card (Option (NodeIndex n ⊕ NodeIndex n))=_
    rw [Fintype.card_option,Fintype.card_sum,ih,pow_succ]
    have hp:0<2^n:=by positivity
    omega

abbrev IndexedPhase (n:ℕ) := NodeIndex n→Phase

def indexedHaar (n:ℕ):Measure (IndexedPhase n):=Measure.pi (fun _=>volume)
instance indexedProbability (n:ℕ):IsProbabilityMeasure (indexedHaar n):=by
  unfold indexedHaar
  infer_instance

def flattenPhase : (n:ℕ)→IndexedPhase n→PhaseSpace n
  | 0,_=>()
  | n+1,U=>(U none,flattenPhase n (fun i=>U (some (Sum.inl i))),
    flattenPhase n (fun i=>U (some (Sum.inr i))))

lemma flattenPhase_preserving (n:ℕ):
    MeasurePreserving (flattenPhase n) (indexedHaar n) (phaseMeasure n):=by
  induction n with
  | zero=>
    change MeasurePreserving (fun _ : IndexedPhase 0=>()) (indexedHaar 0) (Measure.dirac ())
    refine ⟨measurable_const,?_⟩
    rw [Measure.map_const,measure_univ,one_smul]
  | succ n ih=>
    let μ:Measure Phase:=volume
    let π:Measure (NodeIndex n→Phase):=indexedHaar n
    let πs:Measure ((NodeIndex n⊕NodeIndex n)→Phase):=Measure.pi (fun _=>μ)
    let Eo:=MeasurableEquiv.piOptionEquivProd (fun _ : Option (NodeIndex n⊕NodeIndex n)=>Phase)
    let Es:=MeasurableEquiv.sumPiEquivProdPi (fun _ : NodeIndex n⊕NodeIndex n=>Phase)
    have h0:MeasurePreserving Eo.symm (πs.prod μ) (indexedHaar (n+1)):=
      ⟨Eo.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _=>μ)⟩
    have h1:MeasurePreserving Eo (indexedHaar (n+1)) (πs.prod μ):=h0.symm
    have h2:MeasurePreserving (Prod.swap : ((NodeIndex n⊕NodeIndex n)→Phase)×Phase→Phase×((NodeIndex n⊕NodeIndex n)→Phase))
        (πs.prod μ) (μ.prod πs):=Measure.measurePreserving_swap
    have h3:MeasurePreserving Es πs (π.prod π):=
      measurePreserving_sumPiEquivProdPi (fun _=>μ)
    have h4:MeasurePreserving (Prod.map id Es) (μ.prod πs) (μ.prod (π.prod π)):=
      (MeasurePreserving.id μ).prod h3
    have h5:MeasurePreserving (Prod.map id (Prod.map (flattenPhase n) (flattenPhase n)))
      (μ.prod (π.prod π)) (μ.prod ((phaseMeasure n).prod (phaseMeasure n))):=
      (MeasurePreserving.id μ).prod (ih.prod ih)
    have H:=h5.comp (h4.comp (h2.comp h1))
    exact H

/-- The same event as the recursive product model, on the actual
finite dimensional torus of phase functions indexed by vertices. -/
def indexedAccessible (n:ℕ) (e x:ℝ):Set (IndexedPhase n):=
    (flattenPhase n) ⁻¹' accessible n e x

lemma indexedAccessible_zero (e x:ℝ):indexedAccessible 0 e x=univ:=rfl

lemma indexedAccessible_succ (n:ℕ) (e x:ℝ):
    indexedAccessible (n+1) e x=
      ({U | U none∈edgeArc e x false} ∩
        ((fun U i=>U (some (Sum.inl i))) ⁻¹' indexedAccessible n e x)) ∪
      ({U | U none∈edgeArc e x true} ∩
        ((fun U i=>U (some (Sum.inr i))) ⁻¹' indexedAccessible n e x)):=by
  ext U
  change ((U none∈edgeArc e x false ∧ flattenPhase n (fun i=>U (some (Sum.inl i)))∈accessible n e x ∧
      (flattenPhase n (fun i=>U (some (Sum.inr i))))∈(univ:Set (PhaseSpace n))) ∨
    (U none∈edgeArc e x true ∧ (flattenPhase n (fun i=>U (some (Sum.inl i))))∈(univ:Set (PhaseSpace n)) ∧
      flattenPhase n (fun i=>U (some (Sum.inr i)))∈accessible n e x)) ↔
    ((U none∈edgeArc e x false ∧ flattenPhase n (fun i=>U (some (Sum.inl i)))∈accessible n e x) ∨
      (U none∈edgeArc e x true ∧ flattenPhase n (fun i=>U (some (Sum.inr i)))∈accessible n e x))
  simp

theorem indexedAccessible_open (n:ℕ) (e x:ℝ):IsOpen (indexedAccessible n e x):=by
  induction n with
  | zero=>rw [indexedAccessible_zero];exact isOpen_univ
  | succ n ih=>
    rw [indexedAccessible_succ]
    have hL:Continuous (fun (U:IndexedPhase (n+1)) (i:NodeIndex n)=>U (some (Sum.inl i))) :=
      continuous_pi (fun _=>continuous_apply _)
    have hR:Continuous (fun (U:IndexedPhase (n+1)) (i:NodeIndex n)=>U (some (Sum.inr i))) :=
      continuous_pi (fun _=>continuous_apply _)
    exact (((edgeArc_open e x false).preimage (continuous_apply none)).inter
      (ih.preimage hL)).union (((edgeArc_open e x true).preimage (continuous_apply none)).inter
      (ih.preimage hR))

theorem indexed_survival_probability (n:ℕ) (e x:ℝ):
    (indexedHaar n).real (indexedAccessible n e x)=survivalProb e x n:=by
  unfold indexedAccessible survivalProb
  simp only [measureReal_def]
  rw [(flattenPhase_preserving n).measure_preimage (accessible_measurable n e x).nullMeasurableSet]

end
end Directional
