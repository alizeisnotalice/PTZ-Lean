import R256.ActualBinaryScale
import R256.ActualGoodLambdaMoment

/-! First-crossing good-lambda on a genuine finite binary prefix tree.
The only probabilistic ingredient is the proved capped-energy subtree
estimate, not a continuous stopping-time embedding or DDS. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem binaryProbability_first_crossing (P E:List Bool→Prop) {e:ℝ}
    (he:0≤e)
    (hEnd:∀ a,E a→P a)
    (hPersist:∀ a b,P a→P (a++b))
    (hLocal:∀ a (b:Bool) m,¬P a→P (a++[b])→
      binaryProbability m (fun p=>E ((a++[b])++p))≤e)
    (n:ℕ) (w:List Bool) (hw:¬P w) :
    binaryProbability n (fun p=>E (w++p))≤e*binaryProbability n (fun p=>P (w++p)) := by
  induction n generalizing w with
  |zero =>
    have hE : ¬E w := fun h=>hw (hEnd _ h)
    simp [binaryProbability,binaryAverage,hw,hE]
  |succ n ih =>
    rw [binaryProbability_succ,binaryProbability_succ]
    have H (b:Bool) : binaryProbability n (fun p=>E (w++b::p))≤
        e*binaryProbability n (fun p=>P (w++b::p)) := by
      have hEq : ∀ p : List Bool,w++b::p=(w++[b])++p := by simp [List.append_assoc]
      by_cases hp:P (w++[b])
      · have h1 : binaryProbability n (fun p=>P (w++b::p))=1 := by
          rw [binaryProbability_congr n _ (fun _=>True)
            (fun p _=>iff_true_intro (hEq p ▸ hPersist _ p hp))]
          simp [binaryProbability_const]
        rw [h1,mul_one]
        have h2 : binaryProbability n (fun p=>E (w++b::p))=
            binaryProbability n (fun p=>E ((w++[b])++p)) :=
          binaryProbability_congr n _ _ (fun p hp=>by rw [hEq p])
        rw [h2]
        exact hLocal w b n hw hp
      · have h := ih (w++[b]) hp
        simpa only [List.append_assoc,List.singleton_append] using h
    calc
      _≤(e*binaryProbability n (fun p=>P (w++false::p))+
        e*binaryProbability n (fun p=>P (w++true::p)))/2 := by linarith [H false,H true]
      _=_ := by ring

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem binaryVariation_crossing_local (v:List Bool→H) (w a:List Bool) (b:Bool)
    {ell δ:ℝ} (hell:0<ell) (hδ:0<δ) (hδ2:δ≤1/2)
    (hn:¬ENNReal.ofReal ell<binaryVariation v w a)
    (m:ℕ) :
    binaryProbability m (fun p=>binaryEnergy v w ((a++[b])++p)≤(δ*ell)^2 ∧
      ENNReal.ofReal (2*ell)<binaryVariation v w ((a++[b])++p))≤4*binaryWindowD*δ^2 := by
  let z:=(a++[b])
  let B:=(δ*ell)^2
  have hB : 0<B := by dsimp [B]; positivity
  have hsub : ∀ p:List Bool,binaryEnergy v w (z++p)≤B ∧
      ENNReal.ofReal (2*ell)<binaryVariation v w (z++p) →
      binaryEnergy v (w++z) p≤B ∧ ENNReal.ofReal (ell/2)<binaryVariation v (w++z) p := by
    intro p hp
    have he := hp.1
    rw [binaryEnergy_append] at he
    have htail : binaryEnergy v (w++z) p≤B := by linarith [binaryEnergy_nonneg v w z]
    have hpre : binaryEnergy v w z≤B := by linarith [binaryEnergy_nonneg v (w++z) p]
    have hstep : ‖v (w++a)‖^2≤B := by
      dsimp [z] at hpre
      rw [binaryEnergy_append] at hpre
      simp only [binaryEnergy,add_zero] at hpre
      linarith [binaryEnergy_nonneg v w a]
    have hj : ‖v (w++a)‖≤δ*ell := by
      rw [←Real.sqrt_sq (norm_nonneg _),←Real.sqrt_sq (by positivity : 0≤δ*ell)]
      exact Real.sqrt_le_sqrt hstep
    have hVz : binaryVariation v w z≤ENNReal.ofReal ell+ENNReal.ofReal (δ*ell) :=
      (binaryVariation_append_le v w a [b]).trans (add_le_add (le_of_not_gt hn)
        ((binaryVariation_single_le v (w++a) b).trans (ENNReal.ofReal_le_ofReal hj)))
    refine ⟨htail,?_⟩
    by_contra! ht
    have H := (binaryVariation_append_le v w z p).trans (add_le_add hVz ht)
    rw [←ENNReal.ofReal_add hell.le (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)] at H
    have H' := H.trans (ENNReal.ofReal_le_ofReal (show ell+δ*ell+ell/2≤2*ell by nlinarith [mul_le_mul_of_nonneg_right hδ2 hell.le]))
    exact (not_lt_of_ge H') hp.2
  apply (binaryProbability_mono m _ _ (fun p hp h=>hsub p h)).trans
  have H := actual_binary_energy_variation_tail m v (w++z) (B:=B) (r:=ell/2) hB (by positivity)
  convert H using 1
  dsimp [B]
  field_simp [hell.ne'] <;> ring

theorem actual_binary_goodLambda_probability (n:ℕ) (v:List Bool→H) (w:List Bool)
    {ell δ:ℝ} (hell:0<ell) (hδ:0<δ) (hδ2:δ≤1/2) :
    binaryProbability n (fun p=>binaryEnergy v w p≤(δ*ell)^2 ∧
        ENNReal.ofReal (2*ell)<binaryVariation v w p)≤
      (4*binaryWindowD*δ^2)*binaryProbability n (fun p=>ENNReal.ofReal ell<binaryVariation v w p) := by
  have hD:=binaryWindowD_nonneg
  let P:=fun p:List Bool=>ENNReal.ofReal ell<binaryVariation v w p
  let E:=fun p:List Bool=>binaryEnergy v w p≤(δ*ell)^2 ∧ ENNReal.ofReal (2*ell)<binaryVariation v w p
  have h := binaryProbability_first_crossing P E (e:=4*binaryWindowD*δ^2)
    (by positivity) (fun p hp=>(ENNReal.ofReal_le_ofReal (by linarith : ell≤2*ell)).trans_lt hp.2)
    (fun a b h=>h.trans_le (binaryVariation_prefix_mono v w a b))
    (fun a b m hn hp=>binaryVariation_crossing_local v w a b hell hδ hδ2 hn m)
    n [] (by simp [P,binaryVariation_empty])
  simpa only [List.nil_append,P,E] using h

theorem actual_binary_goodLambda_distribution (n:ℕ) (v:List Bool→H) (w:List Bool)
    {ell δ:ℝ} (hell:0<ell) (hδ:0<δ) (hδ2:δ≤1/2) :
    binaryLeafMeasure n {p|2*ell<(binaryVariation v w p.val).toReal}≤
      binaryLeafMeasure n {p|δ*ell<Real.sqrt (binaryEnergy v w p.val)}+
        ENNReal.ofReal (4*binaryWindowD*δ^2)*
          binaryLeafMeasure n {p|ell≤(binaryVariation v w p.val).toReal} := by
  have hD:=binaryWindowD_nonneg
  let E:= {p:BinaryLeaf n|2*ell<(binaryVariation v w p.val).toReal}
  let A:= {p:BinaryLeaf n|δ*ell<Real.sqrt (binaryEnergy v w p.val)}
  let B:= {p:BinaryLeaf n|binaryEnergy v w p.val≤(δ*ell)^2 ∧
        ENNReal.ofReal (2*ell)<binaryVariation v w p.val}
  let V:= {p:BinaryLeaf n|ell≤(binaryVariation v w p.val).toReal}
  let V':= {p:BinaryLeaf n|ENNReal.ofReal ell<binaryVariation v w p.val}
  have hinc : E⊆A∪B := by
    intro p hp
    by_cases ha:p∈A
    · exact Or.inl ha
    · apply Or.inr
      have hA : Real.sqrt (binaryEnergy v w p.val)≤δ*ell := le_of_not_gt ha
      refine ⟨?_,?_⟩
      · have H:=mul_self_le_mul_self (Real.sqrt_nonneg (binaryEnergy v w p.val)) hA
        rw [←pow_two,←pow_two,Real.sq_sqrt (binaryEnergy_nonneg v w p.val)] at H
        exact H
      · rw [←ENNReal.ofReal_toReal (binaryVariation_lt_top v w p.val).ne]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0≤2*ell)).mpr hp
  have hV : V'⊆V := by
    intro p hp
    change ENNReal.ofReal ell<binaryVariation v w p.val at hp
    rw [←ENNReal.ofReal_toReal (binaryVariation_lt_top v w p.val).ne] at hp
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hell.le).mp hp).le
  have hb :
      binaryLeafMeasure n B≤ENNReal.ofReal (4*binaryWindowD*δ^2)*binaryLeafMeasure n V' := by
    dsimp [B,V']
    rw [binaryLeafMeasure_event n (fun p=>binaryEnergy v w p≤(δ*ell)^2 ∧
      ENNReal.ofReal (2*ell)<binaryVariation v w p),
      binaryLeafMeasure_event n (fun p=>ENNReal.ofReal ell<binaryVariation v w p),
      ←ENNReal.ofReal_mul (by positivity : 0≤4*binaryWindowD*δ^2)]
    exact ENNReal.ofReal_le_ofReal (actual_binary_goodLambda_probability n v w hell hδ hδ2)
  change binaryLeafMeasure n E≤binaryLeafMeasure n A+ENNReal.ofReal (4*binaryWindowD*δ^2)*binaryLeafMeasure n V
  exact ((measure_mono hinc).trans (measure_union_le _ _)).trans
    (add_le_add_left (hb.trans (mul_le_mul_left' (measure_mono hV) _)) _)

end
end R256.Actual
