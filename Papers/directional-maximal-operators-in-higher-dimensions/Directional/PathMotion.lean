import Directional.WindowGain
import Directional.Countability
namespace Directional
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] Real.fact_zero_lt_one

def LeafIndex : ℕ→Type
  | 0=>Unit
  | n+1=>Bool×LeafIndex n

instance leafFintype : (n:ℕ)→Fintype (LeafIndex n)
  | 0=>inferInstanceAs (Fintype Unit)
  | n+1=>by
    letI:=leafFintype n
    exact inferInstanceAs (Fintype (Bool×LeafIndex n))

lemma leafIndex_card (n:ℕ):Fintype.card (LeafIndex n)=2^n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change Fintype.card (Bool×LeafIndex n)=_
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ,mul_comm]

def bitValue (b:Bool):ℝ:=if b then 1 else 0

def childMap {n:ℕ} {X:Type*} (U:NodeIndex (n+1)→X) (b:Bool):NodeIndex n→X :=
  fun i=>U (some (if b then Sum.inr i else Sum.inl i))

def pathAccessible : (n:ℕ)→ℝ→ℝ→IndexedPhase n→LeafIndex n→Prop
  | 0,_,_,_,_=>True
  | n+1,e,x,U,s=>U none∈edgeArc e x s.1 ∧ pathAccessible n e x (childMap U s.1) s.2

theorem actual_path_exists (n:ℕ) (e x:ℝ) (U:IndexedPhase n):
    U∈indexedAccessible n e x ↔ ∃ s:LeafIndex n,pathAccessible n e x U s:=by
  induction n with
  | zero=>rw [indexedAccessible_zero];exact ⟨fun _=>⟨(),trivial⟩,fun _=>mem_univ _⟩
  | succ n ih=>
    rw [indexedAccessible_succ]
    constructor
    · rintro (⟨hA,hC⟩|⟨hB,hD⟩)
      · obtain ⟨s,hs⟩:=(ih _).mp hC
        exact ⟨(false,s),hA,hs⟩
      · obtain ⟨s,hs⟩:=(ih _).mp hD
        exact ⟨(true,s),hB,hs⟩
    · rintro ⟨⟨b,s⟩,h⟩
      cases b
      · exact Or.inl ⟨h.1,(ih _).mpr ⟨s,h.2⟩⟩
      · exact Or.inr ⟨h.1,(ih _).mpr ⟨s,h.2⟩⟩

def pathSpeed : (n:ℕ)→ℝ→(NodeIndex n→ℝ)→LeafIndex n→Prop
  | 0,_,_,_=>True
  | n+1,e,f,s=>|f none-bitValue s.1|≤e ∧ pathSpeed n e (childMap f s.1) s.2

def phaseSpeed {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (w:Fin d→ℝ) : I→ℝ :=
    fun v=>a v+∑ j,ξ v j*w j

lemma edgeArc_residual (e x:ℝ) (b:Bool) (U:Phase):
    U∈edgeArc e x b↔
    U-((bitValue b*x:ℝ):Phase)∈phaseArc (bitValue b/2+e) (bitValue b/2+1/2-e):=by
  cases b <;> simp [edgeArc,bitValue,AddCircle.coe_zero] <;> norm_num

lemma phaseArc_margin {e i δ:ℝ} (hδ:|δ|≤e) {u:Phase}
    (hu:u∈phaseArc (i+e) (i+1/2-e)):
    u+(δ:Phase)∈phaseArc i (i+1/2):=by
  obtain ⟨r,hr,rfl⟩:=hu
  have h := abs_le.mp hδ
  exact ⟨r+δ,⟨by linarith [hr.1],by linarith [hr.2]⟩,AddCircle.coe_add (1:ℝ) r δ⟩

lemma actual_edge_motion {d:ℕ} {I:Type*} [Fintype I]
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (w y:Fin d→ℝ) (v:I) (b:Bool)
    {e x x':ℝ} (he:0≤e) (hx:|x'-x|≤1)
    (hs:|phaseSpeed a ξ w v-bitValue b|≤e)
    (hu:phaseLinearMap a ξ x y v∈edgeArc e x b):
    phaseLinearMap a ξ x' (y+(x'-x)•w) v∈edgeArc 0 x' b:=by
  rw [edgeArc_residual] at hu ⊢
  let δ:ℝ:=(x'-x)*(phaseSpeed a ξ w v-bitValue b)
  have hd:|δ|≤e:=by
    unfold δ
    rw [abs_mul]
    exact (mul_le_mul hx hs (abs_nonneg _) (by norm_num)).trans_eq (one_mul e)
  have hmove:
      phaseLinearMap a ξ x' (y+(x'-x)•w) v-((bitValue b*x':ℝ):Phase)=
      (phaseLinearMap a ξ x y v-((bitValue b*x:ℝ):Phase))+(δ:Phase):=by
    unfold phaseLinearMap δ phaseSpeed
    rw [←AddCircle.coe_sub,←AddCircle.coe_sub,←AddCircle.coe_add]
    congr 1
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    have H:(∑ j,ξ v j*((x'-x)*w j))=(x'-x)*∑ j,ξ v j*w j:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [H]
    ring
  rw [hmove]
  simpa only [add_zero,sub_zero] using phaseArc_margin (i:=bitValue b/2) hd hu

theorem actual_path_motion {d:ℕ} (n:ℕ)
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (w y:Fin d→ℝ)
    (s:LeafIndex n) {e x x':ℝ} (he:0≤e) (hx:|x'-x|≤1)
    (hs:pathSpeed n e (phaseSpeed a ξ w) s)
    (hp:pathAccessible n e x (phaseLinearMap a ξ x y) s):
    pathAccessible n 0 x' (phaseLinearMap a ξ x' (y+(x'-x)•w)) s:=by
  induction n with
  | zero=>trivial
  | succ n ih=>
    obtain ⟨b,s⟩:=s
    refine ⟨actual_edge_motion a ξ w y none b he hx hs.1 hp.1,?_⟩
    exact ih (childMap a b) (childMap ξ b) s hs.2 hp.2

end
end Directional
