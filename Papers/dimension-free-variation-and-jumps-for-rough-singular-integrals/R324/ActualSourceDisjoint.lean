import R324.ActualL2SourceNorm
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {E:Type*}[NormedAddCommGroup E]

/-- Exactly the source's nonempty lists 0<s₁<t₁≤...≤sₘ<tₘ,
with m=k+1. -/
structure SourceDisjointRadii (k:ℕ) where
  s:Time k→ℝ
  t:Time k→ℝ
  pos:∀i,0<s i
  within:∀i,s i<t i
  separated:∀i j,i<j→t i≤s j

def sourceDisjointVariationSq (a:ℝ→E)(q:ℝ):ℝ≥0∞:=
  ⨆k:ℕ,⨆R:SourceDisjointRadii k,(∑i:Time k,ENNReal.ofReal (‖a (R.t i)-a (R.s i)‖^q))^(2/q)
def sourceDisjointJumpCount (a:ℝ→E)(lam:ℝ):ℝ≥0∞:=
  ⨆k:ℕ,⨆R:SourceDisjointRadii k,if ∀i:Time k,lam<‖a (R.t i)-a (R.s i)‖ then (k+1:ℝ≥0∞) else 0

def radiiSlot {k:ℕ}(i:Time (2*k+1)):Time k:=⟨i.val/2,by have h:=i.isLt;omega⟩
def sourceRadiiSample {k:ℕ}(R:SourceDisjointRadii k)(i:Time (2*k+1)):ℝ:=
  if i.val%2=0 then R.s (radiiSlot i) else R.t (radiiSlot i)
def sourceRadiiPair {k:ℕ}(i:Time k):Interval (2*k+1):=
  (⟨2*i.val,by have h:=i.isLt;omega⟩,⟨2*i.val+1,by have h:=i.isLt;omega⟩)
lemma sourceRadiiSample_left {k:ℕ}(R:SourceDisjointRadii k)(i:Time k):
    sourceRadiiSample R (sourceRadiiPair i).1=R.s i:=by
  have he:radiiSlot (sourceRadiiPair i).1=i:=Fin.ext (by change (2*i.val)/2=i.val;omega)
  have hh:((sourceRadiiPair i).1.val)%2=0:=by change (2*i.val)%2=0;omega
  rw [sourceRadiiSample,if_pos hh,he]
lemma sourceRadiiSample_right {k:ℕ}(R:SourceDisjointRadii k)(i:Time k):
    sourceRadiiSample R (sourceRadiiPair i).2=R.t i:=by
  have he:radiiSlot (sourceRadiiPair i).2=i:=Fin.ext (by change (2*i.val+1)/2=i.val;omega)
  have hh:((sourceRadiiPair i).2.val)%2≠0:=by change (2*i.val+1)%2≠0;omega
  rw [sourceRadiiSample,if_neg hh,he]
lemma sourceRadiiSample_monotone {k:ℕ}(R:SourceDisjointRadii k):Monotone (sourceRadiiSample R):=by
  intro i j hij
  have hV:i.val≤j.val:=hij
  have hS:radiiSlot i≤radiiSlot j:=by change i.val/2≤j.val/2;omega
  rcases lt_or_eq_of_le hS with hlt|heq
  · have hSep:=R.separated _ _ hlt
    unfold sourceRadiiSample
    split_ifs <;> linarith [R.within (radiiSlot i),R.within (radiiSlot j)]
  · unfold sourceRadiiSample
    rw [heq]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (R.within _).le
    · exfalso
      have hE:i.val/2=j.val/2:=congrArg Fin.val heq
      omega
    · exact le_rfl
lemma sourceRadiiSample_pos {k:ℕ}(R:SourceDisjointRadii k)(i:Time (2*k+1)):0<sourceRadiiSample R i:=by
  unfold sourceRadiiSample
  split_ifs
  · exact R.pos _
  · exact (R.pos _).trans (R.within _)
lemma sourceRadiiPair_injective (k:ℕ):Function.Injective (@sourceRadiiPair k):=by
  intro i j he
  have hh:=congrArg (fun p:Interval (2*k+1)=>p.1.val) he
  change 2*i.val=2*j.val at hh
  apply Fin.ext
  omega
lemma sourceRadiiPair_disjoint (k:ℕ):DisjointFamily (Finset.univ.image (@sourceRadiiPair k)):=by
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    change 2*i.val<2*i.val+1
    omega
  · intro p hp q hq hne
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
    have hn:i≠j:=fun hh=>hne (congrArg (@sourceRadiiPair k) hh)
    have hV:i.val≠j.val:=fun hh=>hn (Fin.ext hh)
    change 2*i.val+1≤2*j.val∨2*j.val+1≤2*i.val
    omega

theorem sourceDisjointVariationSq_le_allPositive (a:ℝ→E){q:ℝ}(hq:0<q):
    sourceDisjointVariationSq a q≤allPositiveVariationSq a q:=by
  unfold sourceDisjointVariationSq
  apply iSup_le
  intro k
  apply iSup_le
  intro R
  let r:PositiveSample (2*k+1):=⟨sourceRadiiSample R,sourceRadiiSample_monotone R,sourceRadiiSample_pos R⟩
  have h:=finiteVariationPower_ge (a:=fun i=>a (r.val i)) (r:=q) (sourceRadiiPair_disjoint k)
  rw [Finset.sum_image (sourceRadiiPair_injective k).injOn] at h
  have hE:∀i:Time k,a (r.val (sourceRadiiPair i).2)=a (R.t i)∧a (r.val (sourceRadiiPair i).1)=a (R.s i):=
    fun i=>⟨congrArg a (sourceRadiiSample_right R i),congrArg a (sourceRadiiSample_left R i)⟩
  simp_rw [fun i=>(hE i).1,fun i=>(hE i).2] at h
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans ?_
  unfold allPositiveVariationSq
  exact le_iSup_of_le (2*k+1) (le_iSup (fun r:PositiveSample (2*k+1)=>(finiteVariationPower (fun i=>a (r.val i)) q)^(2/q)) r)

theorem sourceDisjointJumpCount_le_allPositive (a:ℝ→E)(lam:ℝ):
    sourceDisjointJumpCount a lam≤allPositiveJumpCount a lam:=by
  unfold sourceDisjointJumpCount
  apply iSup_le
  intro k
  apply iSup_le
  intro R
  split_ifs with h
  · let r:PositiveSample (2*k+1):=⟨sourceRadiiSample R,sourceRadiiSample_monotone R,sourceRadiiSample_pos R⟩
    let S:=Finset.univ.image (@sourceRadiiPair k)
    have hJ:FiniteJumpFamily (fun i=>a (r.val i)) lam S:=by
      refine ⟨sourceRadiiPair_disjoint k,?_⟩
      intro p hp
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      change lam<‖a (sourceRadiiSample R (sourceRadiiPair i).2)-a (sourceRadiiSample R (sourceRadiiPair i).1)‖
      rw [sourceRadiiSample_right,sourceRadiiSample_left]
      exact h i
    have hCard:S.card=k+1:=by unfold S;rw [Finset.card_image_of_injective _ (sourceRadiiPair_injective k),Finset.card_univ,Fintype.card_fin]
    have hc:=finiteJumpCount_ge hJ
    rw [hCard] at hc
    refine (show (k+1:ℝ≥0∞)≤(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞) by exact_mod_cast hc).trans ?_
    unfold allPositiveJumpCount
    exact le_iSup_of_le (2*k+1) (le_iSup (fun r:PositiveSample (2*k+1)=>(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)) r)
  · exact bot_le

/-- The complete p=2 source branch with the literal disjoint-list
definition and actual Luxemburg norm; dimension-free constants and a
measurable principal limit, including strong L² of the true outer tail. -/
theorem R324_Theorem2_1_p2 {n:ℕ}{Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){q:ℝ}(hq:2<q):
    let B:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2)
    (∫⁻x,actualFullAngularMaxSq Ω f x)≤sourceMaxC2*B∧
    (∫⁻x,sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)≤sourceVariationC2 q*B∧
    (∀lam>0,ENNReal.ofReal (lam^2)*(∫⁻x,sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)≤sourceJumpC2*B)∧
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^2))≤sourceMaxC2*B∧
      Tendsto (fun r:ℝ=>∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^2)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · rw [←mul_assoc]
    exact actual_L2_max_Luxemburg hmΩ hmf hZero hΩ hF
  · rw [←mul_assoc]
    exact (lintegral_mono fun x=>sourceDisjointVariationSq_le_allPositive _ (by linarith:0<q)).trans
      (actual_L2_variation_Luxemburg hmΩ hmf hZero hΩ hF hq)
  · intro lam hlam
    rw [←mul_assoc]
    exact (mul_le_mul_left' (lintegral_mono fun x=>sourceDisjointJumpCount_le_allPositive _ lam) _).trans
      (actual_L2_jump_Luxemburg hmΩ hmf hZero hΩ hF hlam)
  · simpa only [mul_assoc] using actual_L2_source_principal_strong_tail hmΩ hmf hZero hΩ hF
end
end R324
