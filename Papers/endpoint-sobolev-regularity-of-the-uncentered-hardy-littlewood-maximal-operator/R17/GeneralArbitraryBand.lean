import R17.GeneralActualAverages
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I0:Type*} [Nonempty I0]

/-- Full source parameters, for a family of arbitrary cardinality. -/
structure GeneralParameter (F:I0→GeneralPair d B ρ δ) (J:Set ℝ) where
  i:I0
  r:ℝ
  hr:r∈J
  b:X d
  hb:b∈(F i).L.body

variable (F:I0→GeneralPair d B ρ δ) {J:Set ℝ}

def generalParameterValue (g:X d→ℝ) (x:X d) (p:GeneralParameter F J):ℝ:=
  pairValue (F p.i) g x (p.r,p.b)

/-- Actual source signed supremum over all pair choices, all radii and
all receiver offsets. The real representative on infinite-value null
sets is arbitrary; the finite-a.e. statement is separately proved. -/
def generalBand (g:X d→ℝ) (J:Set ℝ):X d→ℝ:=
  fun x=>sSup (Set.range (generalParameterValue F g x (J:=J)))

lemma generalParameter_nonempty (hρ:0≤ρ) (hJn:J.Nonempty):
    Nonempty (GeneralParameter F J):=by
  obtain ⟨r,hr⟩:=hJn
  let i:I0:=Classical.choice inferInstance
  exact ⟨⟨i,r,hr,(F i).L.anchor,(F i).L.inner_ball (by simpa using hρ)⟩⟩

lemma generalParameterValue_L1_bound {f g:X d→ℝ} (hf:Integrable f volume) (hg:Integrable g volume)
    {a:ℝ}(ha:0<a)(hJ:∀r∈J,a≤r)(x:X d)(p:GeneralParameter F J):
    |generalParameterValue F f x p-generalParameterValue F g x p|≤
      (B/a^d)*(∫y,|f y-g y| ∂volume):=
  kernelAvg_L1_bound (F p.i).κ hf hg (x-p.r • p.b) ha (hJ p.r p.hr)

lemma generalParameterValue_abs_le_max {g:X d→ℝ} (hg:Integrable g volume)
    (hJ:∀r∈J,0<r)(x:X d)(p:GeneralParameter F J)
    (hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |generalParameterValue F g x p|≤generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x:=by
  have hr:=hJ p.r p.hr
  have hbr:‖p.b‖≤1:=by simpa using (F p.i).L.bounded_body p.hb
  have hc:dist (x-p.r • p.b) x≤p.r:=by
    rw [dist_eq_norm,show x-p.r • p.b-x= -(p.r • p.b) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left hbr hr.le).trans_eq (mul_one _)
  exact kernelAvg_abs_le_max (F p.i).κ hg _ _ hr hc hM

lemma generalBand_value_bddAbove {g:X d→ℝ} (hg:Integrable g volume)
    {a:ℝ}(ha:0<a)(hJ:∀r∈J,a≤r)(x:X d):
    BddAbove (Set.range (generalParameterValue F g x (J:=J))):=by
  refine ⟨(B/a^d)*(∫y,|g y| ∂volume),?_⟩
  rintro _ ⟨p,rfl⟩
  have H:=generalParameterValue_L1_bound F hg (integrable_zero (X d) ℝ volume) ha hJ x p
  have he:generalParameterValue F (fun _=>0) x p=0:=by simp [generalParameterValue,pairValue,kernelAvg]
  rw [he] at H
  exact (le_abs_self _).trans (by simpa using H)

lemma generalBand_L1_bound (hρ:0≤ρ) {f g:X d→ℝ} (hf:Integrable f volume) (hg:Integrable g volume)
    {a:ℝ}(ha:0<a)(hJ:∀r∈J,a≤r)(hJn:J.Nonempty)(x:X d):
    |generalBand F f J x-generalBand F g J x|≤(B/a^d)*(∫y,|f y-g y| ∂volume):=by
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  let C:ℝ:=(B/a^d)*(∫y,|f y-g y| ∂volume)
  have hfB:=generalBand_value_bddAbove F hf ha hJ x
  have hgB:=generalBand_value_bddAbove F hg ha hJ x
  have hLeft:generalBand F f J x≤generalBand F g J x+C:=by
    unfold generalBand
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    have H:=generalParameterValue_L1_bound F hf hg ha hJ x p
    change |generalParameterValue F f x p-generalParameterValue F g x p|≤C at H
    have h:=le_csSup hgB (Set.mem_range_self p)
    linarith [le_abs_self (generalParameterValue F f x p-generalParameterValue F g x p)]
  have hRight:generalBand F g J x≤generalBand F f J x+C:=by
    unfold generalBand
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    have H:=generalParameterValue_L1_bound F hf hg ha hJ x p
    change |generalParameterValue F f x p-generalParameterValue F g x p|≤C at H
    have h:=le_csSup hfB (Set.mem_range_self p)
    linarith [neg_abs_le (generalParameterValue F f x p-generalParameterValue F g x p)]
  change |generalBand F f J x-generalBand F g J x|≤C
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma generalBand_ae_congr {g h:X d→ℝ}(he:g=ᵐ[(volume:Measure (X d))]h)
    (hJ:∀r∈J,0<r):generalBand F g J=generalBand F h J:=by
  funext x
  unfold generalBand
  congr 1
  apply congrArg Set.range
  funext p
  exact kernelAvg_ae_congr (F p.i).κ he _ (hJ p.r p.hr)

lemma generalBand_abs_le_max (hρ:0≤ρ) {g:X d→ℝ}(hg:Integrable g volume)
    (hJ:∀r∈J,0<r)(hJn:J.Nonempty)(x:X d)
    (hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |generalBand F g J x|≤generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x:=by
  let U:=generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  let S:=Set.range (generalParameterValue F g x (J:=J))
  have hS:S.Nonempty:=Set.range_nonempty _
  have hA:∀y∈S,|y|≤U:=by
    rintro _ ⟨p,rfl⟩
    exact generalParameterValue_abs_le_max F hg hJ x p hM
  have hB:BddAbove S:=⟨U,fun y hy=>(abs_le.mp (hA y hy)).2⟩
  apply abs_le.mpr
  refine ⟨?_,csSup_le hS (fun y hy=>(abs_le.mp (hA y hy)).2)⟩
  obtain ⟨z,hz⟩:=hS
  exact (abs_le.mp (hA z hz)).1.trans (le_csSup hB hz)

lemma generalBand_eq_finite [Fintype I0] [DecidableEq I0] (hρ:0≤ρ)
    {g:X d→ℝ}(hg:Continuous g)(hJ:IsCompact J)(hJn:J.Nonempty):
    generalBand F g J=generalFiniteBand F g J:=by
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  funext x
  have hB:BddAbove (Set.range (generalParameterValue F g x (J:=J))):=by
    refine ⟨generalFiniteBand F g J x,?_⟩
    rintro _ ⟨p,rfl⟩
    exact generalFiniteBand_ge_value F hg hJ p.i x ⟨p.hr,p.hb⟩
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (fun y hy=> (show y≤generalFiniteBand F g J x by
      obtain ⟨p,rfl⟩:=hy
      exact generalFiniteBand_ge_value F hg hJ p.i x ⟨p.hr,p.hb⟩))
  · obtain ⟨idx,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
    rw [he]
    exact le_csSup hB ⟨⟨idx,r,hp.1,b,hp.2⟩,rfl⟩

/-- Countable receiver lemma, for a completely arbitrary collection of
continuous functions: every strict comparison below one sample can
be witnessed by a common countable sequence. No separability of the
body/density parameter space is needed. -/
theorem countable_strict_receiver {A:Type*} [Nonempty A] (V:A→X d→ℝ)
    (hV:∀i,Continuous (V i)):
    ∃s:ℕ→A,∀x t, (∃i,t<V i x)→∃n,t<V (s n) x:=by
  have H(q:ℚ):∃s:ℕ→A, (⋃i:A,{x:X d | (q:ℝ)<V i x})⊆⋃n,{x:X d|(q:ℝ)<V (s n) x}:=by
    let S:=⋃i:A,{x:X d|(q:ℝ)<V i x}
    have hS:IsLindelof S:=HereditarilyLindelof_LindelofSets S
    exact hS.indexed_countable_subcover _ (fun i=>isOpen_lt continuous_const (hV i)) subset_rfl
  choose s hs using H
  obtain ⟨e,he⟩:=exists_surjective_nat (ℚ×ℕ)
  refine ⟨fun n=>s (e n).1 (e n).2,?_⟩
  intro x t ht
  obtain ⟨i,hi⟩:=ht
  obtain ⟨q,hq,hq'⟩:=exists_rat_btwn hi
  have hx:x∈⋃i:A,{x:X d|(q:ℝ)<V i x}:=Set.mem_iUnion.mpr ⟨i,hq'⟩
  obtain ⟨k,hk⟩:=Set.mem_iUnion.mp (hs q hx)
  obtain ⟨n,hn⟩:=he (q,k)
  exact ⟨n,by change t<V (s (e n).1 (e n).2) x;rw [hn];exact hq.trans hk⟩

end
end R17
