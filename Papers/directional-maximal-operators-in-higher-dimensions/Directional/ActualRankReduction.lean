import Directional.ActualSelectionCompact
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d k:ℕ}

def rankSmall (h:Fin k→Form (EVec d))(η:ℝ)(S U:Set (EVec d)):Prop:=
  Submodule.span ℝ U≠⊤∨∃ i,treeWeight (h i) η U<treeWeight (h i) η S

def selectionCells (η:ℝ):ℕ:=⌈128/η⌉₊+1

/-- Literal rank reduction corollary: one new form, simultaneously for
every old denominator and every positive annular radius, covering by
boundedly many small sets. No arbitrary per-pair change of the new form. -/
theorem rank_reduction_of_oddZero (h:Fin k→Form (EVec d)) {η:ℝ}(hη:0<η)
    (S:Set (EVec d))(hSpan:Submodule.span ℝ S=⊤)(hSn:S.Nonempty)
    (hhn:∀ i u,u∈S→h i u≠0)(hfin:∀ i,treeWeight (h i) η S≠⊤)
    (hBU:OddSphereZero d k):
    ∃ g:Form (EVec d),g≠0∧∀ i (r:ℝ),0<r→
      ∃ F:Fin (selectionCells η+selectionCells η)→Set (EVec d),
      ratioAnnulus (h i) g r S⊆⋃ j,F j ∧ ∀ j,F j⊆S ∧ rankSmall h η S (F j):=by
  classical
  let H:Set (Finset (EVec d)):=
    {T|(↑T:Set (EVec d))⊆S∧Submodule.span ℝ (↑T:Set (EVec d))=⊤∧
      ∀ i,treeWeight (h i) η (↑T:Set (EVec d))=treeWeight (h i) η S}
  have hH:∀ T∈H,T.Nonempty∧Submodule.span ℝ (↑T:Set (EVec d))=⊤:=by
    intro T ht
    refine ⟨?_ ,ht.2.1⟩
    by_contra ht0
    have he:T=∅:=Finset.not_nonempty_iff_eq_empty.mp ht0
    have hb:Submodule.span ℝ (↑T:Set (EVec d))=⊥:=by rw [he,Finset.coe_empty,Submodule.span_empty]
    have hbot:(⊤:Submodule ℝ (EVec d))=⊥:=ht.2.1.symm.trans hb
    -- With d=0 and k=0 a nonempty zero-only family would contradict the odd-zero interface.
    obtain ⟨v,hv,_⟩:=hBU (fun _=>0) continuous_const (by simp)
    have hmem:v∈(⊥:Submodule ℝ (EVec d)):=by rw [←hbot];exact Submodule.mem_top
    have hz:v=0:=by simpa using hmem
    rw [hz,norm_zero] at hv
    norm_num at hv
  have hHH:∀ i T,T∈H→∀ u∈T,h i u≠0:=fun i T ht u hu=>hhn i u (ht.1 hu)
  have hNo:∀ i T0 T1,T0∈H→T1∈H→∀ g:Form (EVec d),
        (∀ u∈T0,|g u/h i u-0| ≤ η)→(∀ u∈T1,|g u/h i u-1| ≤ η)→False:=
    fun i T0 T1 h0 h1=>actual_rank_witness_no_separation h η S hfin hhn hSn i h0.1 h1.1 (h0.2.2 i) (h1.2.2 i)
  obtain ⟨g,hg,hSel⟩:=simultaneous_selection_of_oddZero h H hH hHH hη hNo hBU
  refine ⟨g,hg,?_⟩
  intro i r hr
  let N:=selectionCells η
  have hN:0<N:=by simp [N,selectionCells]
  have hNη:128/η≤(N:ℝ):=by
    unfold N selectionCells
    push_cast
    linarith [Nat.le_ceil (128/η)]
  obtain ⟨c,hc,hcov⟩:=annulus_windows hη hr N hN hNη
  let F:Fin (N+N)→Set (EVec d):=fun j=>{u∈S | |g u/h i u-c j| <η*|c j|/16}
  have hF:∀ j,F j⊆S:=fun j u hu=>hu.1
  refine ⟨F,?_ ,?_⟩
  · intro u hu
    obtain ⟨j,hj⟩:=hcov (g u/h i u) hu.2.2.1 hu.2.2.2
    exact mem_iUnion.mpr ⟨j,hu.1,hj⟩
  · intro j
    refine ⟨hF j,?_⟩
    unfold rankSmall
    by_cases hsp:Submodule.span ℝ (F j)=⊤
    swap
    · exact Or.inl hsp
    by_cases hex:∃ l,treeWeight (h l) η (F j)<treeWeight (h l) η S
    · exact Or.inr hex
    exfalso
    have hEq:∀ l,treeWeight (h l) η (F j)=treeWeight (h l) η S:=fun l=>
      le_antisymm (treeWeight_mono (hF j)) (le_of_not_gt (fun H=>hex ⟨l,H⟩))
    obtain ⟨T,hT,hTs,hTe⟩:=actual_simultaneous_finite_witness h η (F j) (fun l=>by rw [hEq];exact hfin l)
    have htH:T∈H:=⟨hT.trans (hF j),hTs.trans hsp,fun l=>(hTe l).trans (hEq l)⟩
    obtain ⟨u,hu,havoid⟩:=hSel i T htH (c j) (hc j)
    exact (not_lt_of_ge havoid) (hT hu).2

/-- Uniform finite list of dyadic slices covering a positive band whose
outer-to-inner radius ratio is at most 2^N. Both endpoint conventions
are handled, not just open annuli. -/
lemma dyadic_band_indices {r M:ℝ}(hr:0<r)(N:ℕ)(hM:M≤(2:ℝ)^N):
    ∃ a:Fin (N+2)→ℤ,∀ x:ℝ,r≤x→x≤M*r→∃ i,(2:ℝ)^(a i)<x ∧ x≤2^(a i+1):=by
  obtain ⟨j,hj⟩:=exists_mem_Ioc_zpow hr (by norm_num:1<(2:ℝ))
  refine ⟨fun i=>j+i.val,?_⟩
  intro x hxl hxu
  obtain ⟨l,hl⟩:=exists_mem_Ioc_zpow (hr.trans_le hxl) (by norm_num:1<(2:ℝ))
  have hlo:j≤l:=by
    by_contra! H
    have hm:(2:ℝ)^(l+1)≤2^j:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hl.2.trans hm) (hj.1.trans_le hxl)
  have hU:x≤(2:ℝ)^(j+(N:ℤ)+1):=by
    calc
      x≤M*r:=hxu
      _≤(2:ℝ)^N * r:=mul_le_mul_of_nonneg_right hM hr.le
      _≤(2:ℝ)^N * (2:ℝ)^(j+1):=mul_le_mul_of_nonneg_left hj.2 (by positivity)
      _=_:=by rw [←zpow_natCast,←zpow_add₀ (by norm_num)];congr 1;omega
  have hhi:l≤j+(N:ℤ)+1:=by
    by_contra! H
    have hm:(2:ℝ)^(j+(N:ℤ)+1)≤2^l:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hU.trans hm) hl.1
  let i:Fin (N+2):=⟨Int.toNat (l-j),by omega⟩
  have he:j+(i.val:ℤ)=l:=by dsimp [i];omega
  refine ⟨i,?_⟩
  change (2:ℝ)^(j+(i.val:ℤ))<x ∧ x≤2^(j+(i.val:ℤ)+1)
  rw [he];exact hl

def ratioInterval (H G:Form (EVec d))(r M:ℝ)(S:Set (EVec d)):Set (EVec d):=
  {u∈S|H u≠0∧r≤ |G u/H u|∧ |G u/H u| ≤M*r}

lemma complexity_ratioInterval (H G:Form (EVec d))(S:Set (EVec d)){b N:ℕ}{r M:ℝ}
    (hr:0<r)(hM:M≤(2:ℝ)^N)(hOld:∀ l,Complexity d b (ratioSlice H G l S)):
    Complexity d (b+(N+2)) (ratioInterval H G r M S):=by
  obtain ⟨a,ha⟩:=dyadic_band_indices hr N hM
  apply complexity_finite_cover (N+2) (fun i=>ratioSlice H G (a i) S) (fun i=>hOld _)
  intro u hu
  obtain ⟨i,hi⟩:=ha _ hu.2.2.1 hu.2.2.2
  exact mem_iUnion.mpr ⟨i,hu.1,hu.2.1,hi.1,hi.2⟩

lemma ratioInterval_reverse (H G:Form (EVec d))(S:Set (EVec d)){r M:ℝ}(hr:0<r)(hM:0<M):
    ratioInterval H G r M S⊆ratioInterval G H (1/(M*r)) M S:=by
  intro u hu
  have hg:G u≠0:=by intro he;have H0:=hu.2.2.1;rw [he,zero_div,abs_zero] at H0;linarith
  have hq:0 < |G u/H u| :=hr.trans_le hu.2.2.1
  have he:|H u/G u|=1/|G u/H u| :=by rw [abs_div,abs_div];field_simp [abs_ne_zero.mpr hg,abs_ne_zero.mpr hu.2.1]
  refine ⟨hu.1,hg,?_⟩
  rw [he]
  constructor
  · exact one_div_le_one_div_of_le hq hu.2.2.2
  · have H0:=one_div_le_one_div_of_le hr hu.2.2.1
    have he:M*(1/(M*r))=1/r:=by field_simp [hM.ne',hr.ne']
    rwa [he]

end
end Directional
