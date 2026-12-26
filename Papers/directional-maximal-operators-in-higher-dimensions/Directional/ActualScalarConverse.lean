import Directional.ActualScalarLift
import Directional.AnnularOrder
namespace Directional
open Set Finset
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

lemma scalarWeight_nontrivial {η:ℝ}(hη:0≤η){U:Set ℝ}(hU:¬U.Subsingleton):
    (1:ℕ∞)<scalarWeight η U:=lt_of_not_ge (fun H=>hU (scalarWeight_subsingleton hη H))
lemma scalarWeight_of_subsingleton {η:ℝ}(hη:η<1/2){U:Set ℝ}(h:U.Subsingleton):
    scalarWeight η U≤(1:ℕ∞):=by
  by_cases hU:U.Nonempty
  · obtain ⟨u,hu⟩:=hU
    have H:U⊆{u}:=fun v hv=>h hv hu
    exact (scalarWeight_mono H).trans (scalarWeight_singleton hη)
  · rw [Set.not_nonempty_iff_eq_empty.mp hU,scalarWeight_empty];exact zero_le _
lemma scalarWeight_span_of_gt_one {η:ℝ}(hη:η<1/2){U:Set ℝ}(hu:(1:ℕ∞)<scalarWeight η U):
    Submodule.span ℝ (scalarVecSet U)=⊤:=
  scalarVecSet_span (fun H=>(not_lt_of_ge (scalarWeight_of_subsingleton hη H)) hu)

/-- Actual scalar center selection. For every annulus, a uniformly
bounded family of subsets has strictly lower scalar tree weight. -/
theorem scalarWeight_annular_drop {η:ℝ}(hη:0<η)(hη1:η<1/2)
    (U:Set ℝ)(hU:(1:ℕ∞)<scalarWeight η U)(hfin:scalarWeight η U≠⊤):
    ∃ a:ℝ,∀ j:ℤ,∃ P:Fin (selectionCells η+selectionCells η)→Set ℝ,
      U∩annulus a j⊆⋃ i,P i ∧ ∀i,P i⊆U ∧ scalarWeight η (P i)<scalarWeight η U:=by
  classical
  let S:=scalarVecSet U
  let h:Fin 1→Form (EVec 2):=fun _=>scalarVecH
  have hSpan:Submodule.span ℝ S=⊤:=scalarWeight_span_of_gt_one hη1 hU
  have hUneq:¬U.Subsingleton:=fun H=>(not_lt_of_ge (scalarWeight_of_subsingleton hη1 H)) hU
  have hUn:U.Nonempty:=by
    by_contra hn
    exact hUneq (by rw [Set.not_nonempty_iff_eq_empty.mp hn];exact Set.subsingleton_empty)
  have hSn:S.Nonempty:=hUn.image _
  have hHn:∀ i u,u∈S→h i u≠0:=by
    rintro i u ⟨x,hx,rfl⟩
    simp [h]
  have hf:∀ i,treeWeight (h i) η S≠⊤:=by
    intro i
    change treeWeight scalarVecH η (scalarVecSet U)≠⊤
    rwa [←scalarWeight_euclidean]
  let W:Set (Finset (EVec 2)):={T|(↑T:Set (EVec 2))⊆S ∧
    Submodule.span ℝ (↑T:Set (EVec 2))=⊤ ∧
    treeWeight scalarVecH η (↑T:Set (EVec 2))=treeWeight scalarVecH η S}
  have hW:∀T∈W,T.Nonempty∧Submodule.span ℝ (↑T:Set (EVec 2))=⊤:=by
    intro T ht
    refine ⟨?_ ,ht.2.1⟩
    by_contra H
    have hE:T=∅:=Finset.not_nonempty_iff_eq_empty.mp H
    have h0:=ht.2.2
    have hEmpty:treeWeight scalarVecH η (∅:Set (EVec 2))=0:=le_antisymm
      (treeWeight_le_iff.mpr (by rintro ⟨u,hu,_⟩;exact hu)) (zero_le _)
    rw [hE,Finset.coe_empty,hEmpty,←scalarWeight_euclidean] at h0
    exact (not_lt_of_ge (by rw [←h0];norm_num:(scalarWeight η U)≤1)) hU
  have hWn:∀i T,T∈W→∀u∈T,h i u≠0:=fun i T ht u hu=>hHn i u (ht.1 hu)
  have hNo:∀i T0 T1,T0∈W→T1∈W→∀g:Form (EVec 2),
      (∀u∈T0,|g u/h i u-0|≤η)→(∀u∈T1,|g u/h i u-1|≤η)→False:=by
    intro i T0 T1 h0 h1 g H0 H1
    exact actual_rank_witness_no_separation h η S hf hHn hSn i h0.1 h1.1 h0.2.2 h1.2.2 g H0 H1
  obtain ⟨g,hg,hSel⟩:=simultaneous_selection_of_oddZero h W hW hWn hη hNo
    (Borsuk.actual_oddSphereZero (by norm_num:1<2))
  let A:=g (EuclideanSpace.single 0 1)
  let B:=g (EuclideanSpace.single 1 1)
  have hB:B≠0:=by
    intro hb
    have hA:A≠0:=scalarVec_form_nonconstant hg hb
    obtain ⟨T,hT,hTs,hTe⟩:=actual_simultaneous_finite_witness h η S hf
    have hTW:T∈W:=⟨hT,hTs.trans hSpan,hTe 0⟩
    obtain ⟨u,hu,hAv⟩:=hSel 0 T hTW A hA
    obtain ⟨x,hx,rfl⟩:=hT hu
    change η * |A|/16 ≤ |g (scalarVec x)/scalarVecH (scalarVec x)-A| at hAv
    rw [scalarVecH_one,div_one,scalarVec_form,show g (EuclideanSpace.single 1 1)=0 from hb,zero_mul,zero_add,show g (EuclideanSpace.single 0 1)=A from rfl,sub_self,abs_zero] at hAv
    exact (not_le_of_gt (by positivity:0<η * |A|/16)) hAv
  let a:ℝ:= -A/B
  have hForm:∀ x,g (scalarVec x)=B*(x-a):=by
    intro x
    rw [scalarVec_form]
    change B*x+A=B*(x-(-A/B))
    field_simp;ring
  refine ⟨a,?_⟩
  intro j
  let r:ℝ:= |B| * (2:ℝ)^j
  have hr:0<r:=by positivity
  let N:=selectionCells η
  have hN:0<N:=by simp [N,selectionCells]
  have hNη:128/η≤(N:ℝ):=by
    unfold N selectionCells
    push_cast
    linarith [Nat.le_ceil (128/η)]
  obtain ⟨c,hc,hcov⟩:=annulus_windows hη hr N hN hNη
  let P:Fin (N+N)→Set ℝ:=fun i=>{x∈U| |g (scalarVec x)-c i|<η * |c i|/16}
  refine ⟨P,?_ ,?_⟩
  · intro x hx
    have hV:|g (scalarVec x)|=|B| * |x-a|:=by rw [hForm,abs_mul]
    have hLower:r≤ |g (scalarVec x)|:=by rw [hV];exact mul_le_mul_of_nonneg_left hx.2.1 (abs_nonneg _)
    have hUpper:|g (scalarVec x)|≤2*r:=by
      rw [hV,show 2*r=|B| * (2:ℝ)^(j+1) by rw [zpow_add_one₀ (by norm_num)];dsimp [r];ring]
      exact mul_le_mul_of_nonneg_left hx.2.2.le (abs_nonneg _)
    obtain ⟨i,hi⟩:=hcov _ hLower hUpper
    exact mem_iUnion.mpr ⟨i,hx.1,hi⟩
  · intro i
    have hPU:P i⊆U:=fun x hx=>hx.1
    refine ⟨hPU,?_⟩
    by_contra hno
    have hEq:scalarWeight η (P i)=scalarWeight η U:=le_antisymm (scalarWeight_mono hPU) (le_of_not_gt hno)
    let V:=scalarVecSet (P i)
    have hVsp:Submodule.span ℝ V=⊤:=scalarWeight_span_of_gt_one hη1 (hEq.symm ▸ hU)
    have hVweight:treeWeight scalarVecH η V=treeWeight scalarVecH η S:=by
      rw [←scalarWeight_euclidean,←scalarWeight_euclidean,hEq]
    obtain ⟨T,hT,hTs,hTe⟩:=actual_simultaneous_finite_witness h η V (fun i=>by
      change treeWeight scalarVecH η V≠⊤
      rw [hVweight];exact hf i)
    have hTW:T∈W:=⟨hT.trans (image_mono hPU),hTs.trans hVsp,(hTe 0).trans hVweight⟩
    obtain ⟨u,hu,hAv⟩:=hSel 0 T hTW (c i) (hc i)
    obtain ⟨x,hx,rfl⟩:=hT hu
    change η * |c i|/16≤ |g (scalarVec x)/scalarVecH (scalarVec x)-c i| at hAv
    rw [scalarVecH_one,div_one] at hAv
    exact (not_lt_of_ge hAv) hx.2

theorem scalar_annOrder_of_weight {η:ℝ}(hη:0<η)(hη1:η<1/2):
    ∀ q:ℕ,∃ K:ℕ,1≤K ∧ ∀ U:Set ℝ,scalarWeight η U≤((q+1:ℕ):ℕ∞)→AnnOrder q K U:=by
  intro q
  induction q with
  |zero=>
    exact ⟨1,le_rfl,fun U hU=>annOrder_subsingleton 0 le_rfl (scalarWeight_subsingleton hη.le hU)⟩
  |succ q ih=>
    obtain ⟨K,hK,h⟩:=ih
    let N:=selectionCells η+selectionCells η
    let L:=N*K+1
    have hL:1≤L:=by dsimp [L];omega
    refine ⟨L,hL,?_⟩
    intro U hU
    by_cases H:(1:ℕ∞)<scalarWeight η U
    · obtain ⟨a,ha⟩:=scalarWeight_annular_drop hη hη1 U H
        (fun ht=>by rw [ht] at hU;exact (not_le_of_gt (ENat.coe_lt_top _)) hU)
      refine ⟨fun _=>U,fun _=>a,fun u hu=>mem_iUnion.mpr ⟨⟨0,by omega⟩,hu⟩,?_⟩
      intro i j
      obtain ⟨P,hP,hPw⟩:=ha j
      have hSmall:∀ i,scalarWeight η (P i)≤((q+1:ℕ):ℕ∞):=by
        intro i
        have H:scalarWeight η (P i)<((q+1+1:ℕ):ℕ∞):=(hPw i).2.trans_le hU
        exact (ENat.lt_add_one_iff (ENat.coe_ne_top _)).mp (by simpa [ENat.coe_add] using H)
      exact annOrder_monoBound q (by dsimp [L];omega)
        (annOrder_monoSet (annOrder_finiteUnion q K N P (fun i=>h _ (hSmall i))) hP)
    · exact annOrder_subsingleton _ hL (scalarWeight_subsingleton hη.le (le_of_not_gt H))
end
end Directional
