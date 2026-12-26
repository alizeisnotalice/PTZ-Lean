import R157.AnalyticCompactBezout
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Compactness.Compact
namespace R157
open Set Filter Function Matrix
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

def EntryAnalytic {m n:ℕ}(K:Set ℂ)(P:ℂ→Matrix (Fin m) (Fin n) ℂ):Prop:=
  ∀i j,AnalyticOnNhd ℂ (fun z=>P z i j) K

lemma entryAnalytic_const {m n:ℕ}(K:Set ℂ)(P:Matrix (Fin m) (Fin n) ℂ):
    EntryAnalytic K (fun _=>P):=fun _ _=>analyticOnNhd_const

lemma entryAnalytic_mul {m n p:ℕ}{K:Set ℂ}
    {P:ℂ→Matrix (Fin m) (Fin n) ℂ}{Q:ℂ→Matrix (Fin n) (Fin p) ℂ}
    (hP:EntryAnalytic K P)(hQ:EntryAnalytic K Q):
    EntryAnalytic K (fun z=>P z*Q z):=by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ (fun k _=>(hP i k).mul (hQ k j))

lemma entryAnalytic_det {m:ℕ}{K:Set ℂ}{P:ℂ→Matrix (Fin m) (Fin m) ℂ}
    (hP:EntryAnalytic K P):AnalyticOnNhd ℂ (fun z=>(P z).det) K:=by
  simp only [Matrix.det_apply']
  apply Finset.analyticOnNhd_fun_sum
  intro σ hσ
  apply AnalyticOnNhd.mul analyticOnNhd_const
  apply Finset.analyticOnNhd_fun_prod
  intro i hi
  exact hP (σ i) i

lemma entryAnalytic_adj {m:ℕ}{K:Set ℂ}{P:ℂ→Matrix (Fin m) (Fin m) ℂ}
    (hP:EntryAnalytic K P):EntryAnalytic K (fun z=>Matrix.adjugate (P z)):=by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply entryAnalytic_det
  intro a b
  by_cases h:a=j
  · subst a
    simp only [Matrix.updateRow_apply,if_pos rfl]
    exact analyticOnNhd_const
  · simpa [Matrix.updateRow_apply,h] using hP a b

lemma entryAnalytic_smul {m n:ℕ}{K:Set ℂ}
    {P:ℂ→Matrix (Fin m) (Fin n) ℂ}{b:ℂ→ℂ}
    (hP:EntryAnalytic K P)(hb:AnalyticOnNhd ℂ b K):
    EntryAnalytic K (fun z=>b z•P z):=by
  intro i j
  simpa only [Matrix.smul_apply,smul_eq_mul] using hb.mul (hP i j)

lemma entryAnalytic_sum {m n:ℕ}{K:Set ℂ}{ι:Type*}[Fintype ι]
    {P:ι→ℂ→Matrix (Fin m) (Fin n) ℂ}(hP:∀i,EntryAnalytic K (P i)):
    EntryAnalytic K (fun z=>∑i,P i z):=by
  intro a b
  simp only [Matrix.sum_apply]
  exact Finset.analyticOnNhd_fun_sum _ (fun i _=>hP i a b)

lemma analytic_order_finite_on_connected {K:Set ℂ}(hK:IsPreconnected K)
    {f:ℂ→ℂ}(hf:AnalyticOnNhd ℂ f K){a:ℂ}(ha:a∈K)(hfa:f a≠0):
    ∀z∈K,meromorphicOrderAt f z≠⊤:=by
  intro z hz h
  have hh:=hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hK hz
    (meromorphicOrderAt_eq_top_iff.mp h).frequently
  exact hfa (hh ha)

/-- Genuine analytic right inverse near a compact connected domain.
Each point's constant numerical right inverse supplies a determinant
scalar equal to one there. A finite relative-open subcover and actual
compact analytic Bezout produce one analytic right inverse on K.
This deliberately does not claim an arbitrary open-disk H∞ corona. -/
theorem actual_compact_analytic_matrix_right_inverse {m n:ℕ}
    (K:Set ℂ)(hK:IsCompact K)(hConn:IsPreconnected K)
    (P:ℂ→Matrix (Fin m) (Fin n) ℂ)(hP:EntryAnalytic K P)
    (hRow:∀z∈K,∃R:Matrix (Fin n) (Fin m) ℂ,P z*R=1):
    ∃Q:ℂ→Matrix (Fin n) (Fin m) ℂ,EntryAnalytic K Q∧∀z∈K,P z*Q z=1:=by
  classical
  by_cases hE:K.Nonempty
  · obtain ⟨a,ha⟩:=hE
    let R:K→Matrix (Fin n) (Fin m) ℂ:=fun x=>Classical.choose (hRow x x.property)
    have hR:∀x:K,P x*R x=1:=fun x=>Classical.choose_spec (hRow x x.property)
    let d:K→ℂ→ℂ:=fun x z=>(P z*R x).det
    have hd:∀x,AnalyticOnNhd ℂ (d x) K:=fun x=>
      entryAnalytic_det (entryAnalytic_mul hP (entryAnalytic_const K (R x)))
    have hdx:∀x:K,d x x=1:=by intro x;dsimp [d];rw [hR x,Matrix.det_one]
    let U:K→Set K:=fun x=>{z:K|d x z≠0}
    letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
    have hU:∀x,IsOpen (U x):=by
      intro x
      have hcx:Continuous (fun z:K=>d x z):=
        continuousOn_iff_continuous_restrict.mp (hd x).continuousOn
      exact isOpen_ne_fun hcx continuous_const
    have hCover:(Set.univ:Set K)⊆⋃x:K,U x:=by
      intro x hx
      exact mem_iUnion.mpr ⟨x,by change d x x≠0;rw [hdx];norm_num⟩
    obtain ⟨T,hT⟩:=isCompact_univ.elim_finite_subcover U hU hCover
    have hNo:∀z∈K,∃i:↑T,d i.1 z≠0:=by
      intro z hz
      have h:=hT (show (⟨z,hz⟩:K)∈Set.univ from trivial)
      obtain ⟨i,hi⟩:=mem_iUnion.mp h
      obtain ⟨hTi,hUi⟩:=mem_iUnion.mp hi
      exact ⟨⟨i,hTi⟩,hUi⟩
    obtain ⟨i₀,hi₀⟩:=hNo a ha
    have hOrd:=analytic_order_finite_on_connected hConn (hd i₀.1) ha hi₀
    obtain ⟨b,hb,hb1⟩:=actual_compact_analytic_bezout_family K hK
      (fun i:↑T=>d i.1) (fun i=>hd i.1) i₀ hOrd hNo
    let Q:ℂ→Matrix (Fin n) (Fin m) ℂ:=fun z=>
      ∑i:↑T,b i z•(R i.1*Matrix.adjugate (P z*R i.1))
    refine ⟨Q,?_ ,?_⟩
    · apply entryAnalytic_sum
      intro i
      exact entryAnalytic_smul (entryAnalytic_mul (entryAnalytic_const K _)
        (entryAnalytic_adj (entryAnalytic_mul hP (entryAnalytic_const K _)))) (hb i)
    · intro z hz
      unfold Q
      rw [Matrix.mul_sum]
      simp_rw [Matrix.mul_smul,←Matrix.mul_assoc,Matrix.mul_adjugate,smul_smul]
      rw [←Finset.sum_smul,show (∑i:↑T,b i z*(P z*R i.1).det)=1 from hb1 z hz,one_smul]
  · refine ⟨fun _=>0,entryAnalytic_const K _,?_⟩
    intro z hz
    exact (hE ⟨z,hz⟩).elim
end
end R157
