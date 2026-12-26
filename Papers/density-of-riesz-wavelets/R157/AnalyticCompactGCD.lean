import R157.AnalyticCompactBezout
namespace R157
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Genuine common-zero removal in a compact analytic domain.
The first function has finite orders; the second may vanish identically.
After simultaneously dividing common roots, the actual analytic pair
is coprime on K. The common factor and the first residual both
retain finite orders, and the factorization is a literal global
pointwise identity (the functions are only analytic near K).
This proves the needed gcd mechanism without an assumed Euclidean ring. -/
theorem actual_compact_analytic_pair_gcd (K:Set ℂ)(hK:IsCompact K)
    (f g:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f K)(hg:AnalyticOnNhd ℂ g K)
    (hfOrd:∀z∈K,meromorphicOrderAt f z≠⊤):
    ∃d u v:ℂ→ℂ, AnalyticOnNhd ℂ d K ∧ AnalyticOnNhd ℂ u K ∧ AnalyticOnNhd ℂ v K ∧
      (∀z∈K,meromorphicOrderAt d z≠⊤) ∧ (∀z∈K,meromorphicOrderAt u z≠⊤) ∧
      (∀z:ℂ,f z=d z*u z) ∧ (∀z:ℂ,g z=d z*v z) ∧
      (∀z∈K,u z=0→v z≠0):=by
  classical
  generalize hN:(compactZeroCount K f).toNat=N
  induction N using Nat.strong_induction_on generalizing f g with
  | ind N ih =>
    by_cases hNo:∀z∈K,f z=0→g z≠0
    · refine ⟨fun _=>1,f,g,analyticOnNhd_const,hf,hg,?_ ,hfOrd,?_ ,?_ ,hNo⟩
      · intro z hz
        rw [meromorphicOrderAt_const z (1:ℂ)];simp
      · intro z;simp
      · intro z;simp
    · push_neg at hNo
      obtain ⟨a,ha,hfa,hga⟩:=hNo
      let f₁:=dslope f a
      let g₁:=dslope g a
      have hf₁:AnalyticOnNhd ℂ f₁ K:=hf.dslope a
      have hg₁:AnalyticOnNhd ℂ g₁ K:=hg.dslope a
      obtain ⟨hOrd,hCount⟩:=compactZeroCount_divide_root hK hf hfOrd ha hfa
      have hLt:(compactZeroCount K f₁).toNat<N:=by
        have h0:=Int.toNat_of_nonneg (compactZeroCount_nonneg hf)
        have h1:=Int.toNat_of_nonneg (compactZeroCount_nonneg hf₁)
        change compactZeroCount K f=1+compactZeroCount K f₁ at hCount
        omega
      obtain ⟨d,u,v,hd,hu,hv,hDO,hUO,hFU,hGV,hCp⟩:=
        ih _ hLt f₁ g₁ hf₁ hg₁ hOrd rfl
      let D:=fun z:ℂ=>(z-a)*d z
      have hD:AnalyticOnNhd ℂ D K:=(analyticOnNhd_id.sub analyticOnNhd_const).mul hd
      have hDO':∀z∈K,meromorphicOrderAt D z≠⊤:=by
        intro z hz
        have hh:=meromorphicOrderAt_mul
          ((analyticOnNhd_id.sub analyticOnNhd_const:AnalyticOnNhd ℂ (fun z=>z-a) K) z hz).meromorphicAt
          (hd z hz).meromorphicAt
        change meromorphicOrderAt ((fun z=>z-a)*d) z=
          meromorphicOrderAt (fun z=>z-a) z+meromorphicOrderAt d z at hh
        change meromorphicOrderAt ((fun z=>z-a)*d) z≠⊤
        rw [hh]
        exact WithTop.add_ne_top.mpr ⟨analytic_linear_order_finite a z,hDO z hz⟩
      refine ⟨D,u,v,hD,hu,hv,hDO',hUO,?_ ,?_ ,hCp⟩
      · intro z
        have hrel:(z-a)*f₁ z=f z:=by
          simpa only [f₁,smul_eq_mul] using sub_smul_dslope_of_zero hfa z
        rw [←hrel,hFU]
        unfold D;ring
      · intro z
        have hrel:(z-a)*g₁ z=g z:=by
          simpa only [g₁,smul_eq_mul] using sub_smul_dslope_of_zero hga z
        rw [←hrel,hGV]
        unfold D;ring

lemma compact_zeroCount_no_zero {K:Set ℂ}(hK:IsCompact K)
    (f:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f K)(hOrd:∀z∈K,meromorphicOrderAt f z≠⊤)
    (hN:compactZeroCount K f=0):∀z∈K,f z≠0:=by
  intro z hz h0
  obtain ⟨_,hCount⟩:=compactZeroCount_divide_root hK hf hOrd hz h0
  have h1:=compactZeroCount_nonneg (hf.dslope z)
  omega
end
end R157
