import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Meromorphic.FactorizedRational
namespace R157
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

def compactZeroCount (K:Set ℂ)(f:ℂ→ℂ):ℤ :=
  ∑ᶠ z:ℂ, MeromorphicOn.divisor f K z

lemma compactZeroCount_nonneg {K:Set ℂ}{f:ℂ→ℂ}(hf:AnalyticOnNhd ℂ f K):
    0≤compactZeroCount K f:=by
  unfold compactZeroCount
  exact finsum_nonneg fun z=>MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z

lemma compactZeroCount_linear {K:Set ℂ}{a:ℂ}(ha:a∈K):
    compactZeroCount K (fun z=>z-a)=1:=by
  classical
  unfold compactZeroCount
  rw [finsum_eq_sum_of_support_subset _ (s:={a})]
  · simpa using MeromorphicOn.divisor_sub_const_self ha
  · intro z hz
    by_contra hn
    have hne:z≠a:=by simpa using hn
    exact hz (MeromorphicOn.divisor_sub_const_of_ne hne)

lemma compactZeroCount_product {K:Set ℂ}(hK:IsCompact K){f g:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f K)(hg:AnalyticOnNhd ℂ g K)
    (hfOrd:∀z∈K,meromorphicOrderAt f z≠⊤)
    (hgOrd:∀z∈K,meromorphicOrderAt g z≠⊤):
    compactZeroCount K (fun z=>f z*g z)=compactZeroCount K f+compactZeroCount K g:=by
  unfold compactZeroCount
  rw [MeromorphicOn.divisor_fun_mul hf.meromorphicOn hg.meromorphicOn hfOrd hgOrd]
  change (∑ᶠz:ℂ,(MeromorphicOn.divisor f K z+MeromorphicOn.divisor g K z))=_
  exact finsum_add_distrib ((MeromorphicOn.divisor f K).finiteSupport hK)
    ((MeromorphicOn.divisor g K).finiteSupport hK)

lemma analytic_linear_order_finite (a z:ℂ):
    meromorphicOrderAt (fun w:ℂ=>w-a) z≠⊤:=by
  by_cases h:z=a
  · subst z
    simpa using (show (1:WithTop ℤ)≠⊤ by simp)
  · have hh:(fun w:ℂ=>w-a) z≠0:=sub_ne_zero.mpr h
    have hA:AnalyticAt ℂ (fun w:ℂ=>w-a) z:=by fun_prop
    rw [hA.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hh]
    simp

lemma compactZeroCount_divide_root {K:Set ℂ}(hK:IsCompact K)
    {f:ℂ→ℂ}(hf:AnalyticOnNhd ℂ f K)
    (hfOrd:∀z∈K,meromorphicOrderAt f z≠⊤)
    {a:ℂ}(ha:a∈K)(hf0:f a=0):
    (∀z∈K,meromorphicOrderAt (dslope f a) z≠⊤)∧
    compactZeroCount K f=1+compactZeroCount K (dslope f a):=by
  have heq:f=(fun z=> (z-a)*dslope f a z):=by
    funext z
    symm
    simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hf0 z
  have hq:∀z∈K,meromorphicOrderAt (dslope f a) z≠⊤:=by
    intro z hz hh
    apply hfOrd z hz
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hh] with w hw
    rw [heq]
    change (w-a)*dslope f a w=0
    rw [hw,mul_zero]
  refine ⟨hq,?_⟩
  conv_lhs=>rw [heq]
  rw [compactZeroCount_product hK (by fun_prop) (hf.dslope a)
    (fun z _=>analytic_linear_order_finite a z) hq,
    compactZeroCount_linear ha]

/-- Exact analytic two-function Bezout on a compact set, with finite
analytic orders of the first function (rather than a hidden Smith
or corona assumption). Divide one actual zero by dslope, and decrease
the genuine nonnegative integer divisor sum by one. -/
theorem actual_compact_analytic_bezout_pair (K:Set ℂ)(hK:IsCompact K)
    (f g:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f K)(hg:AnalyticOnNhd ℂ g K)
    (hfOrd:∀z∈K,meromorphicOrderAt f z≠⊤)
    (hNo:∀z∈K,f z=0→g z≠0):
    ∃A B:ℂ→ℂ, AnalyticOnNhd ℂ A K ∧ AnalyticOnNhd ℂ B K ∧
      ∀z∈K,A z*f z+B z*g z=1:=by
  classical
  generalize hN:(compactZeroCount K f).toNat=N
  induction N using Nat.strong_induction_on generalizing f with
  | ind N ih =>
    by_cases hn:∀z∈K,f z≠0
    · refine ⟨fun z=>(f z)⁻¹,fun _=>0,hf.inv hn,analyticOnNhd_const,?_⟩
      intro z hz
      simp [hn z hz]
    · push_neg at hn
      obtain ⟨a,ha,hfa⟩:=hn
      let q:=dslope f a
      have hqA:AnalyticOnNhd ℂ q K:=hf.dslope a
      obtain ⟨hqOrd,hCount⟩:=compactZeroCount_divide_root hK hf hfOrd ha hfa
      have hlt:(compactZeroCount K q).toNat<N:=by
        have h1:=Int.toNat_of_nonneg (compactZeroCount_nonneg hf)
        have h2:=Int.toNat_of_nonneg (compactZeroCount_nonneg hqA)
        change compactZeroCount K f=1+compactZeroCount K q at hCount
        omega
      have hrel:∀z:ℂ,(z-a)*q z=f z:=by
        intro z
        simpa only [q,smul_eq_mul] using sub_smul_dslope_of_zero hfa z
      have hqNo:∀z∈K,q z=0→g z≠0:=by
        intro z hz hq
        apply hNo z hz
        rw [←hrel z,hq,mul_zero]
      obtain ⟨A,B,hA,hB,hAB⟩:=ih _ hlt q hqA hqOrd hqNo rfl
      let C:ℂ→ℂ:=fun z=>-dslope g a z/(g a)
      let D:ℂ→ℂ:=fun _=>(g a)⁻¹
      have hC:AnalyticOnNhd ℂ C K:= (hg.dslope a).neg.div_const
      have hD:AnalyticOnNhd ℂ D K:=analyticOnNhd_const
      have hga:=hNo a ha hfa
      have hCD:∀z:ℂ,C z*(z-a)+D z*g z=1:=by
        intro z
        have hH:(z-a)*dslope g a z=g z-g a:=by
          simpa only [smul_eq_mul] using sub_smul_dslope g a z
        dsimp [C,D]
        field_simp [hga]
        linear_combination -hH
      refine ⟨fun z=>A z*C z,fun z=>A z*q z*D z+B z*C z*(z-a)+B z*D z*g z,
        hA.mul hC, ((hA.mul hqA).mul hD).add ((hB.mul hC).mul (by fun_prop)) |>.add ((hB.mul hD).mul hg),?_⟩
      intro z hz
      rw [←hrel z]
      calc
        _=(A z*q z+B z*g z)*(C z*(z-a)+D z*g z):=by ring
        _=1:=by rw [hAB z hz,hCD z,one_mul]

lemma compact_analytic_zeroSet_finite {K:Set ℂ}(hK:IsCompact K)
    {f:ℂ→ℂ}(hf:AnalyticOnNhd ℂ f K)
    (hOrd:∀z∈K,meromorphicOrderAt f z≠⊤):
    {z∈K|f z=0}.Finite:=by
  have heq:K∩f ⁻¹' {0}=Function.support (MeromorphicOn.divisor f K):=
    hf.meromorphicNFOn.zero_set_eq_divisor_support (fun z=>hOrd z z.property)
  have hh:(MeromorphicOn.divisor f K).support.Finite:=
    (MeromorphicOn.divisor f K).finiteSupport hK
  change (Function.support (MeromorphicOn.divisor f K)).Finite at hh
  rw [←heq] at hh
  exact hh

def finiteRootLagrange (Z:Finset ℂ)(a:ℂ)(z:ℂ):ℂ:=
  ∏ b∈Z.erase a,(z-b)/(a-b)

lemma finiteRootLagrange_analytic (Z:Finset ℂ)(a:ℂ)(K:Set ℂ):
    AnalyticOnNhd ℂ (finiteRootLagrange Z a) K:=by
  classical
  unfold finiteRootLagrange
  apply Finset.analyticOnNhd_fun_prod
  intro b hb
  exact (analyticOnNhd_id.sub analyticOnNhd_const).div_const

lemma finiteRootLagrange_self (Z:Finset ℂ)(a:ℂ):
    finiteRootLagrange Z a a=1:=by
  classical
  unfold finiteRootLagrange
  apply Finset.prod_eq_one
  intro b hb
  exact div_self (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)

lemma finiteRootLagrange_other (Z:Finset ℂ){a b:ℂ}(hb:b∈Z)(hba:b≠a):
    finiteRootLagrange Z a b=0:=by
  classical
  unfold finiteRootLagrange
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba,hb⟩)
  simp

/-- Finite analytic Bezout with one nowhere-locally-zero component on
a compact K. Interpolate the values of a linear combination on the
actual finite root set, and invoke the proved two-function Bezout.
No uniform H∞/open-disk corona assertion is hidden here. -/
theorem actual_compact_analytic_bezout_family {ι:Type*}[Fintype ι]
    (K:Set ℂ)(hK:IsCompact K)(f:ι→ℂ→ℂ)(hf:∀i,AnalyticOnNhd ℂ (f i) K)
    (i₀:ι)(hOrd:∀z∈K,meromorphicOrderAt (f i₀) z≠⊤)
    (hNo:∀z∈K,∃i,f i z≠0):
    ∃c:ι→ℂ→ℂ,(∀i,AnalyticOnNhd ℂ (c i) K)∧
      ∀z∈K,∑i,c i z*f i z=1:=by
  classical
  let Z:Finset ℂ:=(compact_analytic_zeroSet_finite hK (hf i₀) hOrd).toFinset
  have hZ:∀z:ℂ,z∈Z↔z∈K∧f i₀ z=0:=by
    intro z
    simp [Z]
  let i:ℂ→ι:=fun a=>if ha:a∈Z then Classical.choose (hNo a ((hZ a).1 ha).1) else i₀
  have hi:∀a∈Z,f (i a) a≠0:=by
    intro a ha
    simpa [i,ha] using Classical.choose_spec (hNo a ((hZ a).1 ha).1)
  let L:ℂ→ℂ→ℂ:=fun a z=>finiteRootLagrange Z a z/(f (i a) a)
  have hL:∀a,AnalyticOnNhd ℂ (L a) K:=fun a=>(finiteRootLagrange_analytic Z a K).div_const
  let D:ι→ℂ→ℂ:=fun j z=>∑ a∈Z,if i a=j then L a z else 0
  have hD:∀j,AnalyticOnNhd ℂ (D j) K:=by
    intro j
    unfold D
    apply Finset.analyticOnNhd_fun_sum
    intro a ha
    by_cases h:i a=j
    · simpa only [if_pos h] using hL a
    · simpa only [if_neg h] using (analyticOnNhd_const (v:=(0:ℂ)):AnalyticOnNhd ℂ (fun _:ℂ=>(0:ℂ)) K)
  let g:ℂ→ℂ:=fun z=>∑j,D j z*f j z
  have hg:AnalyticOnNhd ℂ g K:=Finset.analyticOnNhd_fun_sum _ (fun j _=>(hD j).mul (hf j))
  have hgEq:∀z:ℂ,g z=∑a∈Z,L a z*f (i a) z:=by
    intro z
    unfold g D
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single (i a)]
    · simp
    · intro b hb hn
      simp [Ne.symm hn]
    · simp
  have hgOne:∀a∈Z,g a=1:=by
    intro a ha
    rw [hgEq,Finset.sum_eq_single a]
    · simp only [L,finiteRootLagrange_self]
      exact div_mul_cancel₀ 1 (hi a ha)
    · intro b hb hba
      simp [L,finiteRootLagrange_other Z ha (Ne.symm hba)]
    · intro hh;exact (hh ha).elim
  obtain ⟨A,B,hA,hB,hAB⟩:=actual_compact_analytic_bezout_pair K hK (f i₀) g (hf i₀) hg hOrd
    (fun z hz h0=>by rw [hgOne z ((hZ z).2 ⟨hz,h0⟩)];norm_num)
  refine ⟨fun j z=>(if j=i₀ then A z else 0)+B z*D j z,?_ ,?_⟩
  · intro j
    apply AnalyticOnNhd.add _ (hB.mul (hD j))
    by_cases h:j=i₀
    · simpa [h] using hA
    · simpa [h] using (analyticOnNhd_const (v:=(0:ℂ)):AnalyticOnNhd ℂ (fun _:ℂ=>(0:ℂ)) K)
  · intro z hz
    simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    have H:(∑ j:ι,(if j=i₀ then A z else 0)*f j z)=A z*f i₀ z:=by simp
    rw [H]
    exact hAB z hz
end
end R157
