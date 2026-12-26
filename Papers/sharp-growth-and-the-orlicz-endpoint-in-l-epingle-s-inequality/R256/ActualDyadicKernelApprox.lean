import R256.ActualBinaryMeasure
import R256.ActualBinaryBlock
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.EquivFin

/-! Genuine dyadic transition probability approximation by integer
counts and explicit finite cardinality equivalences. No assumption
that the probabilities in the original finite tree are dyadic. -/
namespace R256.Actual
open Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {α:Type*} [Fintype α] [DecidableEq α]

theorem actual_integer_probability_counts (q:α→ℝ) (a0:α) (B:ℕ) (hB:0<B)
    (hq:∀ a,0≤q a) (hs:∑ a:α,q a=1) :
    ∃ c:α→ℕ,(∑ a:α,c a)=B ∧
      ∀ a,|(c a:ℝ)/(B:ℝ)-q a|≤(Fintype.card α:ℝ)/(B:ℝ) := by
  let S:=Finset.univ.erase a0
  let f:=fun a:α=>⌊(B:ℝ)*q a⌋₊
  let T:=∑ a∈S,f a
  have hBr : 0<(B:ℝ) := by exact_mod_cast hB
  have hf (a:α) : (f a:ℝ)≤(B:ℝ)*q a := Nat.floor_le (mul_nonneg hBr.le (hq a))
  have hfU (a:α) : (B:ℝ)*q a<(f a:ℝ)+1 := Nat.lt_floor_add_one _
  have hsumq : (∑ a∈S,q a)+q a0=1 := by
    dsimp [S]
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ a0),hs]
  have hTr : (T:ℝ)≤B := by
    dsimp [T]
    push_cast
    calc
      _≤∑ a∈S,(B:ℝ)*q a := Finset.sum_le_sum (fun a _=>hf a)
      _=(B:ℝ)*(∑ a∈S,q a) := (Finset.mul_sum ..).symm
      _≤B := by nlinarith [mul_nonneg hBr.le (hq a0),hsumq]
  have hT : T≤B := by exact_mod_cast hTr
  let c := fun a:α=>if a=a0 then B-T else f a
  have hcs : (∑ a∈S,c a)=T := by
    dsimp [T]
    apply Finset.sum_congr rfl
    intro a ha
    exact if_neg (Finset.ne_of_mem_erase ha)
  have hc : (∑ a:α,c a)=B := by
    rw [←Finset.sum_erase_add Finset.univ c (Finset.mem_univ a0)]
    change (∑ a∈S,c a)+c a0=B
    rw [hcs,show c a0=B-T by simp [c],Nat.add_sub_of_le hT]
  have hcR : (∑ a:α,(c a:ℝ)/(B:ℝ))=1 := by
    rw [←Finset.sum_div,←Nat.cast_sum,hc]
    exact div_self hBr.ne'
  have hother (a:α) (ha:a≠a0) : 0≤q a-(c a:ℝ)/(B:ℝ) ∧
      q a-(c a:ℝ)/(B:ℝ)≤1/(B:ℝ) := by
    rw [show c a=f a by exact if_neg ha]
    constructor
    · apply sub_nonneg.mpr
      exact (div_le_iff₀ hBr).mpr (by simpa [mul_comm] using hf a)
    · apply (le_div_iff₀ hBr).mpr
      rw [sub_mul,div_mul_cancel₀ _ hBr.ne']
      linarith [hfU a]
  have hcard : (S.card:ℝ)≤Fintype.card α := by
    exact_mod_cast (Finset.card_le_univ S)
  have hcardpos : 1≤(Fintype.card α:ℝ) := by
    haveI : Nonempty α:=⟨a0⟩
    exact_mod_cast Fintype.card_pos
  refine ⟨c,hc,?_⟩
  intro a
  by_cases ha:a=a0
  · subst a
    have hs' : (∑ a∈S,(c a:ℝ)/(B:ℝ))+(c a0:ℝ)/(B:ℝ)=1 := by
      dsimp [S]
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ a0),hcR]
    have he : (c a0:ℝ)/(B:ℝ)-q a0=∑ a∈S,(q a-(c a:ℝ)/(B:ℝ)) := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [he,abs_of_nonneg (Finset.sum_nonneg (fun a ha=>(hother a (Finset.ne_of_mem_erase ha)).1))]
    calc
      _≤∑ a∈S,(1:ℝ)/(B:ℝ) := Finset.sum_le_sum (fun a ha=>(hother a (Finset.ne_of_mem_erase ha)).2)
      _=(S.card:ℝ)/(B:ℝ) := by simp; ring
      _≤_ := div_le_div_of_nonneg_right hcard hBr.le
  · rw [abs_sub_comm,abs_of_nonneg (hother a ha).1]
    exact (hother a ha).2.trans (div_le_div_of_nonneg_right hcardpos hBr.le)

theorem actual_binary_decoder_counts (L:ℕ) (c:α→ℕ) (a0:α)
    (hc:∑ a:α,c a=2^L) :
    ∃ d:List Bool→α,∀ a,binaryProbability L (fun p=>d p=a)=(c a:ℝ)/(2:ℝ)^L := by
  let e : BinaryLeaf L ≃ (Σ a:α,Fin (c a)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_congr (Equiv.vectorEquivFin Bool L),Fintype.card_fun,hc])
  let d:=fun p:List Bool=>if h:p.length=L then (e ⟨p,h⟩).1 else a0
  refine ⟨d,?_⟩
  intro a
  rw [binaryProbability,binaryAverage_eq_sum]
  congr 1
  calc
    _=∑ j:(Σ b:α,Fin (c b)),if j.1=a then (1:ℝ) else 0 := by
      apply Fintype.sum_equiv e
      intro p
      simp [d,p.property]
    _=∑ b:α,∑ j:Fin (c b),if b=a then (1:ℝ) else 0 := Fintype.sum_sigma _
    _=c a := by simp

theorem actual_binary_kernel_approx (q:List α→α→ℝ) (a0:α)
    (hq:∀ w a,0≤q w a) (hs:∀ w,∑ a:α,q w a=1) :
    ∃ d:ℕ→List α→List Bool→α,∀ w a,
      Tendsto (fun L=>binaryKernel (L+1) (d L) w a) atTop (𝓝 (q w a)) := by
  have H (L:ℕ) (w:List α) : ∃ d:List Bool→α,∀ a,
      |binaryProbability (L+1) (fun p=>d p=a)-q w a|≤(Fintype.card α:ℝ)/(2:ℝ)^(L+1) := by
    obtain ⟨c,hc,herr⟩ := actual_integer_probability_counts (q w) a0 (2^(L+1)) (by positivity) (hq w) (hs w)
    obtain ⟨d,hd⟩ := actual_binary_decoder_counts (L+1) c a0 hc
    refine ⟨d,fun a=>?_⟩
    rw [hd]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using herr a
  choose d hd using H
  refine ⟨d,fun w a=>?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq,binaryKernel]
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) (Eventually.of_forall (fun L=>hd L w a))
  have hgeo : Tendsto (fun L:ℕ=>(1/2:ℝ)^L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have H' := (tendsto_const_nhds (x:=(Fintype.card α:ℝ)/2)).mul hgeo
  convert H' using 2
  · simp [pow_succ,div_pow]
    field_simp <;> simp [mul_comm]
  · simp

end
end R256.Actual
