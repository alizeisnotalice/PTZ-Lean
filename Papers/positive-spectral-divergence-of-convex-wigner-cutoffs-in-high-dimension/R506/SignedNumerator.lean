import R506.GroupBound
import R506.Rademacher
open MeasureTheory Set Complex
open scoped BigOperators
noncomputable section
namespace PTZ.R506
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "V" => Phase d

def states (m:ι→V) : Option ι→V
 | none=>0
 | some i=>(2:ℝ) • m i

def psi (m:ι→V) (b:ℝ) (s:Signs ι) :=
  packetSum (weight s b) (posProj ∘ states m) (freqProj ∘ states m)

theorem psi_real_expand (m:ι→V) (b:ℝ) (s:Signs ι) (z:V) :
    (wigner (psi m b s) (psi m b s) (posProj z) (freqProj z)).re =
    form (weight s b) (fun i j=> pairDensity (states m i) (states m j) z) := by
  rw [psi,wigner_sum]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,Complex.mul_im,add_zero]
  rfl

theorem psi_signed_expand (m:ι→V) (b:ℝ) (s:Signs ι) {K:Set V} {R:ℝ}
    (hK:K ⊆ Metric.closedBall 0 R) : signedCutoff K (psi m b s) =
     form (weight s b) (fun i j=>∫ z in K, pairDensity (states m i) (states m j) z) := by
  unfold signedCutoff
  simp_rw [psi_real_expand,form]
  have hg (i j:Option ι) : IntegrableOn
     (fun z=>weight s b i * weight s b j * pairDensity (states m i) (states m j) z) K :=
    (((density_cont _ _).continuousOn.integrableOn_compact (μ:=(volume:Measure V))
      (isCompact_closedBall 0 R)).mono_set hK).const_mul _
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hg i j))]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finset_sum _ (fun j _=>hg i j)]
  simp_rw [integral_const_mul]

theorem signed_packet_sum_gain (R h b:ℝ) (m:ι→V) (u:ι→κ→V)
    (hd:Pairwise (fun i j=> Disjoint (capGroup R h u i) (capGroup R h u j))) :
    -(Fintype.card (Signs ι):ℝ) * (∑ i, (∫ z in capGroup R h u i, pairDensity 0 ((2:ℝ) • m i) z)*b) ≤
      ∑ s:Signs ι, signedCutoff (selectedBody R h u s) (psi m b s) := by
  let B (i j:Option ι) := ∫ z in Metric.closedBall 0 R, pairDensity (states m i) (states m j) z
  let D (i j:Option ι) (t:ι) := ∫ z in capGroup R h u t, pairDensity (states m i) (states m j) z
  have hdel (s:Signs ι) (i j:Option ι) :
      afterDeletion (B i j) (D i j) s = ∫ z in selectedBody R h u s,
        pairDensity (states m i) (states m j) z :=
    (integral_selected _ _ _ _ hd _ ((density_cont _ _).continuousOn.integrableOn_compact
      (μ:=(volume:Measure V)) (isCompact_closedBall 0 R))).symm
  have ht := signed_form_gain b B D
    (fun s i=>by simp only [hdel]; simp_rw [density_symmetric (states m none) (states m (some i))])
    (fun s i=>by rw [hdel]; exact integral_nonneg fun z=> density_diagonal _ _)
  simp_rw [hdel] at ht
  simp_rw [fun s:Signs ι=>psi_signed_expand m b s
    (K:=selectedBody R h u s) (R:=R) (Set.inter_subset_left)]
  exact ht
end PTZ.R506
