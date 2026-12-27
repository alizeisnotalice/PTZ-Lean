import Caloric.ActualMergedWindows
import Caloric.ActualIntegralTailBound
import Caloric.ActualSurvivorMixture

/-! Exact elapsed-time summation in the literal column estimate.
The endpoints are actual merged right ends, not a discretized clock.
Their true separation is used only to inject into integer elapsed bins.
The weighted short duration integrates the original exponent 27/32. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Real Finset

lemma actual_column_short_power_integral :
    (∫⁻r in Ioc (0:ℝ) 1,ENNReal.ofReal (r^(-9/16:ℝ))*ENNReal.ofReal (r^(-9/32:ℝ)))=32/5 := by
  have hEq:(fun r:ℝ=>ENNReal.ofReal (r^(-9/16:ℝ))*ENNReal.ofReal (r^(-9/32:ℝ)))=ᵐ[volume.restrict (Ioc 0 1)]
      (fun r:ℝ=>ENNReal.ofReal (r^(-27/32:ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [←ENNReal.ofReal_mul (rpow_nonneg hr.1.le _),←rpow_add hr.1]
    norm_num
  have hI : IntegrableOn (fun r:ℝ=>r^(-27/32:ℝ)) (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by norm_num : (-1:ℝ)< -27/32))).1
  have h0:0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun r:ℝ=>r^(-27/32:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact rpow_nonneg hr.1.le _
  rw [lintegral_congr_ae hEq,←ofReal_integral_eq_lintegral_ofReal hI h0,
    ←intervalIntegral.integral_of_le (by norm_num),integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -27/32))]
  norm_num [Real.zero_rpow,ENNReal.ofReal_div_of_pos]

lemma literal_large_delay_tsum :
    (∑' j:ℕ,ENNReal.ofReal ((1+(j:ℝ))^(-19/16:ℝ)))≤ENNReal.ofReal (19/3:ℝ) := by
  let f:ℕ→ℝ:=fun j=>affineDecay 1 1 (19/16) j
  have hf : Summable f:=affineDecay_summable (by norm_num) (by norm_num) (by norm_num)
  have hEq (j:ℕ) : (1+(j:ℝ))^(-19/16:ℝ)=f j := by unfold f affineDecay;congr 1 <;> ring
  simp_rw [hEq]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun j=>affineDecay_nonneg (by norm_num) (by norm_num) (by positivity)) hf]
  apply ENNReal.ofReal_le_ofReal
  rw [←hf.sum_add_tsum_nat_add 1]
  have hTail := (affineDecay_tsum_bounds (c:=1) (P:=1) (a:=19/16)
      (by norm_num) (by norm_num) (by norm_num)).2
  change (∑' n:ℕ,f (n+1))≤1^(1-19/16:ℝ)/(1*(19/16-1)) at hTail
  norm_num at hTail
  have hF:f 0=1 := by norm_num [f,affineDecay]
  simpa only [sum_range_one,hF] using (show f 0+(∑' n:ℕ,f (n+1))≤19/3 by linarith)

theorem separated_large_delays_tsum {ι:Type*}(D:ι→ℝ)(hD:∀i,1≤D i)
    (hSep:∀i j,i≠j→1≤|D i-D j|):
    (∑' i,ENNReal.ofReal ((D i)^(-19/16:ℝ)))≤ENNReal.ofReal (19/3:ℝ) := by
  let J (i:ι):ℕ:=⌊D i-1⌋₊
  have hpos(i:ι):0≤D i-1:=sub_nonneg.2 (hD i)
  have hF(i:ι):(J i:ℝ)≤D i-1:=Nat.floor_le (hpos i)
  have hF1(i:ι):D i-1<(J i:ℝ)+1:=Nat.lt_floor_add_one _
  have hInj:Function.Injective J := by
    intro i j hij
    by_contra hne
    have he:(J i:ℝ)=J j:=by exact_mod_cast hij
    have hi:=hF i
    have hi1:=hF1 i
    rw [he] at hi hi1
    exact (not_lt_of_ge (hSep i j hne)) (abs_lt.2 ⟨by linarith [hF j,hF1 j],by linarith [hF j,hF1 j]⟩)
  calc
    _≤∑'i,ENNReal.ofReal ((1+(J i:ℝ))^(-19/16:ℝ)) := by
      apply tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [hF i]) (by norm_num)
    _≤_ := (tsum_comp_le_tsum_of_injective hInj (fun j:ℕ=>ENNReal.ofReal ((1+(j:ℝ))^(-19/16:ℝ)))).trans literal_large_delay_tsum

theorem separated_short_delays_tsum {ι:Type*}(D:ι→ℝ){h:ℝ}
    (hh:0<h)(hD:∀i,h≤D i∧D i<1)(hSep:∀i j,i≠j→1≤|D i-D j|):
    (∑'i,ENNReal.ofReal ((D i)^(-1/2:ℝ)))≤ENNReal.ofReal (h^(-1/2:ℝ)) := by
  classical
  have hSub:Subsingleton ι := ⟨by
    intro i j
    by_contra hne
    exact (not_lt_of_ge (hSep i j hne)) (abs_lt.2 ⟨by linarith [(hD i).1,(hD j).2],by linarith [(hD i).2,(hD j).1]⟩)⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have hCard:s.card≤1 := Finset.card_le_one_iff.2 (fun _ _=>Subsingleton.elim _ _)
  calc
    _≤∑ i∈s,ENNReal.ofReal (h^(-1/2:ℝ)) := by
      apply sum_le_sum
      intro i hi
      exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hh (hD i).1 (by norm_num))
    _≤_ := by
      rw [sum_const,nsmul_eq_mul]
      have hc:(s.card:ℝ≥0∞)≤1:=by exact_mod_cast hCard
      simpa only [one_mul] using mul_le_mul' hc (le_rfl (a:=ENNReal.ofReal (h^(-1/2:ℝ))))

/-- Summation applies to the genuine merged closures following this
input time. No finite-horizon replacement of the actual full past/future. -/
theorem actual_merged_closure_delay_budget {N:ℕ}(len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)(s h:ℝ)(hh:0<h)
    (hDelay:∀a∈mergedClosureTimes len u,s<a→ h≤a-s):
    (∑' a:{a:ℝ // a∈mergedClosureTimes len u ∧ s<a ∧ a-s<1},
      ENNReal.ofReal ((a.val-s)^(-1/2:ℝ)))≤ENNReal.ofReal (h^(-1/2:ℝ)) ∧
    (∑' a:{a:ℝ // a∈mergedClosureTimes len u ∧ 1≤a-s},
      ENNReal.ofReal ((a.val-s)^(-19/16:ℝ)))≤ENNReal.ofReal (19/3:ℝ) := by
  have hSep {a b:ℝ}(ha:a∈mergedClosureTimes len u)(hb:b∈mergedClosureTimes len u)(hne:a≠b):
      1≤|(a-s)-(b-s)| := by
    rw [show a-s-(b-s)=a-b by ring]
    rcases lt_or_gt_of_ne hne with hab|hba
    · rw [abs_of_neg (sub_neg.2 hab)]
      linarith [mergedClosureTimes_separated len u hLen ha hb hab]
    · rw [abs_of_pos (sub_pos.2 hba)]
      exact mergedClosureTimes_separated len u hLen hb ha hba
  constructor
  · apply separated_short_delays_tsum _ hh
    · intro a; exact ⟨hDelay _ a.property.1 a.property.2.1,a.property.2.2⟩
    · intro a b hn; exact hSep a.property.1 b.property.1 (fun he=>hn (Subtype.ext he))
  · apply separated_large_delays_tsum
    · intro a;exact a.property.2
    · intro a b hn; exact hSep a.property.1 b.property.1 (fun he=>hn (Subtype.ext he))

/-- The exact numerical cost after integrating all short ages and
summing separated endpoints.  The 1 is the probability of late ages;
this lemma does not assert that the actual law has those bounds. -/
theorem actual_column_budget_arithmetic {L h:ℝ}(hL:1≤L)(hh:0<h):
    1+(2^12*h^(-1/2:ℝ)+2^54*L^2*(19/3))*(32/5)≤
      2^60*L^2*(1+h^(-1/2:ℝ)) := by
  have hL2:1≤L^2:=by nlinarith
  have hPow:0≤h^(-1/2:ℝ):=rpow_nonneg hh.le _
  nlinarith [mul_nonneg (sub_nonneg.2 hL2) hPow]

end Caloric.Actual
