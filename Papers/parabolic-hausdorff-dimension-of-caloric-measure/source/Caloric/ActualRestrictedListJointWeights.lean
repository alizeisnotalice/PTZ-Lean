import Caloric.ActualRestrictedListJointTransport
import Caloric.ActualListJointWeights

/-! Exactly same physical time-age weights on the selected label space. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

variable {E:Type*}[Fintype E][Nonempty E][MeasurableSpace E][DiscreteMeasurableSpace E]

def restrictedJointAge {n:ℕ}(B:ℕ)(γ:ℝ)(y:RestrictedListOutput n E):ℝ≥0∞:=
  jointActualAgeWeight (normalizedListLength B (n+1))
    (fun w:ClockEnvironment n=>normalizedListOnset B (n+1) (listPhaseAssembly w)) γ (y.1,y.2.1)

lemma restrictedJointAge_measurable {n:ℕ}(B:ℕ)(γ:ℝ):Measurable (restrictedJointAge (n:=n) (E:=E) B γ):=
  (jointActualAgeWeight_measurable _ _ (fun j i=>((normalizedListOnset_continuous B (n+1) j i).comp
    (listPhaseAssembly_continuous n)).measurable) γ).comp (measurable_fst.prodMk measurable_snd.fst)

def restrictedJointRowMajorant {n:ℕ}(B:ℕ)(y:RestrictedListOutput n E):ℝ≥0∞:=
  ENNReal.ofReal (2^60*(√(normalizedListScale B (n+1):ℝ))^2)*restrictedJointAge B (9/16) y

lemma restrictedJointRowMajorant_measurable {n:ℕ}(B:ℕ):Measurable (restrictedJointRowMajorant (n:=n) (E:=E) B):=
  measurable_const.mul (restrictedJointAge_measurable B (9/16))

lemma restrictedJointRowMajorant_finite {n:ℕ}(B:ℕ)(y:RestrictedListOutput n E):restrictedJointRowMajorant B y≠⊤:=by
  unfold restrictedJointRowMajorant restrictedJointAge
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (jointActualAgeWeight_finite _ _ _ _)

lemma restrictedJointAge_half {n:ℕ}(B:ℕ)(y:RestrictedListOutput n E):
    (restrictedJointAge B (9/16) y)^(1/2:ℝ)=restrictedJointAge B (9/32) y := by
  unfold restrictedJointAge jointActualAgeWeight
  split_ifs with h
  · exact ENNReal.zero_rpow_of_pos (by norm_num)
  · let r:ℝ:=(jointCappedAge (normalizedListLength B (n+1))
          (fun w:ClockEnvironment n=>normalizedListOnset B (n+1) (listPhaseAssembly w))
          (y.1,y.2.1)).toReal
    have hr:0≤r:=ENNReal.toReal_nonneg
    change (ENNReal.ofReal (r^(-(9/16:ℝ))))^(1/2:ℝ)=ENNReal.ofReal (r^(-(9/32:ℝ)))
    calc
      _=ENNReal.ofReal ((r^(-(9/16:ℝ)))^(1/2:ℝ)):=
        (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr (-(9/16))) (by norm_num :0≤(1/2:ℝ)))
      _=_:=by rw [←Real.rpow_mul hr];congr 1;ring

lemma restrictedJointRowMajorant_half {n:ℕ}(B:ℕ)(y:RestrictedListOutput n E):
    (restrictedJointRowMajorant B y)^(1/2:ℝ)=
      ENNReal.ofReal (2^30*√(normalizedListScale B (n+1):ℝ))*restrictedJointAge B (9/32) y := by
  let L:=√(normalizedListScale B (n+1):ℝ)
  have hL:0≤L:=sqrt_nonneg _
  change (ENNReal.ofReal (2^60*L^2)*restrictedJointAge B (9/16) y)^(1/2:ℝ)=_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),restrictedJointAge_half]
  have he:(ENNReal.ofReal (2^60*L^2))^(1/2:ℝ)=ENNReal.ofReal (2^30*L):=by
    calc
      _=ENNReal.ofReal ((2^60*L^2)^(1/2:ℝ)):=
        (ENNReal.ofReal_rpow_of_nonneg (by positivity :0≤(2:ℝ)^60*L^2) (by norm_num :0≤(1/2:ℝ)))
      _=_:=by
        rw [←sqrt_eq_rpow (2^60*L^2),sqrt_mul (by positivity :0≤(2:ℝ)^60),sqrt_sq hL]
        rw [show (2:ℝ)^60=((2:ℝ)^30)^2 by ring,sqrt_sq (by positivity)]
  rw [he]

end Caloric.Actual
