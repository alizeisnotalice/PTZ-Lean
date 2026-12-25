import R17.BallBandGradient

namespace R17
open Finset Real
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000

variable {d:ℕ} (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)

def coeff0 (v:X d):ℝ := (@inner ℝ _ _ (e i0) (v))-1/2
def coeffPlus (v:X d) (i:Fin d):ℝ :=
  1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) (v))/2
def coeffMinus (v:X d) (i:Fin d):ℝ :=
  1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) (v))/2

lemma orthonormal_sum_erase {d:ℕ} (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (v:X d) :
    (@inner ℝ _ _ (e i0) (v)) • e i0 + (∑ i ∈ univ.erase i0,(@inner ℝ _ _ (e i) (v)) • e i) = v := by
  rw [add_comm,sum_erase_add _ _ (mem_univ i0),e.sum_repr']

/-- Actual Euclidean cone decomposition from paper §3 (all finite d≥2).
No sign hypothesis is needed for the algebraic reconstruction. -/
theorem direction_decomposition (hd:2≤d) (v:X d) :
    coeff0 e i0 v • e i0+
      ∑ i ∈ univ.erase i0,
        (coeffPlus e v i • (e i0+e i)+coeffMinus e v i • (e i0-e i)) = v := by
  have hd1 : (d:ℝ)-1≠0 := by
    have h : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
    linarith
  have hterm (i:Fin d) :
      coeffPlus e v i • (e i0+e i)+coeffMinus e v i • (e i0-e i)=
      (1/(2*((d:ℝ)-1))) • e i0+(@inner ℝ _ _ (e i) (v)) • e i := by
    let A:ℝ:=coeffPlus e v i
    let B:ℝ:=coeffMinus e v i
    have ha : A+B=1/(2*((d:ℝ)-1)) := by
      change (1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2)+
        (1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2)=_
      field_simp [hd1] <;> ring
    have hb : A-B=(@inner ℝ _ _ (e i) v) := by
      change (1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2)-
        (1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2)=_
      ring
    change A • (e i0+e i)+B • (e i0-e i)=_
    rw [←ha,←hb,add_smul,sub_smul,smul_add,smul_sub]
    abel
  simp_rw [hterm]
  rw [sum_add_distrib,sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have hc : ((univ.erase i0).card:ℝ) = (d:ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ i0), card_univ,Fintype.card_fin,Nat.cast_sub]
    · norm_num
    · omega
  rw [hc]
  have hhalf : ((d:ℝ)-1)*(1/(2*((d:ℝ)-1)))=1/2 := by field_simp <;> ring
  rw [hhalf,←add_assoc,←add_smul]
  simp only [coeff0,sub_add_cancel]
  exact orthonormal_sum_erase e i0 v

/-- Nonnegative coefficients in the prescribed small cone, including the
constant in the actual source (‖v−n‖ ≤3/(32d)). -/
theorem direction_coefficients_nonneg (hd:2≤d) {v:X d}
    (hclose:‖v-e i0‖≤3/(32*(d:ℝ))) :
    0≤coeff0 e i0 v ∧ ∀ i≠i0,0≤coeffPlus e v i ∧ 0≤coeffMinus e v i := by
  have hd' : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hdp : 0<(d:ℝ):=by linarith
  have hdm : 0<(d:ℝ)-1:=by linarith
  have H (i:Fin d) : |(@inner ℝ _ _ (e i) (v-e i0))|≤3/(32*(d:ℝ)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.orthonormal.norm_eq_one i,one_mul]
    exact hclose
  have hn : (@inner ℝ _ _ (e i0) (e i0))=1 := by rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one];norm_num
  have h0:=H i0
  rw [inner_sub_right,hn] at h0
  have hnum : 3/(32*(d:ℝ))≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<32*(d:ℝ))).mpr
    linarith
  constructor
  · change 0≤(@inner ℝ _ _ (e i0) v)-1/2
    linarith only [(abs_le.mp h0).1,hnum]
  intro i hi
  have hzi : (@inner ℝ _ _ (e i) (e i0))=0 := e.orthonormal.inner_eq_zero hi
  have h1:=H i
  rw [inner_sub_right,hzi,sub_zero] at h1
  have hc : 3/(32*(d:ℝ)) /2≤1/(4*((d:ℝ)-1)) := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  constructor
  · change 0≤1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2
    linarith only [(abs_le.mp h1).1,hc]
  · change 0≤1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2
    linarith only [(abs_le.mp h1).2,hc]

end
end R17
