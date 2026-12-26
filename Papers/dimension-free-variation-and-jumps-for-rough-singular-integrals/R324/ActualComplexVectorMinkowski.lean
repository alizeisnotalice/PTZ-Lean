import R324.ActualFiniteMinkowski
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
variable {I:Type*}[Fintype I]
def vectorNorm (f:I→Plane→ℂ)(x:Plane):ℝ≥0∞:=(vectorSq f x)^(1/2:ℝ)
lemma vectorNorm_measurable {f:I→Plane→ℂ}(hf:∀i,Measurable (f i)):Measurable (vectorNorm f):=
  (Finset.measurable_sum _ (fun i _=>((hf i).norm.pow_const (2:ℕ)).ennreal_ofReal)).pow_const _
lemma vectorNorm_eq_real (f:I→Plane→ℂ)(x:Plane):vectorNorm f x=ENNReal.ofReal (Real.sqrt (∑i,‖f i x‖^2)):=by
  unfold vectorNorm vectorSq
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
lemma vectorNorm_finset_triangle {J:Type*}(S:Finset J)(f:J→I→Plane→ℂ)(x:Plane):
    vectorNorm (fun i y=>∑j∈S,f j i y) x≤∑j∈S,vectorNorm (f j) x:=by
  simp_rw [vectorNorm_eq_real]
  have hPt:∀i:I,‖∑j∈S,f j i x‖≤∑j∈S,‖f j i x‖:=fun i=>norm_sum_le _ _
  have h1:Real.sqrt (∑i:I,‖∑j∈S,f j i x‖^2)≤Real.sqrt (∑i:I,(∑j∈S,‖f j i x‖)^2):=
    Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hPt i) 2))
  have h2:=finite_l2_triangle (J:=I) S (fun j i=>‖f j i x‖)
  exact (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun j _=>Real.sqrt_nonneg _))
lemma vectorNorm_smul (f:I→Plane→ℂ)(c:ℂ)(x:Plane):
    vectorNorm (fun i y=>c*f i y) x=ENNReal.ofReal ‖c‖*vectorNorm f x:=by
  unfold vectorNorm vectorSq
  simp_rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
  rw [←Finset.mul_sum,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_pow (norm_nonneg _),
    ←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num
def vectorLpNorm (p:ℝ)(f:I→Plane→ℂ):ℝ≥0∞:=(∫⁻x,(vectorSq f x)^(p/2))^(1/p)
lemma vectorLpNorm_eq_positiveMoment {p:ℝ}(hp:1≤p)(f:I→Plane→ℂ):
    vectorLpNorm p f=positiveMoment volume p (vectorNorm f):=by
  unfold vectorLpNorm positiveMoment vectorNorm
  rw [if_pos hp]
  simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
theorem vectorLpNorm_finset_triangle {p:ℝ}(hp:1≤p){J:Type*}(S:Finset J)(f:J→I→Plane→ℂ)
    (hf:∀j i,Measurable (f j i)):
    vectorLpNorm p (fun i y=>∑j∈S,f j i y)≤∑j∈S,vectorLpNorm p (f j):=by
  simp_rw [vectorLpNorm_eq_positiveMoment hp]
  exact (positiveMoment_mono volume (by linarith:0<p) (vectorNorm_finset_triangle S f)).trans
    (positiveMoment_finset_sum volume (by linarith:0<p) S _ (fun j=>vectorNorm_measurable (hf j)))
lemma vectorLpNorm_smul {p:ℝ}(hp:1≤p)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i))(c:ℂ):
    vectorLpNorm p (fun i y=>c*f i y)=ENNReal.ofReal ‖c‖*vectorLpNorm p f:=by
  simp_rw [vectorLpNorm_eq_positiveMoment hp]
  rw [show vectorNorm (fun i y=>c*f i y)=(fun x=>ENNReal.ofReal ‖c‖*vectorNorm f x) from funext (vectorNorm_smul f c)]
  rw [positiveMoment_mul_const volume (by linarith:0<p) _ (vectorNorm_measurable hf),min_eq_left hp,ENNReal.rpow_one]
end
end R324
