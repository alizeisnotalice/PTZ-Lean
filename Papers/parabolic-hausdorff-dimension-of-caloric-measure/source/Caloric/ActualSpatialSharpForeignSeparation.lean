import Caloric.ActualSpatialSeparation

/-! Sharp actual first differing digit bound retaining the entire tail
rather than losing a factor of two. This recovers the manuscript's
literal foreign-parent separation G=b/ρ−1, required in Lemma8 b₁. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real Finset

lemma cantor_first_digit_exact_tail {b ρ:ℝ} (hb:0 < b) (hρ:0 < ρ) (hρ3:ρ ≤ 1/3)
    (u v:BinaryStream) {i:ℕ} (hBefore:∀ j < i,u j=v j) (hDiff:u i≠v i) :
    b*ρ^i-b*ρ^(i+1)/(1-ρ) ≤ |cantorValue b ρ u-cantorValue b ρ v| := by
  have hρ1 : ρ < 1 := by linarith
  let Tu := ∑' j:ℕ,digit (u (j+(i+1)))*ρ^(j+(i+1))
  let Tv := ∑' j:ℕ,digit (v (j+(i+1)))*ρ^(j+(i+1))
  obtain ⟨hTu0,hTu1⟩ := cantor_tail_bounds hρ.le hρ1 u (i+1)
  obtain ⟨hTv0,hTv1⟩ := cantor_tail_bounds hρ.le hρ1 v (i+1)
  have hDiffTail : |Tu-Tv| ≤ ρ^(i+1)/(1-ρ) := abs_le.2 ⟨by
    change -(ρ^(i+1)/(1-ρ)) ≤ Tu-Tv
    linarith,by change Tu-Tv ≤ ρ^(i+1)/(1-ρ);linarith⟩
  have heU := cantorValue_prefix_tail hρ.le hρ1 b u (i+1)
  have heV := cantorValue_prefix_tail hρ.le hρ1 b v (i+1)
  change cantorValue b ρ u=cantorPrefix b ρ (fun j:Fin (i+1)=>u j)-b*Tu at heU
  change cantorValue b ρ v=cantorPrefix b ρ (fun j:Fin (i+1)=>v j)-b*Tv at heV
  have he : cantorValue b ρ u-cantorValue b ρ v=
      -b*(digit (u i)-digit (v i))*ρ^i-b*(Tu-Tv) := by
    rw [heU,heV]
    linarith [cantorPrefix_diff_first (b:=b) (ρ:=ρ) u v i hBefore]
  have hD : |digit (u i)-digit (v i)|=1 := by
    cases hu:u i <;> cases hv:v i <;> simp_all [digit]
  have hA : |-b*(digit (u i)-digit (v i))*ρ^i|=b*ρ^i := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos hb,hD,mul_one,abs_of_pos (pow_pos hρ _)]
  have hB : |b*(Tu-Tv)| ≤ b*ρ^(i+1)/(1-ρ) := by
    rw [abs_mul,abs_of_pos hb,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hDiffTail hb.le
  have hTriangle : |-b*(digit (u i)-digit (v i))*ρ^i| ≤ 
      |-b*(digit (u i)-digit (v i))*ρ^i-b*(Tu-Tv)|+|b*(Tu-Tv)| := by
    have h := abs_add_le (-b*(digit (u i)-digit (v i))*ρ^i-b*(Tu-Tv)) (b*(Tu-Tv))
    simpa using h
  rw [hA,←he] at hTriangle
  linarith

theorem rescaled_piece_exact_separation {b ρ:ℝ} (hb:0 < b) (hρ:0 < ρ) (hρ3:ρ ≤ 1/3)
    {k:ℕ} {e f:Fin k → Bool} {i:Fin k}
    (hBefore:∀ j:Fin k,j < i → e j=f j) (hDiff:e i≠f i)
    {x y:ℝ} (hx:x∈rescaledCantorPiece b ρ e) (hy:y∈rescaledCantorPiece b ρ f) :
    (b*ρ^(i:ℕ)-b*ρ^((i:ℕ)+1)/(1-ρ))/ρ^(k-1) ≤ |x-y| := by
  obtain ⟨x',⟨u,hu,rfl⟩,rfl⟩ := hx
  obtain ⟨y',⟨v,hv,rfl⟩,rfl⟩ := hy
  have hB (j:ℕ) (hj:j < (i:ℕ)) : u j=v j := by
    let j' : Fin k := ⟨j,hj.trans i.isLt⟩
    have hj' : j' < i := hj
    exact (hu j').trans ((hBefore j' hj').trans (hv j').symm)
  have hD : u (i:ℕ)≠v (i:ℕ) := by
    intro he
    exact hDiff ((hu i).symm.trans (he.trans (hv i)))
  have h := cantor_first_digit_exact_tail hb hρ hρ3 u v hB hD
  rw [←sub_div,abs_div,abs_of_pos (pow_pos hρ _)]
  have h' := div_le_div_of_nonneg_right h (pow_nonneg hρ.le (k-1))
  exact h'


/-- Source exact inter-parent separation. Holds for all genuine points
of both prefix groups, not just chosen representatives. -/
theorem actual_foreign_parent_separation {b ρ:ℝ}(hb:0 < b)(hρ:0 < ρ)(hρ3:ρ ≤ 1/3)
    (hB:b ≤ 1-ρ){k:ℕ}{e f:Fin k → Bool}
    (hParent:∃j:Fin k,(j:ℕ) < k-1∧e j≠f j)
    {x y:ℝ}(hx:x∈rescaledCantorPiece b ρ e)(hy:y∈rescaledCantorPiece b ρ f):
    b/ρ-1 ≤ |x-y| := by
  obtain ⟨j,hj,hD⟩:=hParent
  have hNe:e≠f:=fun he=>hD (congrFun he j)
  obtain ⟨i,hBefore,hDiff⟩:=distinct_prefix_first_diff hNe
  have hi:(i:ℕ) < k-1:=by
    by_contra hn
    have hji:j < i:=by change (j:ℕ) < (i:ℕ);omega
    exact hD (hBefore j hji)
  have hSep:=rescaled_piece_exact_separation hb hρ hρ3 hBefore hDiff hx hy
  have hP:0 < ρ^(k-1):=pow_pos hρ _
  have hp:ρ^(k-1) ≤ ρ^((i:ℕ)+1):=pow_le_pow_of_le_one hρ.le (by linarith) (by omega)
  have hScale:1/ρ ≤ ρ^(i:ℕ)/ρ^(k-1):=by
    apply (div_le_div_iff₀ hρ hP).2
    rw [one_mul,←pow_succ]
    exact hp
  have hC:0 ≤ b*(1-ρ/(1-ρ)):=mul_nonneg hb.le
    (sub_nonneg.mpr ((div_le_one (by linarith :0 < 1-ρ)).2 (by linarith)))
  have hEq:(b*ρ^(i:ℕ)-b*ρ^((i:ℕ)+1)/(1-ρ))/ρ^(k-1)=b*(1-ρ/(1-ρ))*(ρ^(i:ℕ)/ρ^(k-1)):=by
    rw [pow_succ]
    field_simp [hP.ne',ne_of_gt (show 0 < 1-ρ from by linarith)] <;> ring
  rw [hEq] at hSep
  have hMin: b/ρ-1 ≤ b*(1-ρ/(1-ρ))*(1/ρ):=by
    have hRat:b/(1-ρ) ≤ 1:=(div_le_one (by linarith :0 < 1-ρ)).2 hB
    have he:b*(1-ρ/(1-ρ))*(1/ρ)=b/ρ-b/(1-ρ):=by field_simp [hρ.ne',ne_of_gt (show 0 < 1-ρ from by linarith)] <;> ring
    rw [he];linarith
  exact hMin.trans ((mul_le_mul_of_nonneg_left hScale hC).trans hSep)

/-- Tail-filled prefix stream, giving the true extreme points of every
full compact prefix group. -/
def fillPrefix {k:ℕ}(e:Fin k → Bool)(tail:Bool):BinaryStream:=
  fun j=>if hj:j < k then e ⟨j,hj⟩ else tail

lemma fillPrefix_extends {k:ℕ}(e:Fin k → Bool)(tail:Bool)(j:Fin k):fillPrefix e tail j=e j:=by
  unfold fillPrefix;rw [dif_pos j.isLt]

lemma fillPrefix_tail {k:ℕ}(e:Fin k → Bool)(tail:Bool)(j:ℕ):fillPrefix e tail (j+k)=tail:=by
  unfold fillPrefix;rw [dif_neg (by omega)]

lemma actual_prefix_right_endpoint {b ρ:ℝ}(hρ:0 ≤ ρ)(hρ1:ρ < 1){k:ℕ}(e:Fin k → Bool):
    cantorValue b ρ (fillPrefix e false)=cantorPrefix b ρ e := by
  rw [cantorValue_prefix_tail hρ hρ1,show (fun i:Fin k=>fillPrefix e false i)=e from funext (fillPrefix_extends e false)]
  simp_rw [fillPrefix_tail,digit]
  simp

lemma actual_prefix_left_endpoint {b ρ:ℝ}(hρ:0 ≤ ρ)(hρ1:ρ < 1){k:ℕ}(e:Fin k → Bool):
    cantorValue b ρ (fillPrefix e true)=cantorPrefix b ρ e-b*ρ^k/(1-ρ) := by
  rw [cantorValue_prefix_tail hρ hρ1,show (fun i:Fin k=>fillPrefix e true i)=e from funext (fillPrefix_extends e true)]
  simp_rw [fillPrefix_tail,digit,if_true,one_mul,pow_add]
  rw [tsum_mul_right,tsum_geometric_of_lt_one hρ hρ1]
  ring

lemma actual_rescaled_prefix_right_mem {b ρ:ℝ}(hρ:0 < ρ)(hρ1:ρ < 1){k:ℕ}(e:Fin k → Bool):
    rescaledCantorPoint b ρ e∈rescaledCantorPiece b ρ e := by
  refine ⟨cantorValue b ρ (fillPrefix e false),⟨fillPrefix e false,fillPrefix_extends e false,rfl⟩,?_⟩
  rw [actual_prefix_right_endpoint hρ.le hρ1];rfl

/-- Literal lower extreme is a genuine member, not an abstract hull
point that might lie outside the compact Cantor set. -/
lemma actual_rescaled_prefix_left_mem {b ρ:ℝ}(hρ:0 < ρ)(hρ1:ρ < 1){k:ℕ}(hk:0 < k)(e:Fin k → Bool):
    rescaledCantorPoint b ρ e-groupHullWidth b ρ∈rescaledCantorPiece b ρ e := by
  refine ⟨cantorValue b ρ (fillPrefix e true),⟨fillPrefix e true,fillPrefix_extends e true,rfl⟩,?_⟩
  change cantorValue b ρ (fillPrefix e true)/ρ^(k-1)=_
  rw [actual_prefix_left_endpoint hρ.le hρ1,sub_div]
  unfold rescaledCantorPoint groupHullWidth
  have hpow:ρ^k=ρ^(k-1)*ρ:=by conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ]
  rw [hpow]
  field_simp [ne_of_gt (pow_pos hρ (k-1)),ne_of_gt (show 0 < 1-ρ from by linarith)] <;> ring

end Caloric.Actual
