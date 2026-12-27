import Caloric.ActualAbsorbingCantor

/-! Literal spatial pieces and their separation at level k, in
units of λ_k=ρ^(k−1). A first differing digit controls the actual
points, not only the chosen right endpoints. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real Finset

def rescaledCantorPiece {k:ℕ} (b ρ:ℝ) (e:Fin k→Bool) : Set ℝ :=
  (fun x:ℝ=>x/ρ^(k-1)) '' cantorPiece b ρ e
def rescaledCantorPoint {k:ℕ} (b ρ:ℝ) (e:Fin k→Bool) : ℝ :=
  cantorPrefix b ρ e/ρ^(k-1)
def groupHullWidth (b ρ:ℝ) : ℝ := b*ρ/(1-ρ)

lemma cantorPrefix_diff_first {b ρ:ℝ} (u v:BinaryStream) (i:ℕ)
    (hBefore:∀ j< i,u j=v j) :
    cantorPrefix b ρ (fun j:Fin (i+1)=>u j)-
      cantorPrefix b ρ (fun j:Fin (i+1)=>v j)=
      -b*(digit (u i)-digit (v i))*ρ^i := by
  unfold cantorPrefix
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]
  have hEq : (∑ j:Fin i,digit (u j)*ρ^(j:ℕ))=
      ∑ j:Fin i,digit (v j)*ρ^(j:ℕ) := by
    apply sum_congr rfl
    intro j hj
    rw [hBefore j j.isLt]
  rw [hEq]
  ring

lemma cantor_first_digit_separation {b ρ:ℝ} (hb:0<b) (hρ:0<ρ) (hρ3:ρ≤1/3)
    (u v:BinaryStream) {i:ℕ} (hBefore:∀ j< i,u j=v j) (hDiff:u i≠v i) :
    b*ρ^i/2≤|cantorValue b ρ u-cantorValue b ρ v| := by
  have hρ1 : ρ<1 := by linarith
  let Tu := ∑' j:ℕ,digit (u (j+(i+1)))*ρ^(j+(i+1))
  let Tv := ∑' j:ℕ,digit (v (j+(i+1)))*ρ^(j+(i+1))
  obtain ⟨hTu0,hTu1⟩ := cantor_tail_bounds hρ.le hρ1 u (i+1)
  obtain ⟨hTv0,hTv1⟩ := cantor_tail_bounds hρ.le hρ1 v (i+1)
  have hDiffTail : |Tu-Tv|≤ρ^(i+1)/(1-ρ) := abs_le.2 ⟨by
    change -(ρ^(i+1)/(1-ρ))≤Tu-Tv
    linarith,by change Tu-Tv≤ρ^(i+1)/(1-ρ);linarith⟩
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
  have hB : |b*(Tu-Tv)|≤b*ρ^(i+1)/(1-ρ) := by
    rw [abs_mul,abs_of_pos hb,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hDiffTail hb.le
  have hRatio : ρ/(1-ρ)≤1/2 := (div_le_iff₀ (by linarith : 0<1-ρ)).2 (by linarith)
  have hTail : b*ρ^(i+1)/(1-ρ)≤b*ρ^i/2 := by
    rw [pow_succ,←mul_assoc,mul_div_assoc,mul_div_assoc]
    convert mul_le_mul_of_nonneg_left hRatio (by positivity : 0≤b*ρ^i) using 1 <;> ring
  have hTriangle : |-b*(digit (u i)-digit (v i))*ρ^i|≤
      |-b*(digit (u i)-digit (v i))*ρ^i-b*(Tu-Tv)|+|b*(Tu-Tv)| := by
    have h := abs_add_le (-b*(digit (u i)-digit (v i))*ρ^i-b*(Tu-Tv)) (b*(Tu-Tv))
    simpa using h
  rw [hA,←he] at hTriangle
  linarith

theorem rescaled_piece_separation {b ρ:ℝ} (hb:0<b) (hρ:0<ρ) (hρ3:ρ≤1/3)
    {k:ℕ} {e f:Fin k→Bool} {i:Fin k}
    (hBefore:∀ j:Fin k,j< i→e j=f j) (hDiff:e i≠f i)
    {x y:ℝ} (hx:x∈rescaledCantorPiece b ρ e) (hy:y∈rescaledCantorPiece b ρ f) :
    b*ρ^(i:ℕ)/(2*ρ^(k-1))≤|x-y| := by
  obtain ⟨x',⟨u,hu,rfl⟩,rfl⟩ := hx
  obtain ⟨y',⟨v,hv,rfl⟩,rfl⟩ := hy
  have hB (j:ℕ) (hj:j<(i:ℕ)) : u j=v j := by
    let j' : Fin k := ⟨j,hj.trans i.isLt⟩
    have hj' : j'< i := hj
    exact (hu j').trans ((hBefore j' hj').trans (hv j').symm)
  have hD : u (i:ℕ)≠v (i:ℕ) := by
    intro he
    exact hDiff ((hu i).symm.trans (he.trans (hv i)))
  have h := cantor_first_digit_separation hb hρ hρ3 u v hB hD
  rw [←sub_div,abs_div,abs_of_pos (pow_pos hρ _)]
  have h' := div_le_div_of_nonneg_right h (pow_nonneg hρ.le (k-1))
  rw [div_div] at h'
  exact h'

lemma rescaled_piece_box {b ρ:ℝ} (hb:0≤b) (hρ:0<ρ) (hρ1:ρ<1)
    {k:ℕ} (hk:0<k) (e:Fin k→Bool) :
    rescaledCantorPiece b ρ e⊆
      Icc (rescaledCantorPoint b ρ e-groupHullWidth b ρ) (rescaledCantorPoint b ρ e) := by
  rintro x ⟨z,hz,rfl⟩
  have hz' := cantorPiece_subset_box hb hρ.le hρ1 e hz
  have hD : 0<ρ^(k-1) := pow_pos hρ _
  have he : (b*ρ^k/(1-ρ))/ρ^(k-1)=groupHullWidth b ρ := by
    have hK : k=(k-1)+1 := by omega
    have heK : ρ^k=ρ^(k-1)*ρ := by conv_lhs => rw [hK,pow_succ]
    rw [heK]
    unfold groupHullWidth
    field_simp [hD.ne',ne_of_gt (sub_pos.2 hρ1)] <;> ring
  have hl := div_le_div_of_nonneg_right hz'.1 hD.le
  have hu := div_le_div_of_nonneg_right hz'.2 hD.le
  change _≤_∧_≤_
  unfold rescaledCantorPoint
  rw [sub_div,he] at hl
  exact ⟨hl,hu⟩

theorem rescaled_piece_diameter_bound {b ρ:ℝ} (hb:0≤b) (hρ:0<ρ) (hρ1:ρ<1)
    {k:ℕ} (hk:0<k) {e:Fin k→Bool} {x y:ℝ}
    (hx:x∈rescaledCantorPiece b ρ e) (hy:y∈rescaledCantorPiece b ρ e) :
    |x-y|≤groupHullWidth b ρ := by
  have h1 := rescaled_piece_box hb hρ hρ1 hk e hx
  have h2 := rescaled_piece_box hb hρ hρ1 hk e hy
  exact abs_le.2 ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem distinct_prefix_first_diff {k:ℕ} {e f:Fin k→Bool} (h:e≠f) :
    ∃ i:Fin k,(∀ j:Fin k,j< i→e j=f j)∧e i≠f i := by
  classical
  have hN : ∃ n:ℕ,∃ hn:n<k,e ⟨n,hn⟩≠f ⟨n,hn⟩ := by
    by_contra h0
    push_neg at h0
    exact h (funext fun i=>h0 i i.isLt)
  let n := Nat.find hN
  obtain ⟨hn,hDiff⟩ := Nat.find_spec hN
  refine ⟨⟨n,hn⟩,?_,hDiff⟩
  intro j hj
  by_contra hh
  exact (Nat.find_min' hN ⟨j.isLt,hh⟩).not_gt hj

theorem rescaled_same_last_spacing {b ρ:ℝ} (hb:0<b) (hρ:0<ρ) (hρ3:ρ≤1/3)
    (hbρ:2*ρ≤b) {k:ℕ} (hk:0<k) {e f:Fin k→Bool} (hef:e≠f)
    (hLast:e ⟨k-1,by omega⟩=f ⟨k-1,by omega⟩)
    {x y:ℝ} (hx:x∈rescaledCantorPiece b ρ e) (hy:y∈rescaledCantorPiece b ρ f) :
    1≤|x-y| := by
  obtain ⟨i,hB,hD⟩ := distinct_prefix_first_diff hef
  have hi : (i:ℕ)<k-1 := by
    by_contra hn
    have hEq : i=⟨k-1,by omega⟩ := Fin.ext (by change (i:ℕ)=k-1;omega)
    exact hD (hEq.symm ▸ hLast)
  have h1 := rescaled_piece_separation hb hρ hρ3 hB hD hx hy
  have hp : ρ^(k-1)≤ρ^((i:ℕ)+1) := by
    exact pow_le_pow_of_le_one hρ.le (by linarith) (by omega)
  have hP : 0<ρ^(k-1) := pow_pos hρ _
  have hR : 2*ρ^(k-1)≤b*ρ^(i:ℕ) := by
    calc
      _≤2*ρ^((i:ℕ)+1) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _=(2*ρ)*ρ^(i:ℕ) := by rw [pow_succ];ring
      _≤_ := mul_le_mul_of_nonneg_right hbρ (pow_nonneg hρ.le _)
  exact ((le_div_iff₀ (by positivity : 0<2*ρ^(k-1))).2 (by simpa using hR)).trans h1

end Caloric.Actual
