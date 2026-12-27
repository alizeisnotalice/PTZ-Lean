import Caloric.ActualSpatialCounting

/-! Actual dyadic Cantor subpiece covers within each rescaled group,
with centers belonging to that group. Cardinal ≤4 v^(-1/8) as in
the source, for all 0<v≤1. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real Finset

def prefixAppend {k j:ℕ} (e:Fin k→Bool) (f:Fin j→Bool) : Fin (k+j)→Bool :=
  fun i=>if h:(i:ℕ)<k then e ⟨i,h⟩ else f ⟨(i:ℕ)-k,by omega⟩

def prefixFill {k:ℕ} (e:Fin k→Bool) : BinaryStream :=
  fun n=>if h:n<k then e ⟨n,h⟩ else false

lemma cantorPrefix_fill_eq {k:ℕ} {b ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (e:Fin k→Bool) :
    cantorValue b ρ (prefixFill e)=cantorPrefix b ρ e := by
  rw [cantorValue_prefix_tail hρ hρ1 b (prefixFill e) k]
  have hp : (fun i:Fin k=>prefixFill e i)=e := by
    funext i
    simp [prefixFill,i.isLt]
  rw [hp]
  have hTail : (∑' i:ℕ,digit (prefixFill e (i+k))*ρ^(i+k))=0 := by
    have he : (fun i:ℕ=>digit (prefixFill e (i+k))*ρ^(i+k))=fun _=>0 := by
      funext i
      simp [prefixFill,digit,show ¬i+k<k by omega]
    rw [he,tsum_zero]
  rw [hTail,mul_zero,sub_zero]

lemma prefixAppend_fill_group {k j:ℕ} (e:Fin k→Bool) (f:Fin j→Bool)
    {b ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) :
    cantorPrefix b ρ (prefixAppend e f)∈cantorPiece b ρ e := by
  refine ⟨prefixFill (prefixAppend e f),?_,cantorPrefix_fill_eq hρ hρ1 _⟩
  intro i
  simp [prefixFill,prefixAppend,i.isLt,show (i:ℕ)<k+j by omega]

def subpieceCenters {k j:ℕ} (b ρ:ℝ) (e:Fin k→Bool) : Finset ℝ :=
  univ.image (fun f:Fin j→Bool=>cantorPrefix b ρ (prefixAppend e f)/ρ^(k-1))

lemma subpieceCenters_card {k j:ℕ} (b ρ:ℝ) (e:Fin k→Bool) :
    (subpieceCenters (j:=j) b ρ e).card≤2^j := by
  unfold subpieceCenters
  exact (card_image_le).trans_eq (by simp [Fintype.card_fun])

lemma subpieceCenters_in_group {k j:ℕ} {b ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    (e:Fin k→Bool) :
    ↑(subpieceCenters (j:=j) b ρ e)⊆rescaledCantorPiece b ρ e := by
  intro c hc
  obtain ⟨f,hf,rfl⟩ := mem_image.1 hc
  exact ⟨_,prefixAppend_fill_group e f hρ hρ1,rfl⟩

lemma explicit_subpiece_cover {k j:ℕ} (hk:0<k) {b ρ:ℝ}
    (hb:0≤b) (hρ:0<ρ) (hρ1:ρ<1) (e:Fin k→Bool) {x:ℝ}
    (hx:x∈rescaledCantorPiece b ρ e) :
    ∃ c∈subpieceCenters (j:=j) b ρ e,|x-c|≤groupHullWidth b ρ*ρ^j := by
  obtain ⟨x',⟨u,hu,rfl⟩,rfl⟩ := hx
  let f (i:Fin j) := u (k+i.val)
  let E := prefixAppend e f
  let c := cantorPrefix b ρ E/ρ^(k-1)
  have hC : c∈subpieceCenters (j:=j) b ρ e :=
    mem_image.2 ⟨f,mem_univ _,rfl⟩
  have he : (fun i:Fin (k+j)=>u i)=E := by
    funext i
    unfold E prefixAppend
    by_cases hi:(i:ℕ)<k
    · rw [dif_pos hi]
      exact hu ⟨i,hi⟩
    · rw [dif_neg hi]
      change u i.val=u (k+(i.val-k))
      rw [Nat.add_sub_of_le (le_of_not_gt hi)]
  rw [cantorValue_prefix_tail hρ.le hρ1 b u (k+j),he]
  refine ⟨c,hC,?_⟩
  unfold c
  rw [←sub_div,sub_sub_cancel_left,abs_div,abs_neg,abs_of_pos (pow_pos hρ _)]
  obtain ⟨hT0,hT1⟩ := cantor_tail_bounds hρ.le hρ1 u (k+j)
  rw [abs_of_nonneg (mul_nonneg hb hT0)]
  have hT := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT1 hb) (pow_nonneg hρ.le (k-1))
  apply hT.trans_eq
  have hK : k+j=(k-1)+(j+1) := by omega
  rw [hK,pow_add,pow_succ]
  unfold groupHullWidth
  field_simp [ne_of_gt (sub_pos.2 hρ1),ne_of_gt (pow_pos hρ (k-1))] <;> ring

lemma small_group_cover_level {ρ v:ℝ} (hρ:0<ρ) (hSmall:ρ≤(1/2:ℝ)^8)
    (hv:0<v) (hv1:v≤1) :
    ∃ j:ℕ,groupHullWidth ((1/2:ℝ)^18) ρ*ρ^j≤v∧(2:ℝ)^j≤4*v^(-1/8:ℝ) := by
  have hρ1 : ρ<1 := by norm_num at hSmall <;> linarith
  let ξ := groupHullWidth ((1/2:ℝ)^18) ρ
  have hξ : ξ≤1 := by
    unfold ξ groupHullWidth
    apply (div_le_iff₀ (sub_pos.2 hρ1)).2
    norm_num at hSmall ⊢
    linarith
  have hξ0 : 0≤ξ := by unfold ξ groupHullWidth;positivity
  have hT : Tendsto (fun j:ℕ=>ξ*ρ^j) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1)
  have hE : ∃ j:ℕ,ξ*ρ^j≤v := by
    have h := hT.eventually (gt_mem_nhds hv)
    obtain ⟨j,hj⟩ := h.exists
    exact ⟨j,hj.le⟩
  let j := Nat.find hE
  have hj : ξ*ρ^j≤v := Nat.find_spec hE
  refine ⟨j,hj,?_⟩
  by_cases hJ:j=0
  · rw [hJ,pow_zero]
    have hInv : 1≤v^(-1/8:ℝ) := by
      rw [show (-1/8:ℝ)= -(1/8:ℝ) by ring,rpow_neg hv.le]
      exact (one_le_inv₀ (by positivity : 0<v^(1/8:ℝ))).2
        (rpow_le_one hv.le hv1 (by norm_num))
    linarith
  · have hjp : ξ*ρ^(j-1)>v := by
      apply lt_of_not_ge
      exact fun h=>Nat.find_min hE (by omega) h
    let m := j-1
    have hM : j=m+1 := by dsimp [m];omega
    have hp : v≤((1/2:ℝ)^8)^m := by
      apply hjp.le.trans
      apply (mul_le_mul_of_nonneg_right hξ (pow_nonneg hρ.le _)).trans
      simpa using pow_le_pow_left₀ hρ.le hSmall m
    have hm : (2:ℝ)^(8*m)*v≤1 := by
      apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq
      rw [pow_mul,←mul_pow]
      norm_num
    have hI : (2:ℝ)^(8*m)≤v⁻¹ := by
      rw [←one_div]
      exact (le_div_iff₀ hv).2 hm
    rw [hM,pow_succ]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (8:ℕ)≠0)).1
    have he : (v^(-1/8:ℝ))^(8:ℕ)=v⁻¹ := by
      rw [←Real.rpow_natCast,←rpow_mul hv.le]
      norm_num [Real.rpow_neg_one]
    rw [mul_pow,←pow_mul,show m*8=8*m by omega,mul_pow,he]
    norm_num
    exact (mul_le_mul_of_nonneg_right hI (by norm_num)).trans
      (by nlinarith [show 0≤v⁻¹ from inv_nonneg.2 hv.le])

theorem actual_piece_cover_radius {ρ v:ℝ} (hρ:0<ρ) (hSmall:ρ≤(1/2:ℝ)^8)
    (hv:0<v) (hv1:v≤1) {k:ℕ} (hk:0<k) (e:Fin k→Bool) :
    ∃ S:Finset ℝ,
      ↑S⊆rescaledCantorPiece ((1/2:ℝ)^18) ρ e ∧
      (S.card:ℝ)≤4*v^(-1/8:ℝ) ∧
      (∀ x∈rescaledCantorPiece ((1/2:ℝ)^18) ρ e,∃ c∈S,|x-c|≤v) := by
  obtain ⟨j,hj,hCount⟩ := small_group_cover_level hρ hSmall hv hv1
  have hρ1 : ρ<1 := by norm_num at hSmall <;> linarith
  refine ⟨subpieceCenters (j:=j) ((1/2:ℝ)^18) ρ e,
    subpieceCenters_in_group hρ.le hρ1 e,?_,?_⟩
  · have h := subpieceCenters_card (j:=j) ((1/2:ℝ)^18) ρ e
    exact (show ((subpieceCenters (j:=j) ((1/2:ℝ)^18) ρ e).card:ℝ)≤(2:ℝ)^j by exact_mod_cast h).trans hCount
  · intro x hx
    obtain ⟨c,hc,h⟩ := explicit_subpiece_cover (j:=j) hk (by norm_num) hρ hρ1 e hx
    exact ⟨c,hc,h.trans hj⟩

end Caloric.Actual
