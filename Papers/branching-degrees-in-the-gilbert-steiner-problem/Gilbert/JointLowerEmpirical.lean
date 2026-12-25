import Gilbert.JointLowerFiniteProb
import Gilbert.FrameColumns
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs
set_option maxHeartbeats 2000000
abbrev Grid (q M:ℕ) := Fin q→Fin (2*M+1)

def gridVal {q M:ℕ} (g:Grid q M) (i:Fin q) : ℝ := (g i:ℝ)/M-1

lemma gridVal_bound {q M:ℕ} (hM:0<M) (g:Grid q M) (i:Fin q) : |gridVal g i| ≤ 1 := by
  have h : (g i:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast (show (g i:ℕ) ≤ 2*M by have := (g i).isLt;omega)
  have hp:0<(M:ℝ) := Nat.cast_pos.mpr hM
  unfold gridVal
  apply abs_le.mpr
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (g i:ℕ)) hp.le]
  · have H := (div_le_iff₀ hp).mpr h;linarith

lemma exists_grid {q M:ℕ} (hM:0<M) (v:Fin q→ℝ) (hv:∀ i,|v i| ≤ 1) :
    ∃ g:Grid q M,∀ i,|v i-gridVal g i| ≤ 1/(M:ℝ) := by
  have hMpos : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  let x (i:Fin q) := (M:ℝ)*(v i+1)
  have hx0 (i:Fin q) : 0 ≤ x i := mul_nonneg hMpos.le (by linarith [(abs_le.mp (hv i)).1])
  have hx2 (i:Fin q) : x i ≤ 2*(M:ℝ) := by dsimp[x];nlinarith [(abs_le.mp (hv i)).2]
  let g : Grid q M := fun i=>⟨⌊x i⌋₊,by
    have H := Nat.floor_le_of_le (show x i ≤ ((2*M:ℕ):ℝ) by push_cast;exact hx2 i)
    omega⟩
  refine ⟨g,?_⟩
  intro i
  have h1 := Nat.floor_le (hx0 i)
  have h2 := Nat.lt_floor_add_one (x i)
  change |v i-(((⌊x i⌋₊:ℕ):ℝ)/(M:ℝ)-1)| ≤ _
  dsimp [x] at h1 h2
  have H1 : (0:ℝ) ≤ v i-(((⌊x i⌋₊:ℕ):ℝ)/(M:ℝ)-1) := by
    apply (mul_le_mul_right hMpos).mp
    field_simp [hMpos.ne']
    nlinarith only [h1]
  rw [abs_of_nonneg H1]
  apply (le_div_iff₀ hMpos).mpr
  field_simp [hMpos.ne']
  nlinarith only [h2,hMpos]

def linearForm {q:ℕ} (v:Fin q→ℝ) (σ:Fin q→Bool) := ∑ i,bit (σ i)*v i

def positivePart (x:ℝ) : ℝ := max x 0
def pairPositive {q:ℕ} (v:Fin q→ℝ) (b:ℝ) (σ:Fin q→Bool) :=
  (positivePart (linearForm v σ-b)+positivePart (-linearForm v σ-b))/2

def empiricalMean {q:ℕ} (v:Fin q→ℝ) (b:ℝ) :=
  (∑ σ:Fin q→Bool, pairPositive v b σ)/(2:ℝ)^q

lemma positivePart_lip (x y:ℝ) : |positivePart x-positivePart y| ≤ |x-y| := by
  unfold positivePart
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · simp [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left hy];rw [zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonpos (by linarith)];linarith
  · rw [max_eq_left hx,max_eq_right hy,sub_zero,abs_of_nonneg hx,abs_of_nonneg (by linarith)];linarith
  · rw [max_eq_left hx,max_eq_left hy]

lemma linearForm_lip {q:ℕ} {v w:Fin q→ℝ} {δ:ℝ} (h:∀ i,|v i-w i| ≤ δ) (σ:Fin q→Bool) :
    |linearForm v σ-linearForm w σ| ≤ (q:ℝ)*δ := by
  unfold linearForm
  rw [←Finset.sum_sub_distrib]
  have H := Finset.abs_sum_le_sum_abs (s:=Finset.univ) (f:=fun i=>bit (σ i)*v i-bit (σ i)*w i)
  apply H.trans
  calc
    _ ≤ ∑ _i:Fin q,δ := by
      apply Finset.sum_le_sum; intro i _
      rw [←mul_sub,abs_mul]
      have he : |bit (σ i)|=1 := by cases σ i <;> norm_num [bit]
      rw [he,one_mul];exact h i
    _ = _ := by simp [nsmul_eq_mul]

lemma pairPositive_lip {q:ℕ} {v w:Fin q→ℝ} {δ:ℝ} (h:∀ i,|v i-w i| ≤ δ) (b:ℝ) (σ:Fin q→Bool) :
    |pairPositive v b σ-pairPositive w b σ| ≤ (q:ℝ)*δ := by
  have H := linearForm_lip h σ
  have hp := (positivePart_lip (linearForm v σ-b) (linearForm w σ-b))
  have hm := (positivePart_lip (-linearForm v σ-b) (-linearForm w σ-b))
  rw [show linearForm v σ-b-(linearForm w σ-b)=linearForm v σ-linearForm w σ by ring] at hp
  rw [show -linearForm v σ-b-(-linearForm w σ-b)= -(linearForm v σ-linearForm w σ) by ring,abs_neg] at hm
  unfold pairPositive
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hh := abs_add_le (positivePart (linearForm v σ-b)-positivePart (linearForm w σ-b))
    (positivePart (-linearForm v σ-b)-positivePart (-linearForm w σ-b))
  rw [show positivePart (linearForm v σ-b)+positivePart (-linearForm v σ-b)-
    (positivePart (linearForm w σ-b)+positivePart (-linearForm w σ-b))=
    (positivePart (linearForm v σ-b)-positivePart (linearForm w σ-b))+
    (positivePart (-linearForm v σ-b)-positivePart (-linearForm w σ-b)) by ring]
  exact hh.trans (by linarith)

lemma pairPositive_range {q:ℕ} {v:Fin q→ℝ} (hv:∀ i,|v i| ≤ 1) (b B:ℝ) (hb:|b| ≤ B)
    (σ:Fin q→Bool) : pairPositive v b σ ∈ Icc (0:ℝ) ((q:ℝ)+B) := by
  have h : |linearForm v σ| ≤ q := by
    unfold linearForm
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i:Fin q,(1:ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul,show |bit (σ i)|=1 by cases σ i <;> norm_num [bit],one_mul];exact hv i
      _ = _ := by simp
  have hB:0 ≤ B := (abs_nonneg b).trans hb
  have hq:0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hp : positivePart (linearForm v σ-b) ≤ (q:ℝ)+B := by
    unfold positivePart;apply max_le <;> linarith [(abs_le.mp h).2,(abs_le.mp hb).1]
  have hm : positivePart (-linearForm v σ-b) ≤ (q:ℝ)+B := by
    unfold positivePart;apply max_le <;> linarith [(abs_le.mp h).1,(abs_le.mp hb).1]
  constructor
  · exact div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num)
  · unfold pairPositive;linarith

def transpose {q k:ℕ} : (Fin q→Fin k→Bool) ≃ (Fin k→Fin q→Bool) where
  toFun A i j := A j i
  invFun B i j := B j i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite count bound for the empirical positive-part error at one point. -/
theorem matrix_empirical_tail {q k:ℕ} (v:Fin q→ℝ) (hv:∀ i,|v i| ≤ 1) (b B ξ:ℝ)
    (hb:|b| ≤ B) (hR:0<(q:ℝ)+B) (hξ:0<ξ) :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>
      (k:ℝ)*(empiricalMean v b+ξ) ≤ ∑ i,pairPositive v b (fun j=>A j i))).card:ℝ) ≤
      ((2:ℝ)^q)^k * Real.exp (-(k:ℝ)*ξ^2/(2*((q:ℝ)+B)^2)) := by
  classical
  have H := bounded_average_tail k (pairPositive v b) ((q:ℝ)+B) ξ hR hξ (pairPositive_range hv b B hb)
  have eq : (Fintype.card (Fin q→Bool):ℝ)=(2:ℝ)^q := by simp
  rw [eq] at H
  change ((Finset.univ.filter (fun ω:Fin k→Fin q→Bool=>
    (k:ℝ)*(empiricalMean v b+ξ) ≤ ∑ i,pairPositive v b (ω i))).card:ℝ) ≤ _ at H
  convert H using 1
  have h :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>
      (k:ℝ)*(empiricalMean v b+ξ) ≤ ∑ i,pairPositive v b (fun j=>A j i))).map (transpose (q:=q) (k:=k)).toEmbedding)
      = Finset.univ.filter (fun ω:Fin k→Fin q→Bool=>
        (k:ℝ)*(empiricalMean v b+ξ) ≤ ∑ i,pairPositive v b (ω i)) := by
    ext ω; constructor
    · intro hm
      obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hA).2⟩
    · intro hm
      refine Finset.mem_map.mpr ⟨transpose.symm ω,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hm).2⟩,transpose.apply_symm_apply ω⟩
  rw [←h,Finset.card_map]

end GS.JointLower
