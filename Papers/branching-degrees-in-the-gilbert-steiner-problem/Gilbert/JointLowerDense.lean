import Gilbert.JointLowerEmpirical
import Gilbert.SparseFrame
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs
set_option maxHeartbeats 2000000

def empiricalBad {q k M l:ℕ} (b:Fin l→ℝ) (ξ:ℝ) : Finset (Fin q→Fin k→Bool) :=
  Finset.univ.biUnion (fun (z:Grid q M×Fin l)=>
    Finset.univ.filter (fun A=>(k:ℝ)*(empiricalMean (gridVal z.1) (b z.2)+ξ) ≤
      ∑ i,pairPositive (gridVal z.1) (b z.2) (fun j=>A j i)))

theorem empirical_bad_count {q k M l:ℕ} (hM:0<M) (b:Fin l→ℝ) (B ξ:ℝ)
    (hb:∀ i,|b i| ≤ B) (hR:0<(q:ℝ)+B) (hξ:0<ξ) :
    ((empiricalBad (q:=q) (k:=k) (M:=M) b ξ).card:ℝ) ≤
      ((2*(M:ℝ)+1)^q*l)*((2:ℝ)^q)^k*Real.exp (-(k:ℝ)*ξ^2/(2*((q:ℝ)+B)^2)) := by
  classical
  unfold empiricalBad
  have H : ((Finset.univ.biUnion (fun (z:Grid q M×Fin l)=>
    Finset.univ.filter (fun A:Fin q→Fin k→Bool=>(k:ℝ)*(empiricalMean (gridVal z.1) (b z.2)+ξ) ≤
      ∑ i,pairPositive (gridVal z.1) (b z.2) (fun j=>A j i)))).card:ℝ) ≤
    ∑ z:Grid q M×Fin l,((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>(k:ℝ)*(empiricalMean (gridVal z.1) (b z.2)+ξ) ≤
      ∑ i,pairPositive (gridVal z.1) (b z.2) (fun j=>A j i))).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
  apply H.trans
  apply (Finset.sum_le_sum fun z _=>matrix_empirical_tail (gridVal z.1) (gridVal_bound hM z.1) _ B ξ (hb z.2) hR hξ).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

lemma empiricalMean_diff {q:ℕ} {v w:Fin q→ℝ} {δ:ℝ} (hv:∀ i,|v i-w i| ≤ δ) (b:ℝ) :
    empiricalMean v b ≤ empiricalMean w b+(q:ℝ)*δ := by
  unfold empiricalMean
  have H (σ:Fin q→Bool) : pairPositive v b σ ≤ pairPositive w b σ+(q:ℝ)*δ := by
    have h := (abs_le.mp (pairPositive_lip hv b σ)).2
    linarith
  have h := Finset.sum_le_sum (s:=Finset.univ) fun σ _=>H σ
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^q)).mpr
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^q≠0)]
  linarith

lemma uniform_empirical {q k M l:ℕ} (hM:0<M) (b:Fin l→ℝ) (ξ:ℝ)
    {A:Fin q→Fin k→Bool} (hgood:A∉empiricalBad (M:=M) b ξ)
    (v:Fin q→ℝ) (hv:∀ i,|v i| ≤ 1) (a:Fin l) :
    ∑ i,pairPositive v (b a) (fun j=>A j i) ≤
      (k:ℝ)*(empiricalMean v (b a)+ξ+2*(q:ℝ)/M) := by
  classical
  obtain ⟨g,hg⟩ := exists_grid hM v hv
  have hpt (i:Fin k) : pairPositive v (b a) (fun j=>A j i) ≤
      pairPositive (gridVal g) (b a) (fun j=>A j i)+(q:ℝ)*(1/(M:ℝ)) := by
    have h := (abs_le.mp (pairPositive_lip hg (b a) (fun j=>A j i))).2
    linarith
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>hpt i
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at H
  have hG : ∑ i,pairPositive (gridVal g) (b a) (fun j=>A j i) <
      (k:ℝ)*(empiricalMean (gridVal g) (b a)+ξ) := by
    by_contra! H
    exact hgood (Finset.mem_biUnion.mpr ⟨(g,a),Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩)
  have hrev (i:Fin q) : |gridVal g i-v i| ≤ 1/(M:ℝ) := by rw [abs_sub_comm];exact hg i
  have hmean := empiricalMean_diff hrev (b a)
  have H' := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg (α:=ℝ) k)
  calc
    _ ≤ (∑ i,pairPositive (gridVal g) (b a) (fun j=>A j i))+(k:ℝ)*((q:ℝ)*(1/(M:ℝ))) := H
    _ ≤ (k:ℝ)*(empiricalMean (gridVal g) (b a)+ξ)+(k:ℝ)*((q:ℝ)*(1/(M:ℝ))) := add_le_add_right hG.le _
    _ ≤ (k:ℝ)*((empiricalMean v (b a)+(q:ℝ)*(1/(M:ℝ)))+ξ)+(k:ℝ)*((q:ℝ)*(1/(M:ℝ))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hmean ξ) (Nat.cast_nonneg _)) _
    _ = _ := by ring

lemma posPart_exp {x t:ℝ} (ht:0<t) : positivePart x ≤ Real.exp (t*x)/(Real.exp 1*t) := by
  unfold positivePart
  apply max_le _ (by positivity)
  have h := Real.add_one_le_exp (t*x-1)
  rw [Real.exp_sub] at h
  apply (le_div_iff₀ (by positivity : 0<Real.exp 1*t)).mpr
  have H := (le_div_iff₀ (Real.exp_pos 1)).mp (show t*x ≤ Real.exp (t*x)/Real.exp 1 by linarith)
  nlinarith only [H]

lemma empiricalMean_mgf {q:ℕ} (v:Fin q→ℝ) (hv:∑ i,(v i)^2=1) (b:ℝ) {t:ℝ} (ht:0<t) :
    empiricalMean v b ≤ Real.exp (t^2/2-t*b)/(Real.exp 1*t) := by
  have H := linear_mgf v t
  have H' := linear_mgf v (-t)
  rw [hv,mul_one] at H H'
  rw [neg_sq] at H'
  have hh1 (σ:Fin q→Bool) : positivePart (linearForm v σ-b) ≤
    Real.exp (-t*b)*Real.exp (t*linearForm v σ)/(Real.exp 1*t) := by
      apply (posPart_exp ht).trans_eq
      rw [←Real.exp_add];congr 2;ring
  have hh2 (σ:Fin q→Bool) : positivePart (-linearForm v σ-b) ≤
    Real.exp (-t*b)*Real.exp ((-t)*linearForm v σ)/(Real.exp 1*t) := by
      apply (posPart_exp ht).trans_eq
      rw [←Real.exp_add];congr 2;ring
  have sum1 := Finset.sum_le_sum (s:=Finset.univ) fun σ _=>hh1 σ
  have sum2 := Finset.sum_le_sum (s:=Finset.univ) fun σ _=>hh2 σ
  simp only [←Finset.sum_div,←Finset.mul_sum,linearForm] at sum1 sum2
  have hpos : 0 ≤ Real.exp (-t*b) := (Real.exp_pos _).le
  have hd : 0<Real.exp 1*t := by positivity
  have h1 := sum1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hpos) hd.le)
  have h2 := sum2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H' hpos) hd.le)
  unfold empiricalMean pairPositive
  rw [←Finset.sum_div,Finset.sum_add_distrib]
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^q)).mpr
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [show Real.exp (t^2/2-t*b)=Real.exp (-t*b)*Real.exp (t^2/2) by rw [←Real.exp_add];congr 1;ring]
  simp only [linearForm]
  apply (add_le_add h1 h2).trans_eq
  ring

end GS.JointLower

namespace GS.JointLower
open Signs
lemma linearForm_column {q k:ℕ} (hq:0<q) (A:Fin q→Fin k→Bool) (v:Space q) (i:Fin k) :
    Real.sqrt q*⟪v,column A i⟫=linearForm (fun j=>v j) (fun j=>A j i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,linearForm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Real.sqrt q*((bit (A j i)/Real.sqrt q)*v j)=bit (A j i)*v j
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq : 0<(q:ℝ))).ne']

lemma posPart_pair_point {q k:ℕ} (w:Word k) (v:Fin q→ℝ) (b:ℝ) (A:Fin q→Fin k→Bool) (i:Fin k) :
    wordCoeff w i*linearForm v (fun j=>A j i) ≤
      (if i∈w.1 then b else 0)+2*pairPositive v b (fun j=>A j i) := by
  classical
  have h1 : 0 ≤ positivePart (linearForm v (fun j=>A j i)-b) := le_max_right _ _
  have h2 : 0 ≤ positivePart (-linearForm v (fun j=>A j i)-b) := le_max_right _ _
  by_cases hi:i∈w.1
  · rw [wordCoeff,dif_pos hi,if_pos hi];unfold pairPositive
    cases w.2 ⟨i,hi⟩
    · simp only [bit,if_neg Bool.false_ne_true,neg_one_mul]
      have hp : -linearForm v (fun j=>A j i)-b ≤ positivePart (-linearForm v (fun j=>A j i)-b) := le_max_left _ _
      linarith
    · simp [bit]
      have hp : linearForm v (fun j=>A j i)-b ≤ positivePart (linearForm v (fun j=>A j i)-b) := le_max_left _ _
      linarith
  · rw [wordCoeff,dif_neg hi,if_neg hi,zero_mul,zero_add];unfold pairPositive;linarith

/-- Dense selected signed sums estimated against the original oversample,
not an independent retained sample. -/
theorem dense_word_bound {q k M l:ℕ} (hq:0<q) (hM:0<M) (b:Fin l→ℝ) {ξ:ℝ} (hξ:0 ≤ ξ)
    {A:Fin q→Fin k→Bool} (hgood:A∉empiricalBad (M:=M) b ξ)
    (w:Word k) (a:Fin l) (hba:0 ≤ b a) {t:ℝ} (ht:0<t) :
    Real.sqrt q*‖∑ i,wordCoeff w i • column A i‖ ≤
      (w.1.card:ℝ)*b a+2*(k:ℝ)*(Real.exp (t^2/2-t*b a)/(Real.exp 1*t)+ξ+2*(q:ℝ)/M) := by
  classical
  let Z := ∑ i,wordCoeff w i • column A i
  change Real.sqrt q*‖Z‖ ≤ _
  by_cases hz:Z=0
  · rw [hz,norm_zero,mul_zero]; positivity
  let v : Space q := ‖Z‖⁻¹ • Z
  have hp:0<‖Z‖ := norm_pos_iff.mpr hz
  have hv:‖v‖=1 := by dsimp[v];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hvZ : ⟪v,Z⟫=‖Z‖ := by change inner ℝ (‖Z‖⁻¹ • Z) Z=‖Z‖;rw [real_inner_smul_left,real_inner_self_eq_norm_sq];field_simp [hp.ne'];ring
  have hvcoord (j:Fin q) : |v j| ≤ 1 := by
    rw [←Real.norm_eq_abs,←hv];exact PiLp.norm_apply_le _ _
  have hvsum : ∑ i,(v i)^2=1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _:Fin q=>ℝ) v
    simpa [hv,Real.norm_eq_abs,sq_abs] using h.symm
  rw [←hvZ]
  dsimp only [Z]
  rw [inner_sum,Finset.mul_sum]
  simp_rw [real_inner_smul_right,show ∀ i:Fin k,Real.sqrt q*(wordCoeff w i*⟪v,column A i⟫)=
      wordCoeff w i*(Real.sqrt q*⟪v,column A i⟫) by intro i;ring,linearForm_column hq]
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>posPart_pair_point w (fun j=>v j) (b a) A i
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at H
  apply H.trans
  have h := uniform_empirical hM b ξ hgood (fun j=>v j) hvcoord a
  have hh := empiricalMean_mgf (fun j=>v j) hvsum (b a) ht
  have hh' := h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right hh ξ) _) (Nat.cast_nonneg _))
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ)≤2)) _).trans_eq
  ring
end GS.JointLower
