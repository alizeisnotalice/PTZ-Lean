import AcuteSets.WeightedPairs

noncomputable section
namespace AcuteSets
open scoped InnerProductSpace BigOperators
variable {ι : Type*} {n : ℕ}

/-- Exact first-moment weighted cancellation: projected positive weights
and pairwise gap estimates imply the desired factor 2√2, without any
probabilistic independence assumption beyond the literal pair weights. -/
theorem first_weighted_cancel (E : Finset ι) (w : ι→ℝ) (b v : ι→Point (n+1))
    (a : Point (n+1)) (g : ι→ι→ℝ) (L K t : ℝ)
    (hw : ∀ i∈E,0<w i) (hv : ∀ i∈E,‖v i‖≤t) (hK : 0≤K) (ht : 0≤t)
    (hgap : ∀ i∈E,∀ j∈E,g i j=w j*⟪b j-b i,a+v j⟫_ℝ)
    (hlow : ∀ i∈E,∀ j∈E,L*‖b i-b j‖≤Real.sqrt 2*K*((∑ q∈E,g i q)+(∑ q∈E,g j q)))
    (hstrict : ∃ i∈E,∃ j∈E,0<‖b i-b j‖) :
    L≤2*Real.sqrt 2*K*(∑ i∈E,w i)*t := by
  let D := fun i j=>‖b i-b j‖
  let Φ := fun i j=>⟪b j-b i,a+v j⟫_ℝ
  let T := weightedPairs E w D
  let G := ∑ i∈E,w i*(∑ j∈E,g i j)
  let W := ∑ i∈E,w i
  have hw0 (i : ι) (hi : i∈E) : 0≤w i := (hw i hi).le
  have hW : 0≤W := Finset.sum_nonneg hw0
  have hT : 0<T := by
    obtain ⟨i,hi,j,hj,hij⟩ := hstrict
    exact weightedPairs_positive E w D hw (fun i _ j _=>norm_nonneg _) hi hj hij
  have hG : G=weightedPairs E w Φ := by
    unfold G weightedPairs
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hgap i hi j hj]
    unfold Φ
    ring
  have hsum : weightedPairs E w (fun i j=>Φ i j+Φ j i)≤weightedPairs E w (fun i j=>2*t*D i j) := by
    apply weightedPairs_mono E w hw0
    intro i hi j hj
    have he : Φ i j+Φ j i=⟪b j-b i,v j-v i⟫_ℝ := by
      change ⟪b j-b i,a+v j⟫_ℝ+⟪b i-b j,a+v i⟫_ℝ=⟪b j-b i,v j-v i⟫_ℝ
      simp only [inner_add_right,inner_sub_left,inner_sub_right]
      ring
    rw [he]
    have hnorm : ‖v j-v i‖≤2*t := (norm_sub_le _ _).trans (by linarith [hv j hj,hv i hi])
    have hb : ‖b j-b i‖=D i j := norm_sub_rev _ _
    calc
      _ ≤ ‖b j-b i‖*‖v j-v i‖ := real_inner_le_norm _ _
      _ ≤ D i j*(2*t) := by rw [hb];exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = _ := by ring
  rw [weightedPairs_add,weightedPairs_swap E w Φ,←hG,weightedPairs_const_mul] at hsum
  change G+G≤2*t*T at hsum
  have hGbound : G≤t*T := by linarith
  have hlow' := weightedPairs_mono E w hw0 hlow
  rw [weightedPairs_const_mul,weightedPairs_const_mul,weightedPairs_row_sums] at hlow'
  change L*T≤Real.sqrt 2*K*(2*W*G) at hlow'
  have hcmp := mul_le_mul_of_nonneg_left hGbound (show 0≤2*Real.sqrt 2*K*W by positivity)
  apply (mul_le_mul_right hT).mp
  change L*T≤(2*Real.sqrt 2*K*W*t)*T
  linarith [show Real.sqrt 2*K*(2*W*G)=2*Real.sqrt 2*K*W*G by ring,
    show (2*Real.sqrt 2*K*W*t)*T=2*Real.sqrt 2*K*W*(t*T) by ring]

/-- Exact second-moment weighted cancellation: opposite signed scalar
products are paired before summation, using original positive squared
length weights and the strict nonzero dual-distance pair. -/
theorem second_weighted_cancel (E : Finset ι) (w : ι→ℝ) (D g : ι→ι→ℝ) (L K t : ℝ)
    (hw : ∀ i∈E,0<w i) (hK : 0≤K) (ht : 0≤t)
    (hopposite : ∀ i∈E,∀ j∈E,w i*(g i j)^2+w j*(g j i)^2≤t*(w i*w j*(D i j)^2))
    (hlow : ∀ i∈E,∀ j∈E,L*(D i j)^2≤K*((∑ q∈E,(g i q)^2)+(∑ q∈E,(g j q)^2)))
    (hstrict : ∃ i∈E,∃ j∈E,0<D i j) :
    L≤K*(∑ i∈E,w i)*t := by
  let T := weightedPairs E w (fun i j=>(D i j)^2)
  let G := ∑ i∈E,w i*(∑ j∈E,(g i j)^2)
  let W := ∑ i∈E,w i
  have hw0 (i : ι) (hi : i∈E) : 0≤w i := (hw i hi).le
  have hW : 0≤W := Finset.sum_nonneg hw0
  have hT : 0<T := by
    obtain ⟨i,hi,j,hj,hij⟩ := hstrict
    exact weightedPairs_positive E w (fun i j=>(D i j)^2) hw (fun i _ j _=>sq_nonneg _) hi hj (sq_pos_of_pos hij)
  have hsum := Finset.sum_le_sum (s:=E) (fun i hi=>Finset.sum_le_sum (s:=E) (fun j hj=>hopposite i hi j hj))
  have hleft : (∑ i∈E,∑ j∈E,(w i*(g i j)^2+w j*(g j i)^2))=2*G := by
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ i∈E,∑ j∈E,w i*(g i j)^2)=G := by unfold G; simp_rw [Finset.mul_sum]
    have h2 : (∑ i∈E,∑ j∈E,w j*(g j i)^2)=G := by rw [Finset.sum_comm]; exact h1
    rw [h1,h2]
    ring
  have hright : (∑ i∈E,∑ j∈E,t*(w i*w j*(D i j)^2))=t*T := by unfold T weightedPairs; simp_rw [Finset.mul_sum]
  rw [hleft,hright] at hsum
  have hlow' := weightedPairs_mono E w hw0 hlow
  rw [weightedPairs_const_mul,weightedPairs_const_mul,weightedPairs_row_sums] at hlow'
  change L*T≤K*(2*W*G) at hlow'
  have hcmp := mul_le_mul_of_nonneg_left hsum (mul_nonneg hK hW)
  apply (mul_le_mul_right hT).mp
  change L*T≤(K*W*t)*T
  linarith [show K*(2*W*G)=(K*W)*(2*G) by ring,
    show (K*W*t)*T=(K*W)*(t*T) by ring]

end AcuteSets
