import R17.ConeDirections
import R17.CenterAveraging

namespace R17
open Finset Set Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

/-- A fixed finite index set carrying n and n±u_i. The two entries
with i=i0 have coefficient zero, so no change of dimension/cardinality
is hidden in the sum. -/
abbrev ConeIndex (d:ℕ):=Option (Fin d×Bool)

def coneVec (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) :
    ConeIndex d→X d
  | none=>e i0
  | some (i,b)=>if b then e i0+e i else e i0-e i

def coneCoeff (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) (v:X d):
    ConeIndex d→ℝ
  | none=>coeff0 e i0 v
  | some (i,b)=>if i=i0 then 0 else if b then coeffPlus e v i else coeffMinus e v i

theorem coneFamily_decomposition (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (hd:2≤d) (v:X d) :
    ∑ j:ConeIndex d,coneCoeff e i0 v j • coneVec e i0 j=v := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have hzero :
      (coneCoeff e i0 v (some (i0,true)) • coneVec e i0 (some (i0,true))+
        coneCoeff e i0 v (some (i0,false)) • coneVec e i0 (some (i0,false)))=0 := by
    simp [coneCoeff,coneVec]
  rw [←sum_erase_add univ _ (mem_univ i0),hzero,add_zero]
  have hsum : (∑ i ∈ univ.erase i0,
      (coneCoeff e i0 v (some (i,true)) • coneVec e i0 (some (i,true))+
       coneCoeff e i0 v (some (i,false)) • coneVec e i0 (some (i,false)))) =
      ∑ i ∈ univ.erase i0,
        (coeffPlus e v i • (e i0+e i)+coeffMinus e v i • (e i0-e i)) := by
    apply sum_congr rfl
    intro i hi
    have hn:i≠i0:=(mem_erase.mp hi).1
    simp [coneCoeff,coneVec,hn]
  rw [hsum]
  exact direction_decomposition e i0 hd v

lemma unit_inner_affine_lipschitz (u:X d) (hu:‖u‖=1) (c s:ℝ) (hs:|s|≤1):
    LipschitzWith 1 (fun v:X d=>c+s*(@inner ℝ _ _ u v)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,show c+s*(@inner ℝ _ _ u x) -
    (c+s*(@inner ℝ _ _ u y))=s*(@inner ℝ _ _ u (x-y)) by rw [inner_sub_right];ring,
    abs_mul]
  have h := abs_real_inner_le_norm u (x-y)
  rw [hu,one_mul] at h
  exact (mul_le_mul hs h (abs_nonneg _) zero_le_one).trans_eq
    (by rw [one_mul,dist_eq_norm])

theorem coneCoeff_lipschitz (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
    (j:ConeIndex d) : LipschitzWith 1 (fun v=>coneCoeff e i0 v j) := by
  rcases j with _|⟨i,b⟩
  · have h:=unit_inner_affine_lipschitz (e i0) (e.orthonormal.norm_eq_one i0) (-1/2) 1 (by norm_num)
    convert h using 1
    funext v
    simp only [coneCoeff,coeff0,one_mul];ring
  · by_cases hi:i=i0
    · apply LipschitzWith.of_dist_le_mul
      intro v v'
      simp [coneCoeff,hi,dist_nonneg]

    · cases b
      · have h:=unit_inner_affine_lipschitz (e i) (e.orthonormal.norm_eq_one i)
          (1/(4*((d:ℝ)-1))) (-1/2) (by rw [abs_of_nonpos (by norm_num : -(1:ℝ)/2≤0)];norm_num)
        convert h using 1
        funext v
        simp only [coneCoeff,hi,if_false,coeffMinus,Bool.false_eq_true]
        ring
      · have h:=unit_inner_affine_lipschitz (e i) (e.orthonormal.norm_eq_one i)
          (1/(4*((d:ℝ)-1))) (1/2) (by rw [abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)];norm_num)
        convert h using 1
        funext v
        simp only [coneCoeff,hi,if_false,coeffPlus,Bool.true_eq,ite_true]
        ring

/-- Uniform actual coefficient range for every direction in the finite
family, in the source cone. The upper bound 2 is convenient for the
fixed normalizing bump. -/
theorem coneCoeff_bound (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (hd:2≤d) {v:X d} (hclose:‖v-e i0‖≤3/(32*(d:ℝ)))
    (j:ConeIndex d):0≤coneCoeff e i0 v j ∧ coneCoeff e i0 v j≤2 := by
  have hp:=direction_coefficients_nonneg e i0 hd hclose
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have h1:3/(32*(d:ℝ))≤1:=by
    apply (div_le_iff₀ (by positivity:0<32*(d:ℝ))).mpr
    linarith
  have hv:‖v‖≤2:=by
    have H:=norm_add_le (v-e i0) (e i0)
    rw [sub_add_cancel,e.orthonormal.norm_eq_one] at H
    linarith
  have hinner (i:Fin d):|@inner ℝ _ _ (e i) v|≤2:=by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.orthonormal.norm_eq_one,one_mul]
    exact hv
  have hc:1/(4*((d:ℝ)-1))≤1:=by
    apply (div_le_iff₀ (by linarith:0<4*((d:ℝ)-1)) ).mpr
    linarith
  rcases j with _|⟨i,b⟩
  · constructor
    · exact hp.1
    · change (@inner ℝ _ _ (e i0) v)-1/2≤2
      linarith only [(abs_le.mp (hinner i0)).2]
  · by_cases hi:i=i0
    · simp [coneCoeff,hi]
    · cases b
      · constructor
        · simpa only [coneCoeff,hi,if_false,Bool.false_eq_true] using (hp.2 i hi).2
        · change (if i=i0 then 0 else _)≤2
          rw [if_neg hi]
          change 1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2≤2
          linarith only [hc,(abs_le.mp (hinner i)).1]
      · constructor
        · simpa only [coneCoeff,hi,if_false,ite_true] using (hp.2 i hi).1
        · change (if i=i0 then 0 else _)≤2
          rw [if_neg hi]
          change 1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2≤2
          linarith only [hc,(abs_le.mp (hinner i)).2]

lemma velocity_lipschitz (w b:X d) (ε:ℝ≥0) :
    LipschitzWith ε (velocity w b ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,show velocity w b ε x-velocity w b ε y=
      -(ε:ℝ) • (x-y) by unfold velocity;simp only [smul_sub,neg_smul];abel,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ε.coe_nonneg]

lemma velocity_cone_close (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) {w b z:X d} {ε A ρ:ℝ}
    (hw:‖w-e i0‖≤1/(16*(d:ℝ))) (hb:‖b‖≤A) (hz:‖z‖≤ρ)
    (he:0≤ε) (hbudget:ε*(A+ρ)≤1/(32*(d:ℝ))) (hd:2≤d):
    ‖velocity w b ε z-e i0‖≤3/(32*(d:ℝ)) := by
  rw [show velocity w b ε z-e i0=(w-e i0)+ε • (b-z) by unfold velocity;abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg he]
  have H:=mul_le_mul_of_nonneg_left
    ((norm_sub_le b z).trans (add_le_add hb hz)) he
  have hE:1/(16*(d:ℝ))+1/(32*(d:ℝ))=3/(32*(d:ℝ)):=by
    have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
    field_simp [show (d:ℝ)≠0 by linarith] <;> ring
  linarith

/-- For each unit normal there exists an actual orthonormal basis with
that vector first. The singleton orthonormal frame is extended in the
literal finite-dimensional Euclidean space. -/
theorem orthonormalBasis_first {d:ℕ} (i0:Fin d) (n:X d) (hn:‖n‖=1):
    ∃ e:OrthonormalBasis (Fin d) ℝ (X d),e i0=n := by
  let v:Fin d→X d := fun _=>n
  have h : Orthonormal ℝ (({i0}:Set (Fin d)).restrict v) := by
    refine ⟨fun i=>hn,?_⟩
    intro i j hij
    exfalso
    apply hij
    apply Subtype.ext
    exact (mem_singleton_iff.mp i.2).trans (mem_singleton_iff.mp j.2).symm
  obtain ⟨e,he⟩:=h.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin,Fintype.card_fin])
  exact ⟨e,he i0 (mem_singleton i0)⟩

end
end R17
