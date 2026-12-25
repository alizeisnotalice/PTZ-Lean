import R17.ConeDirections

namespace R17
open Real Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {d:ℕ} (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)

def apertureConeEps (d:ℕ):ℝ:=1/(32*(d:ℝ))
def apertureConeGamma (d:ℕ):ℝ:=apertureConeEps d/(8*(d:ℝ))

def tiltedDirection (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0 i:Fin d) (b:Bool):X d:=
  let v:=e i0+(if b then apertureConeEps d else -apertureConeEps d) • e i
  ‖v‖⁻¹ • v

theorem theta_normalization {n u:X d} (hn:‖n‖=1) (hu:‖u‖=1)
    {a:ℝ} (ha:|a|<1) :
    let v:=n+a • u
    let w:=‖v‖⁻¹ • v
    ‖w‖=1 ∧ ‖w-n‖≤2*|a| ∧ ‖v‖≤1+|a| ∧ 0<‖v‖ := by
  let v:=n+a • u
  let w:=‖v‖⁻¹ • v
  have hnu:‖a • u‖=|a|:=by rw [norm_smul,Real.norm_eq_abs,hu,mul_one]
  have h1:‖v‖≤1+|a|:=by
    exact (norm_add_le _ _).trans_eq (by rw [hn,hnu])
  have h2:1-|a|≤‖v‖:=by
    have H:=norm_sub_le v (a • u)
    have he:v-a • u=n:=by dsimp [v];abel
    rw [he,hn,hnu] at H
    linarith
  have hp : 0<‖v‖:=lt_of_lt_of_le (by linarith) h2
  have hw:‖w‖=1:=by simp [w,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have hwv:‖w-v‖=|1-‖v‖|:=by
    rw [show w-v=(‖v‖⁻¹-1) • v by dsimp [w];rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs]
    have hh : |‖v‖⁻¹ - 1| * ‖v‖ = |(‖v‖⁻¹ - 1)*‖v‖|:=by
      rw [abs_mul,abs_of_nonneg hp.le]
    rw [hh,show (‖v‖⁻¹-1)*‖v‖=1-‖v‖ by field_simp [hp.ne'] <;> ring]
  have hvn:‖v-n‖=|a|:=by dsimp [v];rw [add_sub_cancel_left,hnu]
  have hclose : ‖w-n‖≤2*|a| := by
    have h := norm_sub_le w v
    have H := norm_sub_le (w-v) (n-v)
    have he : w-v-(n-v)=w-n:=by abel
    rw [he,hwv,norm_sub_rev n v,hvn] at H
    exact H.trans (by linarith [(abs_le.mpr ⟨by linarith,by linarith⟩ :
      |1-‖v‖|≤|a|)])
  exact ⟨hw,hclose,h1,hp⟩

/-- Explicit finite directional detector for the reverse cone. We use a
smaller positive cone threshold γ=1/(256d²), which is sufficient for the
endpoint proof (all constants may depend on d). The normalization is actual. -/
theorem cone_detect (hd:2≤d) {p:X d} (hp:p≠0)
    (hback:@inner ℝ _ _ (e i0) p≤apertureConeGamma d*‖p‖) :
    ∃ w : X d, (w=e i0 ∨ ∃i≠i0,∃b:Bool,w=tiltedDirection e i0 i b) ∧
      ‖w‖=1 ∧ ‖w-e i0‖≤2*apertureConeEps d ∧
      @inner ℝ _ _ w p≤ -apertureConeGamma d*‖p‖ := by
  let eps:=apertureConeEps d
  let gam:=apertureConeGamma d
  have hd' : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hdp:0<(d:ℝ):=by linarith
  have heps:0<eps:=by unfold eps apertureConeEps; positivity
  have heps1:eps<1:=by
    apply (div_lt_iff₀ (by positivity :0<32*(d:ℝ))).mpr
    linarith
  have hgam:gam=eps/(8*(d:ℝ)):=rfl
  have hgampos :0<gam:=by rw [hgam];positivity
  have hnorm:0<‖p‖:=norm_pos_iff.mpr hp
  by_cases hh : @inner ℝ _ _ (e i0) p≤ -gam*‖p‖
  · refine ⟨e i0,Or.inl rfl,e.orthonormal.norm_eq_one _,?_ ,hh⟩
    simp only [sub_self,norm_zero]
    exact mul_nonneg (by norm_num) heps.le
  · have h0 : |@inner ℝ _ _ (e i0) p|≤gam*‖p‖ :=
      abs_le.mpr ⟨by linarith,hback⟩
    have hsmall : gam*‖p‖ < ‖p‖/(2*(d:ℝ)) := by
      rw [hgam,div_mul_eq_mul_div]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_pos hnorm hdp,mul_lt_mul_of_pos_right heps1 (norm_pos_iff.mpr hp)]
    have hex : ∃i:Fin d, i≠i0 ∧ ‖p‖/(2*(d:ℝ))≤
        |@inner ℝ _ _ (e i) p| := by
      by_contra! h
      have hcoord (i:Fin d):|@inner ℝ _ _ (e i) p|≤‖p‖/(2*(d:ℝ)) := by
        by_cases hi:i=i0
        · subst i;exact h0.trans hsmall.le
        · exact (h i hi).le
      have hpr := e.sum_repr' p
      have htriangle : ‖p‖≤∑ i, |@inner ℝ _ _ (e i) p| := by
        have Heq : ‖p‖=‖∑ i,@inner ℝ _ _ (e i) p • e i‖ := congrArg norm hpr.symm
        nth_rw 1 [Heq]
        refine (norm_sum_le _ _).trans ?_
        apply sum_le_sum
        intro i hi
        rw [norm_smul,Real.norm_eq_abs,e.orthonormal.norm_eq_one,mul_one]
      have hsum := sum_le_sum (s:=(univ:Finset (Fin d))) (fun i _=>hcoord i)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
      have hEq : (d:ℝ)*(‖p‖/(2*(d:ℝ)))=‖p‖/2 := by field_simp <;> ring
      rw [hEq] at hsum
      linarith
    obtain ⟨i,hi,hlarge⟩:=hex
    let b:Bool:=if @inner ℝ _ _ (e i) p≤0 then true else false
    let A:ℝ:=if b then eps else -eps
    have hA:|A|=eps:=by dsimp [A];split_ifs <;> simp [abs_of_pos heps,abs_neg]
    have hsgn : A*(@inner ℝ _ _ (e i) p) = -eps*|@inner ℝ _ _ (e i) p| := by
      by_cases h:(@inner ℝ _ _ (e i) p)≤0
      · simp only [A,b,if_pos h,if_pos rfl,ite_true,abs_of_nonpos h];ring
      · simp only [A,b,if_neg h,Bool.false_eq_true,ite_false,abs_of_pos (lt_of_not_ge h)]
    let v:=e i0+A • e i
    let w:=‖v‖⁻¹ • v
    have hnrm:=theta_normalization (e.orthonormal.norm_eq_one i0)
      (e.orthonormal.norm_eq_one i) (a:=A) (by rw [hA];exact heps1)
    change ‖w‖=1 ∧ ‖w-e i0‖≤2*|A| ∧ ‖v‖≤1+|A| ∧ 0<‖v‖ at hnrm
    have hV : (@inner ℝ _ _ v p)≤-gam*‖p‖*‖v‖ := by
      change (@inner ℝ _ _ (e i0 + A • e i) p)≤_
      rw [inner_add_left,real_inner_smul_left,hsgn]
      have hu:=mul_le_mul_of_nonneg_left hlarge heps.le
      have hbound0 : eps*(‖p‖/(2*(d:ℝ)))=4*gam*‖p‖ := by
        rw [hgam];ring
      rw [hbound0] at hu
      have hV2 : ‖v‖≤2:=by linarith [hnrm.2.2.1,hA]
      have hmul := mul_le_mul_of_nonneg_left hV2 (mul_nonneg hgampos.le (norm_nonneg p))
      linarith
    refine ⟨w,Or.inr ⟨i,hi,b,rfl⟩,hnrm.1,by simpa [hA] using hnrm.2.1,?_⟩
    change (@inner ℝ _ _ (‖v‖⁻¹ • v) p)≤_
    rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (div_le_iff₀ hnrm.2.2.2).mpr hV

end
end R17
