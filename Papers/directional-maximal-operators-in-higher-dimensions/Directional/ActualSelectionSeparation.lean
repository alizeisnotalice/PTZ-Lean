import Directional.ActualSelectionMean
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d n:ℕ}
namespace SelectionFamily
variable (A:SelectionFamily d n)(h:Form (EVec d))(hn:0<n)

lemma mean_zero_minWidth_pos (hh:∀ i u,u∈A.witnesses i→h u≠0) (v:EVec d)(hv:v≠0)
    (hz:A.mean h hn v=0):0<A.minWidth h hn v:=by
  apply lt_of_le_of_ne (A.minWidth_nonneg h hn v)
  intro he
  obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
  have h0:A.qwidth h i v=0:=hi.symm.trans he.symm
  let b:=A.qmid h i v
  have hform:=A.qwidth_zero_constant h hh i v h0
  have hmid:∀ j,A.qmid h j v=b:=A.qmid_of_form_constant h hh v b hform
  have hb:b=0:=by unfold mean at hz;rw [if_pos he.symm,hmid] at hz;exact hz
  rw [show A.qmid h i v=0 from hb,zero_smul] at hform
  have H:=LinearMap.congr_fun hform v
  change ⟪v,v⟫_ℝ=0 at H
  rw [real_inner_self_eq_norm_sq] at H
  exact hv (norm_eq_zero.mp (by nlinarith))

lemma minWidth_small_of_window (i:Fin n) (v:EVec d) (a δ:ℝ)
    (hδ:∀ u∈A.witnesses i,|quotientBy h v u-a|<δ):
    A.minWidth h hn v<2*δ:=by
  obtain ⟨u,hu,huv⟩:=Finset.exists_mem_eq_sup' (A.nonempty i) (quotientBy h v)
  obtain ⟨w,hw,hwv⟩:=Finset.exists_mem_eq_inf' (A.nonempty i) (quotientBy h v)
  have H1:=abs_lt.mp (hδ u hu)
  have H2:=abs_lt.mp (hδ w hw)
  have he:A.qwidth h i v=quotientBy h v u-quotientBy h v w:=congrArg₂ (·-·) huv hwv
  have H:A.qwidth h i v<2*δ:=by rw [he];linarith
  exact (A.minWidth_le h hn v i).trans_lt H

lemma mean_zero_opposite (v:EVec d)(a:ℝ)
    (hp:0<A.minWidth h hn v)(hz:A.mean h hn v=0):
    ∃ j:Fin n,0<A.admitted h hn j v ∧ a*A.qmid h j v≤0:=by
  classical
  by_contra! hcontra
  have hD:=A.totalAdmitted_pos h hn v hp
  have hN:A.numerator h hn v=0:=by
    unfold mean at hz
    rw [if_neg hp.ne'] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hD.ne'
  have hP:∀ i:Fin n,0≤A.admitted h hn i v*(a*A.qmid h i v):=by
    intro i
    by_cases hi:0<A.admitted h hn i v
    · exact mul_nonneg hi.le (hcontra i hi).le
    · have H:A.admitted h hn i v=0:=le_antisymm (le_of_not_gt hi) (A.admitted_nonneg h hn i v)
      rw [H,zero_mul]
  obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
  have hAi:0<A.admitted h hn i v:=by
    unfold admitted;rw [←hi]
    exact lt_of_lt_of_le (by linarith :0<2*A.minWidth h hn v-A.minWidth h hn v) (le_max_right _ _)
  have hPos:0<∑ j:Fin n,A.admitted h hn j v*(a*A.qmid h j v):=
    (mul_pos hAi (hcontra i hAi)).trans_le (Finset.single_le_sum (fun j _=>hP j) (Finset.mem_univ i))
  have hEq:(∑ j:Fin n,A.admitted h hn j v*(a*A.qmid h j v))=a*A.numerator h hn v:=by
    unfold numerator
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [hEq,hN,mul_zero] at hPos
  exact (lt_irrefl _ hPos)

lemma admitted_width_bound (i:Fin n)(v:EVec d)(hi:0<A.admitted h hn i v):
    A.qwidth h i v<2*A.minWidth h hn v:=by
  unfold admitted at hi
  have H:=lt_max_iff.mp hi
  rcases H with H|H
  · exact False.elim (lt_irrefl _ H)
  · linarith

/-- The exact narrow-band exclusion from a zero of the continuous odd
mean, by explicit affine recalibration of a separating numerator. -/
theorem mean_zero_avoids (hh:∀ i u,u∈A.witnesses i→h u≠0) {η:ℝ}(hη:0<η)
    (hNo:∀ i j:Fin n,∀ l:Form (EVec d),
      (∀ u∈A.witnesses i,|l u/h u-0| ≤ η)→(∀ u∈A.witnesses j,|l u/h u-1| ≤ η)→False)
    (v:EVec d)(hv:v≠0)(hz:A.mean h hn v=0) (i:Fin n)(a:ℝ)(ha:a≠0):
    ∃ u∈A.witnesses i,η*|a|/16 ≤ |quotientBy h v u-a|:=by
  by_contra! hcontra
  let δ:=η*|a|/16
  have ha0:0 < |a| :=abs_pos.mpr ha
  have hδ:0<δ:=by dsimp [δ];positivity
  have hp:=A.mean_zero_minWidth_pos h hn hh v hv hz
  have hW:=A.minWidth_small_of_window h hn i v a δ hcontra
  obtain ⟨j,hj,hjopp⟩:=A.mean_zero_opposite h hn v a hp hz
  let z:=A.qmid h j v
  have hD:|a| ≤|z-a|:=by
    by_cases hapos:0<a
    · have hzneg:z≤0:=by
        by_contra! H
        exact (not_lt_of_ge hjopp) (mul_pos hapos H)
      rw [abs_of_pos hapos,abs_of_nonpos (by linarith :z-a≤0)]
      linarith
    · have haneg:a<0:=(lt_of_le_of_ne (le_of_not_gt hapos) ha)
      have hzpos:0≤z:=by
        by_contra! H
        exact (not_lt_of_ge hjopp) (mul_pos_of_neg_of_neg haneg H)
      rw [abs_of_neg haneg,abs_of_nonneg (by linarith :0≤z-a)]
      linarith
  have hnD:z-a≠0:=abs_pos.mp (ha0.trans_le hD)
  let l:=newNumerator h (innerSL ℝ v).toLinearMap a z
  have hQ:∀ t:EVec d,h t≠0→l t/h t=(quotientBy h v t-a)/(z-a):=by
    intro t ht
    exact newNumerator_quot h (innerSL ℝ v).toLinearMap a z ht hnD
  have hZ:∀ t∈A.witnesses j,|quotientBy h v t-z|≤A.qwidth h j v/2:=A.qmid_error h j v
  have hWj:=A.admitted_width_bound h hn j v hj
  apply hNo i j l
  · intro t ht
    rw [hQ t (hh i t ht),sub_zero,abs_div,div_le_iff₀ (ha0.trans_le hD)]
    calc
      _≤δ:=(hcontra t ht).le
      _≤η*|a|:=by dsimp [δ];nlinarith
      _≤_:=mul_le_mul_of_nonneg_left hD hη.le
  · intro t ht
    rw [hQ t (hh j t ht),
      show (quotientBy h v t-a)/(z-a)-1=(quotientBy h v t-z)/(z-a) by field_simp [hnD] <;> ring,
      abs_div,div_le_iff₀ (ha0.trans_le hD)]
    calc
      _≤A.qwidth h j v/2:=hZ t ht
      _≤2*δ:=by linarith
      _≤η*|a|:=by dsimp [δ];nlinarith
      _≤_:=mul_le_mul_of_nonneg_left hD hη.le
end SelectionFamily

/-- Exact Euclidean odd-sphere zero interface. No proof of this interface
is assumed by or exported as an unconditional selection theorem. -/
def OddSphereZero (d k:ℕ):Prop:=
  ∀ F:EVec d→(Fin k→ℝ),Continuous F→(∀ v,F (-v)= -F v)→
    ∃ v:EVec d,‖v‖=1 ∧ F v=0

theorem finite_simultaneous_selection_of_oddZero {k:ℕ}(A:SelectionFamily d n)(hn:0<n)
    (h:Fin k→Form (EVec d))(hh:∀ i j u,u∈A.witnesses j→h i u≠0)
    {η:ℝ}(hη:0<η)
    (hNo:∀ i:Fin k,∀ j l:Fin n,∀ g:Form (EVec d),
      (∀ u∈A.witnesses j,|g u/h i u-0| ≤ η)→(∀ u∈A.witnesses l,|g u/h i u-1| ≤ η)→False)
    (hBU:OddSphereZero d k):
    ∃ v:EVec d,‖v‖=1 ∧ ∀ (i:Fin k)(j:Fin n)(a:ℝ),a≠0→
      ∃ u∈A.witnesses j,η*|a|/16 ≤ |quotientBy (h i) v u-a|:=by
  let F:EVec d→(Fin k→ℝ):=fun v i=>A.mean (h i) hn v
  have hc:Continuous F:=continuous_pi (fun i=>A.mean_continuous (h i) hn (hh i))
  have ho:∀ v,F (-v)= -F v:=fun v=>funext (fun i=>A.mean_odd (h i) hn v)
  obtain ⟨v,hv,hF⟩:=hBU F hc ho
  have hv0:v≠0:=by intro he;rw [he,norm_zero] at hv;norm_num at hv
  exact ⟨v,hv,fun i j a ha=>A.mean_zero_avoids (h i) hn (hh i) hη (hNo i) v hv0 (congrFun hF i) j a ha⟩
end
end Directional
