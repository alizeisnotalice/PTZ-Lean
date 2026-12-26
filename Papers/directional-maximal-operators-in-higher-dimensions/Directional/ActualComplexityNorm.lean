import Directional.ActualSubspaceStrong
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000

lemma actual_lineMax_union {d:ℕ}(S T:Set (EVec d))(f:EVec d→ℝ≥0∞)(x:EVec d):
    lineMax (S∪T) f x=max (lineMax S f x) (lineMax T f x):=by
  apply le_antisymm
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    rcases u.property with hs|ht
    · exact (lineAverage_le _ _ _ hs t.property).trans (le_max_left _ _)
    · exact (lineAverage_le _ _ _ ht t.property).trans (le_max_right _ _)
  · exact max_le (lineMax_mono subset_union_left _ _) (lineMax_mono subset_union_right _ _)

lemma actual_strong_line_subset {d:ℕ}{S T:Set (EVec d)}(hST:S⊆T)(hS:S.Countable)
    {p C:ℝ}(hp:0≤p)(h:StrongEnergy (lineMax T) volume p C):
    StrongEnergy (lineMax S) volume p C:=by
  intro f hf hfE
  refine ⟨actual_lineMax_countable_aeMeasurable volume hS hf,?_⟩
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (lineMax_mono hST f x) hp)).trans (h f hf hfE).2

lemma actual_strong_line_const_mono {d:ℕ}(S:Set (EVec d)){p C D:ℝ}(hp:0≤p)(hC:0≤C)(hCD:C≤D)
    (h:StrongEnergy (lineMax S) volume p C):
    StrongEnergy (lineMax S) volume p D:=by
  intro f hf hfE
  obtain ⟨h1,h2⟩:=h f hf hfE
  exact ⟨h1,h2.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hC hCD hp)) _)⟩

lemma actual_strong_line_union {d:ℕ}(S T:Set (EVec d))(hS:S.Countable)(hT:T.Countable)
    {p C:ℝ}(hp:1<p)(hC:1≤C)
    (hs:StrongEnergy (lineMax S) volume p C)(ht:StrongEnergy (lineMax T) volume p C):
    StrongEnergy (lineMax (S∪T)) volume p (2*C):=by
  intro f hf hfE
  obtain ⟨hSm,hSe⟩:=hs f hf hfE
  obtain ⟨hTm,hTe⟩:=ht f hf hfE
  refine ⟨actual_lineMax_countable_aeMeasurable volume (hS.union hT) hf,?_⟩
  have hp0:0<p:=by linarith
  have H (x:EVec d):(lineMax (S∪T) f x)^p≤(lineMax S f x)^p+(lineMax T f x)^p:=by
    rw [actual_lineMax_union]
    rcases le_total (lineMax S f x) (lineMax T f x) with h|h
    · rw [max_eq_right h];exact le_add_self
    · rw [max_eq_left h];exact le_self_add
  have hK:ENNReal.ofReal (C^p)+ENNReal.ofReal (C^p)≤ENNReal.ofReal ((2*C)^p):=by
    rw [←ENNReal.ofReal_add (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _),
      Real.mul_rpow (by norm_num) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by
      have H:2≤(2:ℝ)^p:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) hp.le
      nlinarith [mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (show 0≤C by linarith) p)])
  calc
    _≤∫⁻ x,(lineMax S f x)^p+(lineMax T f x)^p:=lintegral_mono H
    _=(∫⁻ x,(lineMax S f x)^p)+(∫⁻ x,(lineMax T f x)^p):=
      lintegral_add_left' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hSm) _
    _≤ENNReal.ofReal (C^p)*(∫⁻ x,f x^p)+ENNReal.ofReal (C^p)*(∫⁻ x,f x^p):=add_le_add hSe hTe
    _=(ENNReal.ofReal (C^p)+ENNReal.ofReal (C^p))*(∫⁻ x,f x^p):=by rw [add_mul]
    _≤_:=mul_le_mul_right' hK _

/-- Exact finite-set localization interface for the standard coordinate
slices; the genuine Fourier multiplier estimate proves this proposition.
There is no implicit assumption of that estimate in the final theorem. -/
def FiniteLocalization (d:ℕ)(p K:ℝ):Prop:=
  ∀ S:Set (EVec d),S.Finite→∀ C:ℝ,1≤C→
    (∀ i:Fin d,StrongEnergy (lineMax (coordinateZero coordForm i S)) volume p C)→
    (∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l S)) volume p C)→
    StrongEnergy (lineMax S) volume p (K*C)

lemma localization_countable {d:ℕ}{p K:ℝ}(hp:1<p)(hLoc:FiniteLocalization d p K)
    (S:Set (EVec d))(hS:S.Countable){C:ℝ}(hC:1≤C)
    (hz:∀ i:Fin d,StrongEnergy (lineMax (coordinateZero coordForm i S)) volume p C)
    (hs:∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l S)) volume p C):
    StrongEnergy (lineMax S) volume p (K*C):=by
  apply actual_countable_strong_line volume hS (by linarith)
  intro W hW
  apply hLoc (↑W:Set (EVec d)) W.finite_toSet C hC
  · intro i
    have H:coordinateZero coordForm i (↑W:Set (EVec d))⊆coordinateZero coordForm i S:=fun u hu=>⟨hW hu.1,hu.2⟩
    exact actual_strong_line_subset H (hS.mono (fun _ hu=>hW hu.1)) (by linarith) (hz i)
  · intro i j hij l
    have H:ratioSlice (coordForm i) (coordForm j) l (↑W:Set (EVec d))⊆ratioSlice (coordForm i) (coordForm j) l S:=fun u hu=>⟨hW hu.1,hu.2⟩
    exact actual_strong_line_subset H (hS.mono (fun _ hu=>hW hu.1)) (by linarith) (hs i j hij l)

lemma image_coordinateZero {d:ℕ}(U:EVec d≃ₗ[ℝ]EVec d)(S:Set (EVec d))(i:Fin d):
    U '' coordinateZero (fun j=>(coordForm j).comp U.toLinearMap) i S=coordinateZero coordForm i (U '' S):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,hy.1,rfl⟩,hy.2⟩
  · rintro ⟨⟨y,hy,rfl⟩,hzero⟩;exact ⟨y,⟨hy,hzero⟩,rfl⟩
lemma image_ratioSlice {d:ℕ}(U:EVec d≃ₗ[ℝ]EVec d)(S:Set (EVec d))(i j:Fin d)(l:ℤ):
    U '' ratioSlice ((coordForm i).comp U.toLinearMap) ((coordForm j).comp U.toLinearMap) l S=
      ratioSlice (coordForm i) (coordForm j) l (U '' S):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,hy.1,rfl⟩,hy.2⟩
  · rintro ⟨⟨y,hy,rfl⟩,h0⟩;exact ⟨y,⟨hy,h0⟩,rfl⟩

lemma actual_strong_line_image_equiv {d:ℕ}(U:EVec d≃ₗ[ℝ]EVec d)(S:Set (EVec d))
    {p C:ℝ}(h:StrongEnergy (lineMax S) volume p C):
    StrongEnergy (lineMax (U '' S)) volume p C:=by
  apply actual_strong_line_conjugation U.symm (U '' S) volume volume
  have he:U.symm '' (U '' S)=S:=by rw [image_image];simp
  rw [he];exact h

def complexityStrongC (p K:ℝ)(b:ℕ):ℝ:=axisStrongC p*K^b
lemma axisStrongC_ge_one {p:ℝ}(hp:1<p):1≤axisStrongC p:=by
  unfold axisStrongC
  exact Real.one_le_rpow (by linarith [ENNReal.toReal_nonneg (a:=ENNReal.ofReal ((realStrongC p)^p))]) (by positivity)
lemma complexityStrongC_ge_one {p K:ℝ}(hp:1<p)(hK:1≤K)(b:ℕ):1≤complexityStrongC p K b:=by
  unfold complexityStrongC
  exact one_le_mul_of_one_le_of_one_le (axisStrongC_ge_one hp) (one_le_pow₀ hK)
lemma complexityStrongC_succ (p K:ℝ)(b:ℕ):
    complexityStrongC p K (b+1)=K*complexityStrongC p K b:=by unfold complexityStrongC;rw [pow_succ];ring

/-- Analytic complexity induction preserving the one uniform constant
across arbitrary containing subspaces and ill-conditioned coordinate
maps. Only the finite Fourier localization lemma is an input. -/
theorem actual_complexity_strong_of_localization {D:ℕ}{p K:ℝ}(hp:1<p)(hK:2≤K)
    (hLoc:∀ d,2≤d→d≤D→FiniteLocalization d p K):
    ∀ {d b:ℕ}{S:Set (EVec d)},d≤D→S.Countable → Complexity d b S→
      StrongEnergy (lineMax S) volume p (complexityStrongC p K b):=by
  intro d b S hd hSc hComp
  have hp0:0≤p:=by linarith
  have hK1:1≤K:=by linarith
  induction hComp with
  |@axis d b S v h=>
    have hA:=actual_axis_set_strong volume S hSc v h hp
    exact actual_strong_line_const_mono _ hp0 (by linarith [hA.1])
      (by unfold complexityStrongC;have H:=one_le_pow₀ (n:=b) hK1; nlinarith [mul_le_mul_of_nonneg_left H (by linarith [hA.1]:0≤axisStrongC p)]) hA.2
  |@widen d b S h ih=>
    apply actual_strong_line_const_mono S hp0 (by linarith [complexityStrongC_ge_one hp hK1 b]) ?_ (ih hd hSc)
    rw [complexityStrongC_succ]
    have H:=complexityStrongC_ge_one hp hK1 b
    nlinarith
  |@union d b S T hs ht ihs iht=>
    have HS:=ihs hd (hSc.mono subset_union_left)
    have HT:=iht hd (hSc.mono subset_union_right)
    have HC:=complexityStrongC_ge_one hp hK1 b
    apply actual_strong_line_const_mono _ hp0 (by linarith [HC]) ?_
      (actual_strong_line_union S T (hSc.mono subset_union_left) (hSc.mono subset_union_right) hp HC HS HT)
    rw [complexityStrongC_succ]
    exact mul_le_mul_of_nonneg_right hK (by linarith)
  |@linearImage d m b A hA S hS ih=>
    have hm:m≤d:=by
      have H:=LinearMap.finrank_le_finrank_of_injective hA
      simpa only [finrank_euclideanSpace_fin] using H
    have hsP:S⊆A ⁻¹' (A '' S):=fun u hu=>⟨u,hu,rfl⟩
    have hc:S.Countable:=(hSc.preimage hA).mono hsP
    exact actual_strong_line_linear_image A hA S hc hp (complexityStrongC_ge_one hp hK1 b) (ih (hm.trans hd) hc)
  |@slice d b hd2 U S hzero hslice ihz ihs=>
    have HT: (U '' S).Countable:=hSc.image U
    have hZ:∀ i:Fin d,StrongEnergy (lineMax (coordinateZero coordForm i (U '' S))) volume p (complexityStrongC p K b):=by
      intro i
      rw [←image_coordinateZero U S i]
      exact actual_strong_line_image_equiv U _ (ihz i hd (hSc.mono (fun _ h=>h.1)))
    have hS:∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l (U '' S))) volume p (complexityStrongC p K b):=by
      intro i j hij l
      rw [←image_ratioSlice U S i j l]
      exact actual_strong_line_image_equiv U _ (ihs i j hij l hd (hSc.mono (fun _ h=>h.1)))
    have H:=localization_countable hp (hLoc d hd2 hd) (U '' S) HT (complexityStrongC_ge_one hp hK1 b) hZ hS
    rw [complexityStrongC_succ]
    exact actual_strong_line_conjugation U S volume volume H
end
end Directional
