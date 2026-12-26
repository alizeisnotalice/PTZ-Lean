import R369.ActualActiveSelection
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

lemma factor_from_weight (m:𝕜) {t:ℝ} (ht:0<t):
    ∃ a b:𝕜,a*star b=m ∧ ‖a‖^2=t ∧ ‖b‖^2=‖m‖^2/t:=by
  let a:𝕜:=(Real.sqrt t:𝕜)
  have ha0:0<Real.sqrt t:=Real.sqrt_pos.mpr ht
  have ha:a≠0:=by unfold a;exact_mod_cast ha0.ne'
  let b:=star (m/a)
  refine ⟨a,b,?_,?_,?_⟩
  · unfold b;rw [star_star];field_simp [ha]
  · unfold a;rw [RCLike.norm_ofReal,abs_of_nonneg ha0.le,Real.sq_sqrt ht.le]
  · unfold b;rw [norm_star,norm_div,div_pow]
    unfold a;rw [RCLike.norm_ofReal,abs_of_nonneg ha0.le,Real.sq_sqrt ht.le]

lemma small_factor_norm (f:E) {w:ℝ} (hw:0<w):
    ∃ a:𝕜,a≠0 ∧ ‖a • f‖^2≤w:=by
  let t:=Real.sqrt w/(1+‖f‖)
  have ht:0<t:=div_pos (Real.sqrt_pos.mpr hw) (by positivity)
  let a:𝕜:=(t:𝕜)
  refine ⟨a,?_,?_⟩
  · unfold a;exact_mod_cast ht.ne'
  · rw [norm_smul]
    have hA:‖a‖=t:=by unfold a;rw [RCLike.norm_ofReal,abs_of_nonneg ht.le]
    rw [hA]
    have hT:t*‖f‖≤Real.sqrt w:=by
      unfold t
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity:0<1+‖f‖)).mpr (by nlinarith [Real.sqrt_nonneg w])
    exact (pow_le_pow_left₀ (by positivity) hT 2).trans_eq (Real.sq_sqrt hw.le)

lemma inactive_factor (m:𝕜) (ψ:E) (φ:F) {w:ℝ} (hw:0<w)
    (h:¬(m≠0∧ψ≠0∧φ≠0)):
    ∃ a b:𝕜,a*star b=m ∧ ‖a • φ‖^2≤w ∧ ‖b • ψ‖^2≤w:=by
  by_cases hm:m=0
  · refine ⟨0,0,by simp [hm],by simpa using hw.le,by simpa using hw.le⟩
  by_cases hp:ψ=0
  · obtain ⟨a,ha,hA⟩:=small_factor_norm (𝕜:=𝕜) φ hw
    refine ⟨a,star (m/a),?_,hA,by simpa [hp] using hw.le⟩
    rw [star_star];field_simp [ha]
  have hφ:φ=0:=by by_contra hn;exact h ⟨hm,hp,hn⟩
  obtain ⟨b,hb,hB⟩:=small_factor_norm (𝕜:=𝕜) ψ hw
  refine ⟨m/star b,b,?_,by simpa [hφ] using hw.le,hB⟩
  exact div_mul_cancel₀ _ ((map_ne_zero (starRingEnd 𝕜)).mpr hb)

lemma small_energy (a:𝕜) (f x:E) {w:ℝ} (h:‖a • f‖^2≤w) (hx:‖x‖≤1):
    ‖inner 𝕜 (a • f) x‖^2≤w:=
  (pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg (a • f)))) 2).trans h

lemma geometric_allowance {η:ℝ} (hη:0<η) (s:Finset ℕ):
    (∑ i∈s,η/2/2^i)≤η:=by
  calc
    _≤∑' i:ℕ,η/2/2^i:=(summable_geometric_two' η).sum_le_tsum s (fun i _=>by positivity)
    _=η:=tsum_geometric_two' η

/-- Extend positive active weights to exact factors for every index,
including all one-sided zero operators, spending an explicit extra η. -/
theorem extend_active_weights (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F)
    {M η:ℝ} (hη:0<η)
    (t:Active m ψ φ→ℝ) (ht:∀ i,0<t i)
    (hP:∀ s:Finset (Active m ψ φ),∀ y:F,‖y‖≤1→
      ∑ i∈s,t i*‖inner 𝕜 (φ i.1) y‖^2≤M)
    (hQ:∀ s:Finset (Active m ψ φ),∀ x:E,‖x‖≤1→
      ∑ i∈s,‖m i.1‖^2/t i*‖inner 𝕜 (ψ i.1) x‖^2≤M):
    ∃ α β:ℕ→𝕜,(∀ i,α i*star (β i)=m i) ∧
      seriesBessel (𝕜:=𝕜) (fun i=>α i • φ i)≤ENNReal.ofReal (M+η) ∧
      seriesBessel (𝕜:=𝕜) (fun i=>β i • ψ i)≤ENNReal.ofReal (M+η):=by
  classical
  let P:=fun i:ℕ=>m i≠0∧ψ i≠0∧φ i≠0
  let w:=fun i:ℕ=>η/2/2^i
  have hChoice (i:ℕ):∃ a b:𝕜,a*star b=m i ∧
      (∀ h:P i,‖a‖^2=t ⟨i,h⟩ ∧ ‖b‖^2=‖m i‖^2/t ⟨i,h⟩) ∧
      (¬P i→‖a • φ i‖^2≤w i ∧ ‖b • ψ i‖^2≤w i):=by
    by_cases h:P i
    · obtain ⟨a,b,hab,hA,hB⟩:=factor_from_weight (m i) (ht ⟨i,h⟩)
      exact ⟨a,b,hab,fun _=>⟨hA,hB⟩,fun hn=>False.elim (hn h)⟩
    · obtain ⟨a,b,hab,hA,hB⟩:=inactive_factor (m i) (ψ i) (φ i) (show 0<w i by unfold w;positivity) h
      exact ⟨a,b,hab,fun hh=>False.elim (h hh),fun _=>⟨hA,hB⟩⟩
  choose α β hfac hAct hInact using hChoice
  refine ⟨α,β,hfac,?_,?_⟩
  · apply seriesBessel_le_of_bound
    intro s y hy
    rw [←sum_filter_add_sum_filter_not s P]
    apply add_le_add
    · have H:=hP (s.subtype P) y hy
      have he:(∑ i∈s.filter P,‖inner 𝕜 (α i • φ i) y‖^2)=
          ∑ i∈s.subtype P,t i*‖inner 𝕜 (φ i.1) y‖^2:=by
        calc
          _=∑ i∈s.subtype P,‖inner 𝕜 (α i.1 • φ i.1) y‖^2:=by
            exact (sum_subtype_eq_sum_filter (s:=s) (fun i=>‖inner 𝕜 (α i • φ i) y‖^2) (p:=P)).symm
          _=_:=by
            apply sum_congr rfl;intro i _
            rw [scaledMoment,(hAct i.1 i.2).1]
      exact he ▸ H
    · exact (sum_le_sum (fun i hi=>small_energy _ _ y (hInact i (mem_filter.mp hi).2).1 hy)).trans (geometric_allowance hη _)
  · apply seriesBessel_le_of_bound
    intro s x hx
    rw [←sum_filter_add_sum_filter_not s P]
    apply add_le_add
    · have H:=hQ (s.subtype P) x hx
      have he:(∑ i∈s.filter P,‖inner 𝕜 (β i • ψ i) x‖^2)=
          ∑ i∈s.subtype P,‖m i.1‖^2/t i*‖inner 𝕜 (ψ i.1) x‖^2:=by
        calc
          _=∑ i∈s.subtype P,‖inner 𝕜 (β i.1 • ψ i.1) x‖^2:=by
            exact (sum_subtype_eq_sum_filter (s:=s) (fun i=>‖inner 𝕜 (β i • ψ i) x‖^2) (p:=P)).symm
          _=_:=by
            apply sum_congr rfl;intro i _
            rw [scaledMoment,(hAct i.1 i.2).2]
      exact he ▸ H
    · exact (sum_le_sum (fun i hi=>small_energy _ _ x (hInact i (mem_filter.mp hi).2).2 hx)).trans (geometric_allowance hη _)

end
end R369.Actual
