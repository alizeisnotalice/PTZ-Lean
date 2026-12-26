import R193.ActualLocalizationLine

/-! True arbitrary real Banach affine tails, reducing the compact-support
problem to the preceding proved line localization and scalar affine theorem. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 2000000

theorem vpScalarLine_affine_two_points {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : VectorPolynomial n E}
    (hP : vpDegreeLE P 1) (m v : RealCoords n) (φ : E→L[ℝ]ℝ) (a b s : ℝ) :
    (vpScalarLine P m v φ).eval ((1-s)*a+s*b) =
      (1-s)*(vpScalarLine P m v φ).eval a+s*(vpScalarLine P m v φ).eval b := by
  obtain ⟨c,d,he⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    (vpScalarLine_degree hP m v φ)
  rw [he]
  simp
  ring

theorem vpAffine_two_point_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : VectorPolynomial n E}
    (hP : vpDegreeLE P 1) (m v : RealCoords n) {a b x u d : ℝ}
    (hab : a<b) (hu : 0≤u) (hd : 1≤d)
    (ha : vpSize P (vpLine m v a)≤u) (hb : vpSize P (vpLine m v b)≤u)
    (hx : |x-(a+b)/2|≤d*((b-a)/2)) :
    vpSize P (vpLine m v x)≤d*u := by
  obtain ⟨φ,hφ,hφeq⟩ := exists_dual_vector'' ℝ (vpEval P (vpLine m v x))
  let Q := vpScalarLine P m v φ
  have hqa : |Q.eval a|≤u := by
    rw [show Q.eval a=φ (vpEval P (vpLine m v a)) from vpScalarLine_eval _ _ _ _ _,←Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans ha)
  have hqb : |Q.eval b|≤u := by
    rw [show Q.eval b=φ (vpEval P (vpLine m v b)) from vpScalarLine_eval _ _ _ _ _,←Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans hb)
  let s := (x-a)/(b-a)
  have hx' : (1-s)*a+s*b=x := by
    dsimp [s]
    field_simp [sub_ne_zero.mpr (Ne.symm hab.ne)]
    <;> ring
  have hs0 : (1-d)/2≤s := by
    apply (le_div_iff₀ (sub_pos.mpr hab)).2
    nlinarith [abs_le.mp hx |>.1]
  have hs1 : s≤(1+d)/2 := by
    unfold s
    apply (div_le_iff₀ (sub_pos.mpr hab)).2
    nlinarith [abs_le.mp hx |>.2]
  have hsum : |1-s|+|s|≤d := by
    rcases le_total s 0 with h|h
    · rw [abs_of_nonneg (by linarith : 0≤1-s),abs_of_nonpos h]
      linarith
    · rw [abs_of_nonneg h]
      rcases le_total s 1 with h'|h'
      · rw [abs_of_nonneg (by linarith : 0≤1-s)]
        linarith
      · rw [abs_of_nonpos (by linarith : 1-s≤0)]
        linarith
  have H := vpScalarLine_affine_two_points hP m v φ a b s
  change Q.eval ((1-s)*a+s*b)=(1-s)*Q.eval a+s*Q.eval b at H
  rw [hx'] at H
  have H' : |Q.eval x|≤d*u := calc
    |Q.eval x|=|(1-s)*Q.eval a+s*Q.eval b| := by rw [H]
    _≤|(1-s)*Q.eval a|+|s*Q.eval b| := abs_add_le _ _
    _≤|1-s| * u+|s| * u := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hqa (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hqb (abs_nonneg _))
    _=(|1-s|+|s|) * u := by ring
    _≤d*u := mul_le_mul_of_nonneg_right hsum hu
  rw [show Q.eval x=φ (vpEval P (vpLine m v x)) from vpScalarLine_eval _ _ _ _ _,hφeq] at H'
  change |‖vpEval P (vpLine m v x)‖|≤d*u at H'
  rw [abs_of_nonneg (norm_nonneg _)] at H'
  exact H'

namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

theorem ambient_mass_mono_ae (Λ : State K) {A B : Set (RealCoords n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ᵐ x : K ∂law Λ, x.val∈A→x.val∈B) :
    (ambientLaw Λ).real A≤(ambientLaw Λ).real B := by
  rw [ambientLaw_real _ hA,ambientLaw_real _ hB]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem ambient_mass_zero_ae (Λ : State K) {A : Set (RealCoords n)}
    (hA : MeasurableSet A) (h : ∀ᵐ x : K ∂law Λ, x.val∉A) :
    (ambientLaw Λ).real A=0 := by
  apply le_antisymm _ measureReal_nonneg
  have H : (ambientLaw Λ).real A≤(ambientLaw Λ).real ∅ :=
    ambient_mass_mono_ae Λ hA MeasurableSet.empty
      (h.mono fun x hx hxA=>False.elim (hx hxA))
  simpa using H

def lineCoordinate (m v : RealCoords n) (k : Fin n) (x : RealCoords n) : ℝ :=
  (x k-m k)/v k

theorem lineCoordinate_continuous (m v : RealCoords n) (k : Fin n) :
    Continuous (lineCoordinate m v k) :=
  ((continuous_apply k).sub continuous_const).div_const _

theorem lineCoordinate_affine (m v : RealCoords n) (k : Fin n) :
    IsActualAffine (lineCoordinate m v k) := by
  intro x y s
  unfold lineCoordinate
  change ((1-s)*x k+s*y k-m k)/v k=(1-s)*((x k-m k)/v k)+s*((y k-m k)/v k)
  ring

theorem lineCoordinate_on_line (m v : RealCoords n) (k : Fin n) (hk : v k≠0) (t : ℝ) :
    lineCoordinate m v k (m+t•v)=t := by
  unfold lineCoordinate
  change (m k+t*v k-m k)/v k=t
  apply (div_eq_iff hk).2
  ring

theorem vpLine_eq_add_smul (m v : RealCoords n) (t : ℝ) :
    vpLine m v t=m+t•v := rfl

def actualLine (m v : RealCoords n) (k : Fin n) : Set (RealCoords n) :=
  {x | x=vpLine m v (lineCoordinate m v k x)}

theorem actualLine_closed (m v : RealCoords n) (k : Fin n) :
    IsClosed (actualLine m v k) := by
  have hcont : Continuous (vpLine m v) := continuous_pi (fun i=>by unfold vpLine; fun_prop)
  exact isClosed_eq continuous_id (hcont.comp (lineCoordinate_continuous _ _ _))

theorem actualLine_mem (m v : RealCoords n) (k : Fin n) (hk : v k≠0)
    {x : RealCoords n} (hx : ∃ t : ℝ, x=m+t•v) : x∈actualLine m v k := by
  obtain ⟨t,rfl⟩ := hx
  change m+t•v=vpLine m v (lineCoordinate m v k (m+t•v))
  rw [lineCoordinate_on_line _ _ _ hk,vpLine_eq_add_smul]

theorem affine_scalar_mass_comparison (Λ : State K) (hΛ : LogConcaveMeasure (ambientLaw Λ))
    {F E : Set (RealCoords n)} (hF : MeasurableSet F) (hE : MeasurableSet E)
    {f : RealCoords n→ℝ} (hf : Continuous f) (haff : IsActualAffine f)
    {r d : ℝ} (hr : 0<r) (hd : 1<d)
    (hsmall : ∀ᵐ x : K ∂law Λ, x.val∈F→|f x.val|≤r)
    (hlarge : ∀ᵐ x : K ∂law Λ, x.val∈E→d*r< |f x.val|) :
    (ambientLaw Λ).real E≤(1-(ambientLaw Λ).real F)^((1+d)/2) := by
  let μ := ambientLaw Λ
  let A := {x | |f x|≤r}
  have hA : MeasurableSet A := measurableSet_le hf.abs.measurable measurable_const
  have hB : MeasurableSet {x : RealCoords n | d*r< |f x|} :=
    measurableSet_lt measurable_const hf.abs.measurable
  have h0 : μ.real F≤μ.real A := ambient_mass_mono_ae Λ hF hA hsmall
  have h1 : μ.real E≤μ.real {x | d*r< |f x|} := ambient_mass_mono_ae Λ hE hB hlarge
  have hcompl := measureReal_add_measureReal_compl (μ:=μ) hA
  rw [measureReal_univ_eq_one] at hcompl
  have hAcompl : Aᶜ={x | r< |f x|} := by ext x; simp [A,not_le]
  rw [hAcompl] at hcompl
  have h2 : μ.real {x | r< |f x|}≤1-μ.real F := by linarith
  calc
    μ.real E≤μ.real {x | d*r< |f x|} := h1
    _≤(μ.real {x | r< |f x|})^((1+d)/2) := actual_scalar_affine_tail hΛ hf haff hr hd
    _≤(1-μ.real F)^((1+d)/2) :=
      Real.rpow_le_rpow measureReal_nonneg h2 (by linarith)

set_option maxHeartbeats 7000000 in
theorem affine_line_supported_closed_mass {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Λ : State K) (hΛ : LogConcaveMeasure (ambientLaw Λ)) (hK : IsCompact K)
    {P : VectorPolynomial n V} (hP : vpDegreeLE P 1) {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, d*u<vpSize P x)
    (m v : RealCoords n) (hline : ∀ᵐ x : K ∂law Λ, ∃ t : ℝ, x.val=m+t•v) :
    (ambientLaw Λ).real E≤(1-(ambientLaw Λ).real F)^((1+d)/2) := by
  let μ := ambientLaw Λ
  have hpow : 0≤(1-μ.real F)^((1+d)/2) :=
    Real.rpow_nonneg (sub_nonneg.mpr measureReal_le_one) _
  have htrivF : μ.real F=0→μ.real E≤(1-μ.real F)^((1+d)/2) := by
    intro h
    rw [h,sub_zero,Real.one_rpow]
    exact measureReal_le_one
  have htrivE : μ.real E=0→μ.real E≤(1-μ.real F)^((1+d)/2) := by
    intro h
    rw [h]
    exact hpow
  by_cases hv : v=0
  · have hpoint : ∀ᵐ x : K ∂law Λ, x.val=m := hline.mono (fun x hx=>by
      obtain ⟨t,ht⟩ := hx
      simpa [hv] using ht)
    by_cases hmF : m∈F
    · apply htrivE
      apply ambient_mass_zero_ae Λ hE.measurableSet
      filter_upwards [hpoint] with x hx
      rw [hx]
      intro hmem
      have h1 := hsmall m hmF
      have h2 := hlarge m hmem
      nlinarith
    · apply htrivF
      apply ambient_mass_zero_ae Λ hF.measurableSet
      filter_upwards [hpoint] with x hx
      simpa only [hx] using hmF
  · classical
    obtain ⟨k,hk⟩ : ∃ k : Fin n, v k≠0 := by
      by_contra! h
      exact hv (funext h)
    let c := lineCoordinate m v k
    let L := actualLine m v k
    have hc : Continuous c := lineCoordinate_continuous _ _ _
    have hAc : IsActualAffine c := lineCoordinate_affine _ _ _
    have hL : IsClosed L := actualLine_closed _ _ _
    have hμL : ∀ᵐ x : K ∂law Λ, x.val∈L := hline.mono (fun x hx=>actualLine_mem _ _ _ hk hx)
    let S := (K∩F)∩L
    have hS : IsCompact S := (hK.inter_right hF).inter_right hL
    by_cases hSnon : S.Nonempty
    swap
    · apply htrivF
      apply ambient_mass_zero_ae Λ hF.measurableSet
      filter_upwards [hμL] with x hx
      intro hxF
      exact hSnon ⟨x.val,⟨x.2,hxF⟩,hx⟩
    obtain ⟨xA,hxA,hmin⟩ := hS.exists_isMinOn hSnon hc.continuousOn
    obtain ⟨xB,hxB,hmax⟩ := hS.exists_isMaxOn hSnon hc.continuousOn
    let a := c xA
    let b := c xB
    have hab : a≤b := hmin hxB
    have hsa : vpSize P (vpLine m v a)≤u := by
      have he : xA=vpLine m v a := hxA.2
      rw [←he]
      exact hsmall _ hxA.1.2
    have hsb : vpSize P (vpLine m v b)≤u := by
      have he : xB=vpLine m v b := hxB.2
      rw [←he]
      exact hsmall _ hxB.1.2
    have hsrc : ∀ᵐ x : K ∂law Λ, x.val∈F→a≤c x.val∧c x.val≤b := by
      filter_upwards [hμL] with x hx hxF
      exact ⟨hmin ⟨⟨x.2,hxF⟩,hx⟩,hmax ⟨⟨x.2,hxF⟩,hx⟩⟩
    rcases eq_or_lt_of_le hab with heq|hlt
    · have hEcompact : IsCompact ((K∩E)∩L) := (hK.inter_right hE).inter_right hL
      let f : RealCoords n→ℝ := fun x=>c x-a
      have hf : Continuous f := hc.sub continuous_const
      have hAff : IsActualAffine f := by
        intro x y s
        change c ((1-s)•x+s•y)-a=(1-s)*(c x-a)+s*(c y-a)
        rw [hAc]
        ring
      have hpos : ∀ x∈(K∩E)∩L, 0< |f x| := by
        intro x hx
        apply abs_pos.mpr
        intro hzero
        have he : c x=a := sub_eq_zero.mp hzero
        have hxx : x=vpLine m v (c x) := hx.2
        rw [he] at hxx
        have H := hlarge x hx.1.2
        rw [hxx] at H
        nlinarith
      obtain ⟨ε,hε,hεmin⟩ := hEcompact.exists_forall_le' hf.abs.continuousOn hpos
      let r:=ε/(2*d)
      have hr : 0<r := div_pos hε (by linarith)
      apply affine_scalar_mass_comparison Λ hΛ hF.measurableSet hE.measurableSet hf hAff hr hd
      · filter_upwards [hsrc] with x hx hxF
        have h := hx hxF
        change |c x.val-a|≤r
        have he : c x.val=a := le_antisymm (h.2.trans_eq heq.symm) h.1
        rw [he,sub_self,abs_zero]
        exact hr.le
      · filter_upwards [hμL] with x hx hxE
        have h := hεmin x.val ⟨⟨x.2,hxE⟩,hx⟩
        have he : d*r=ε/2 := by
          unfold r
          have hd0 : d≠0 := by linarith
          field_simp
          <;> ring
        rw [he]
        linarith
    · let r:=(b-a)/2
      let f : RealCoords n→ℝ := fun x=>c x-(a+b)/2
      have hr : 0<r := by dsimp [r]; linarith
      have hf : Continuous f := hc.sub continuous_const
      have hAff : IsActualAffine f := by
        intro x y s
        change c ((1-s)•x+s•y)-(a+b)/2=(1-s)*(c x-(a+b)/2)+s*(c y-(a+b)/2)
        rw [hAc]
        ring
      apply affine_scalar_mass_comparison Λ hΛ hF.measurableSet hE.measurableSet hf hAff hr hd
      · filter_upwards [hsrc] with x hx hxF
        have h := hx hxF
        change |c x.val-(a+b)/2|≤(b-a)/2
        exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
      · filter_upwards [hμL] with x hx hxE
        apply lt_of_not_ge
        intro hs
        have he : x.val=vpLine m v (c x.val) := hx
        have H := vpAffine_two_point_bound hP m v hlt hu hd.le hsa hsb hs
        rw [←he] at H
        exact (not_le_of_gt (hlarge _ hxE)) H

set_option maxHeartbeats 3000000 in
/-- Actual compactly supported log-concave law, complete degree-one Banach
closed mass tail comparison. No unproved localization/dilation premise. -/
theorem actual_compact_Banach_affine_closed_mass {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Λ0 : State K) (hΛ0 : LogConcaveMeasure (ambientLaw Λ0)) (hK : IsCompact K) (hKc : Convex ℝ K)
    {P : VectorPolynomial n V} (hP : vpDegreeLE P 1) {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, d*u<vpSize P x) :
    (ambientLaw Λ0).real E≤(1-(ambientLaw Λ0).real F)^((1+d)/2) := by
  obtain ⟨Λ,m,v,hΛ,hFM,hEM,hline⟩ := actual_compact_logConcave_line_localization hK hKc hF hE Λ0 hΛ0
  exact hEM.trans ((affine_line_supported_closed_mass Λ hΛ hK hP hu hd hF hE hsmall hlarge m v hline).trans
    (Real.rpow_le_rpow (sub_nonneg.mpr measureReal_le_one) (by linarith) (by linarith)))

end CompactProbability
end
end R193.Actual
