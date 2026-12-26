import R324.ActualAngularPartialSum
import R324.ActualAnnularSymbolEstimates
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma angularAnnulusMultiplier_add {K L:Circle→ℂ}(hK:Integrable K circleProb)(hL:Integrable L circleProb)(s:ℝ)(w:ℂ):
    angularAnnulusMultiplier (fun z=>K z+L z) s w=angularAnnulusMultiplier K s w+angularAnnulusMultiplier L s w:=by
  unfold angularAnnulusMultiplier
  simp_rw [add_mul]
  exact integral_add (angularAnnulusMultiplier_integrable hK s w) (angularAnnulusMultiplier_integrable hL s w)
lemma angularAnnulusMultiplier_sub {K L:Circle→ℂ}(hK:Integrable K circleProb)(hL:Integrable L circleProb)(s:ℝ)(w:ℂ):
    angularAnnulusMultiplier (fun z=>K z-L z) s w=angularAnnulusMultiplier K s w-angularAnnulusMultiplier L s w:=by
  unfold angularAnnulusMultiplier
  simp_rw [sub_mul]
  exact integral_sub (angularAnnulusMultiplier_integrable hK s w) (angularAnnulusMultiplier_integrable hL s w)
lemma angularAnnulusMultiplier_bound (K:Circle→ℂ)(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    ‖angularAnnulusMultiplier K s w‖≤∫z,‖K z‖ ∂circleProb:=by
  unfold angularAnnulusMultiplier
  refine (norm_integral_le_integral_norm _).trans (integral_mono (angularAnnulusMultiplier_integrable hK s w).norm hK.norm ?_)
  intro z
  change ‖K z*radialOscillation (s*((z:ℂ)*w).re)‖≤‖K z‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (radialOscillation_uniform _)

lemma angularAnnulusMultiplier_sum_cutoff {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(s:ℝ)(w:ℂ):
    angularAnnulusMultiplier (angularAtom K (angularCutoff K N)) s w=
      angularAnnulusMultiplier (angularAtom K (angularLowBand K)) s w+
        ∑m∈Finset.range N,angularAnnulusMultiplier (angularAtom K (angularDyadicBand K m)) s w:=by
  induction N with
  | zero =>
    have he:angularCutoff K 0=angularLowBand K:=by ext z;simp [angularCutoff,angularLowBand]
    rw [he]
    simp
  | succ N ih =>
    rw [angularCutoff_split,angularAtom_union hK (angularCutoff_measurable hmK N)
      (angularDyadicBand_measurable hmK N) (angularCutoff_disjoint_next K N)]
    rw [angularAnnulusMultiplier_add (angularAtom_integrable hK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularDyadicBand_measurable hmK N)),ih,Finset.sum_range_succ]
    ring
lemma actualAnnularSymbol_sum_cutoff {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(R:ℝ)(ξ:Plane):
    actualAnnularSymbol (angularAtom K (angularCutoff K N)) R ξ=
      actualAnnularSymbol (angularAtom K (angularLowBand K)) R ξ+
        ∑m∈Finset.range N,actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) R ξ:=by
  by_cases hξ:ξ=0
  · subst ξ
    rw [annularSymbol_at_zero (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularCutoff_measurable hmK N)) (angularAtom_zero hK (angularCutoff_measurable hmK N)),
      annularSymbol_at_zero (angularAtom_measurable hmK (angularLowBand_measurable hmK))
      (angularAtom_integrable hK (angularLowBand_measurable hmK)) (angularAtom_zero hK (angularLowBand_measurable hmK))]
    have hB:∀m:ℕ,actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) R 0=0:=fun m=>
      annularSymbol_at_zero (angularAtom_measurable hmK (angularDyadicBand_measurable hmK m))
      (angularAtom_integrable hK (angularDyadicBand_measurable hmK m)) (angularAtom_zero hK (angularDyadicBand_measurable hmK m)) R
    simp [hB]
  · have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
    rw [annularSymbol_angular_eq (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularCutoff_measurable hmK N)) R ξ hξp,
      annularSymbol_angular_eq (angularAtom_measurable hmK (angularLowBand_measurable hmK))
      (angularAtom_integrable hK (angularLowBand_measurable hmK)) R ξ hξp]
    have hB:∀m:ℕ,actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) R ξ=
      angularAnnulusMultiplier (angularAtom K (angularDyadicBand K m)) (2*π*R*‖ξ‖) (-conj (planeComplex ξ)/(‖ξ‖:ℂ)):=fun m=>
      annularSymbol_angular_eq (angularAtom_measurable hmK (angularDyadicBand_measurable hmK m))
      (angularAtom_integrable hK (angularDyadicBand_measurable hmK m)) R ξ hξp
    simp_rw [hB]
    exact angularAnnulusMultiplier_sum_cutoff hmK hK N _ _

lemma angularAtom_cutoff_error {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(N:ℕ):
    (fun z=>K z-angularAtom K (angularCutoff K N) z)=angularAtom K (angularCutoff K N)ᶜ:=by
  let E:=angularCutoff K N
  have hE:MeasurableSet E:=angularCutoff_measurable hmK N
  have he:∀z,K z=E.indicator K z+Eᶜ.indicator K z:=by
    intro z
    by_cases hz:z∈E <;> simp [hz]
  have hM:(∫z,E.indicator K z ∂circleProb)+(∫z,Eᶜ.indicator K z ∂circleProb)=0:=by
    rw [←integral_add (hK.indicator hE) (hK.indicator hE.compl),←integral_congr_ae (Eventually.of_forall he)]
    exact hZero
  funext z
  change K z-(E.indicator K z-∫w,E.indicator K w ∂circleProb)=Eᶜ.indicator K z-∫w,Eᶜ.indicator K w ∂circleProb
  rw [he]
  linear_combination hM

theorem actualAnnularSymbol_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(R:ℝ)(ξ:Plane):
    Tendsto (fun N:ℕ=>actualAnnularSymbol (angularAtom K (angularCutoff K N)) R ξ) atTop (𝓝 (actualAnnularSymbol K R ξ)):=by
  by_cases hξ:ξ=0
  · subst ξ
    rw [annularSymbol_at_zero hmK hK hZero]
    have hEq:∀N:ℕ,actualAnnularSymbol (angularAtom K (angularCutoff K N)) R 0=0:=fun N=>
      annularSymbol_at_zero (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularCutoff_measurable hmK N)) (angularAtom_zero hK (angularCutoff_measurable hmK N)) R
    simp_rw [hEq]
    exact tendsto_const_nhds
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  let s:ℝ:=2*π*R*‖ξ‖
  let w:ℂ:=-conj (planeComplex ξ)/(‖ξ‖:ℂ)
  have hF:∀N:ℕ,‖actualAnnularSymbol (angularAtom K (angularCutoff K N)) R ξ-actualAnnularSymbol K R ξ‖≤
      2*(∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb):=by
    intro N
    have hE:=angularCutoff_measurable hmK N
    have hQ:=angularAtom_integrable hK hE
    rw [norm_sub_rev,annularSymbol_angular_eq hmK hK R ξ hξp,
      annularSymbol_angular_eq (angularAtom_measurable hmK hE) hQ R ξ hξp,
      ←angularAnnulusMultiplier_sub hK hQ,angularAtom_cutoff_error hmK hK hZero N]
    refine (angularAnnulusMultiplier_bound _ (angularAtom_integrable hK hE.compl) s w).trans ?_
    have hh:=angularAtom_L1 hK hE.compl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hh
  have ht:Tendsto (fun N:ℕ=>2*(∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=2)).mul (angularCutoff_tail_norm_tendsto hmK hK)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) hF ht)
end
end R324
