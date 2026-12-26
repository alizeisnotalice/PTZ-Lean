import R324.ActualAngularModularBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def angularLowBand (K:Circle→ℂ):Set Circle:={z|‖K z‖<1}
def angularCutoff (K:Circle→ℂ)(N:ℕ):Set Circle:={z|‖K z‖<(2:ℝ)^N}
lemma angularLowBand_measurable {K:Circle→ℂ}(hmK:Measurable K):MeasurableSet (angularLowBand K):=
  measurableSet_lt hmK.norm measurable_const
lemma angularCutoff_measurable {K:Circle→ℂ}(hmK:Measurable K)(N:ℕ):MeasurableSet (angularCutoff K N):=
  measurableSet_lt hmK.norm measurable_const

lemma angularCutoff_split (K:Circle→ℂ)(N:ℕ):
    angularCutoff K (N+1)=angularCutoff K N∪angularDyadicBand K N:=by
  ext z
  change ‖K z‖<(2:ℝ)^(N+1) ↔ ‖K z‖<(2:ℝ)^N∨((2:ℝ)^N≤‖K z‖∧‖K z‖<(2:ℝ)^(N+1))
  have hP:(2:ℝ)^N≤(2:ℝ)^(N+1):=pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · intro hz
    by_cases h:‖K z‖<(2:ℝ)^N
    · exact Or.inl h
    · exact Or.inr ⟨le_of_not_gt h,hz⟩
  · rintro (h|h)
    · exact h.trans_le hP
    · exact h.2
lemma angularCutoff_disjoint_next (K:Circle→ℂ)(N:ℕ):
    Disjoint (angularCutoff K N) (angularDyadicBand K N):=by
  apply Set.disjoint_left.mpr
  intro z h1 h2
  exact not_lt_of_ge h2.1 h1

lemma angularAtom_union {K:Circle→ℂ}{E F:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)(hmF:MeasurableSet F)
    (hd:Disjoint E F):
    angularAtom K (E∪F)=fun z=>angularAtom K E z+angularAtom K F z:=by
  have he:((E∪F).indicator K)=fun z=>E.indicator K z+F.indicator K z:=Set.indicator_union_of_disjoint hd K
  unfold angularAtom
  rw [he,integral_add (hK.indicator hmE) (hK.indicator hmF)]
  funext z
  change E.indicator K z+F.indicator K z-_=(E.indicator K z-_) +(F.indicator K z-_)
  ring

/-- The actual truncation into low and complete dyadic bands, with mean
subtraction exactly restored, not a formal decomposition assumption. -/
theorem angularAtom_cutoff_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(N:ℕ)(z:Circle):
    angularAtom K (angularCutoff K N) z=
      angularAtom K (angularLowBand K) z+∑m∈Finset.range N,angularAtom K (angularDyadicBand K m) z:=by
  induction N with
  | zero =>
    have he:angularCutoff K 0=angularLowBand K:=by ext z;simp [angularCutoff,angularLowBand]
    rw [he]
    simp
  | succ N ih =>
    rw [angularCutoff_split,angularAtom_union hK (angularCutoff_measurable hmK N)
      (angularDyadicBand_measurable hmK N) (angularCutoff_disjoint_next K N),Finset.sum_range_succ]
    change angularAtom K (angularCutoff K N) z+angularAtom K (angularDyadicBand K N) z=_
    rw [ih]
    ring

lemma angularCutoff_tail_norm_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    Tendsto (fun N:ℕ=>∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb) atTop (𝓝 0):=by
  have hDom:∀N,∀ᵐz∂circleProb,‖(angularCutoff K N)ᶜ.indicator K z‖≤‖K z‖:=fun N=>
    Eventually.of_forall fun z=>by by_cases hz:z∈(angularCutoff K N)ᶜ <;> simp [hz]
  have hM:∀N,AEStronglyMeasurable (fun z=>‖(angularCutoff K N)ᶜ.indicator K z‖) circleProb:=fun N=>
    ((hmK.indicator (angularCutoff_measurable hmK N).compl).norm).aestronglyMeasurable
  have hPt:∀ᵐz∂circleProb,Tendsto (fun N:ℕ=>‖(angularCutoff K N)ᶜ.indicator K z‖) atTop (𝓝 (0:ℝ)):=by
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    have hE:∀ᶠN:ℕ in atTop,‖K z‖<(2:ℝ)^N:=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).eventually (eventually_gt_atTop ‖K z‖)
    filter_upwards [hE] with N hN
    have hz:z∈angularCutoff K N:=hN
    simp [Set.indicator_of_not_mem (show z∉(angularCutoff K N)ᶜ by simpa using hz)]
  have ht:Tendsto (fun N:ℕ=>∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb) atTop (𝓝 (∫z:Circle,(0:ℝ) ∂circleProb)):=by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hK.norm
    · exact hPt
    · exact Eventually.of_forall hM
    · exact Eventually.of_forall (fun N=>(hDom N).mono fun z hz=>by simpa using hz)
  simpa using ht
end
end R324
