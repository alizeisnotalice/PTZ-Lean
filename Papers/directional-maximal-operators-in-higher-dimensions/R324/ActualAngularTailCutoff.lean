import R324.ActualAnnularTailJumpAtom
import R324.ActualAngularSymbolLinearity
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def angularPiece {n:ℕ}(K:Circle→ℂ):Option (Fin n)→Circle→ℂ
  | none=>angularAtom K (angularLowBand K)
  | some m=>angularAtom K (angularDyadicBand K m.1)
lemma angularPiece_measurable {K:Circle→ℂ}(hmK:Measurable K){n:ℕ}(i:Option (Fin n)):
    Measurable (angularPiece K i):=by
  cases i with
  | none=>exact angularAtom_measurable hmK (angularLowBand_measurable hmK)
  | some m=>exact angularAtom_measurable hmK (angularDyadicBand_measurable hmK m.1)
lemma angularPiece_integrable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb){n:ℕ}(i:Option (Fin n)):
    Integrable (angularPiece K i) circleProb:=by
  cases i with
  | none=>exact angularAtom_integrable hK (angularLowBand_measurable hmK)
  | some m=>exact angularAtom_integrable hK (angularDyadicBand_measurable hmK m.1)

lemma FourierFunctionClass.ext_of_fourier {f g:Plane→ℂ}(hf:FourierFunctionClass f)(hg:FourierFunctionClass g)
    (h:∀ξ,𝓕 f ξ=𝓕 g ξ):f=g:=by
  have he:𝓕 f=𝓕 g:=funext h
  funext x
  calc
    f x=𝓕⁻ (𝓕 f) x:=(congrFun (hf.continuous.fourier_inversion hf.integrable hf.fourier) x).symm
    _=𝓕⁻ (𝓕 g) x:=by rw [he]
    _=g x:=congrFun (hg.continuous.fourier_inversion hg.integrable hg.fourier) x

lemma annularTail_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (annularTail K S l f) ξ=(∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ)*𝓕 f ξ:=
  dyadicAnnuliSum_fourier hmK hK _ hf.continuous.measurable hf.integrable ξ

lemma actual_annularTail_cutoff_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    annularTail (angularAtom K (angularCutoff K n)) S l f x=
      ∑i:Option (Fin n),annularTail (angularPiece K i) S l f x:=by
  let Q:=angularAtom K (angularCutoff K n)
  have hmQ:=angularAtom_measurable hmK (angularCutoff_measurable hmK n)
  have hQ:=angularAtom_integrable hK (angularCutoff_measurable hmK n)
  have hC:∀i:Option (Fin n),FourierFunctionClass (annularTail (angularPiece K i) S l f):=
    fun i=>hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S l
  apply congrFun (FourierFunctionClass.ext_of_fourier (hf.annularTail hmQ hQ S l)
    (FourierFunctionClass.sum Finset.univ _ (fun i _=>hC i)) _)
  intro ξ
  rw [annularTail_fourier hmQ hQ S l hf ξ,
    actual_fourier_sum Finset.univ _ (fun i _=>(hC i).integrable)]
  simp_rw [annularTail_fourier (angularPiece_measurable hmK _) (angularPiece_integrable hmK hK _) S l hf ξ]
  rw [←Finset.sum_mul,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.sum_option]
  change actualAnnularSymbol Q ((2:ℝ)^j) ξ=actualAnnularSymbol (angularAtom K (angularLowBand K)) ((2:ℝ)^j) ξ+
    ∑m:Fin n,actualAnnularSymbol (angularAtom K (angularDyadicBand K m.1)) ((2:ℝ)^j) ξ
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) ((2:ℝ)^j) ξ) n]
  exact actualAnnularSymbol_sum_cutoff hmK hK n _ _

lemma angularAtom_mass_le_total {K:Circle→ℂ}(hK:Integrable K circleProb){E:Set Circle}(hmE:MeasurableSet E):
    angularAtomMass K E≤∫z,‖K z‖ ∂circleProb:=by
  unfold angularAtomMass
  apply integral_mono (hK.indicator hmE).norm hK.norm
  intro z
  by_cases hz:z∈E <;> simp [hz]
lemma annularSymbol_cutoff_uniform {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (n:ℕ)(R:ℝ)(ξ:Plane):
    ‖actualAnnularSymbol (angularAtom K (angularCutoff K n)) R ξ‖≤2*(∫z,‖K z‖ ∂circleProb):=by
  let E:=angularCutoff K n
  have hmE:=angularCutoff_measurable hmK n
  have hQ:=angularAtom_integrable hK hmE
  have hmQ:=angularAtom_measurable hmK hmE
  by_cases hξ:ξ=0
  · subst ξ
    rw [annularSymbol_at_zero hmQ hQ (angularAtom_zero hK hmE),norm_zero]
    positivity
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  exact (annularSymbol_uniform hmQ hQ (R:=R) (norm_pos_iff.mpr hξ)).trans <|
    (angularAtom_L1 hK hmE).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (angularAtom_mass_le_total hK hmE) (by norm_num)))

/-- Actual cutoff family converges pointwise on all genuine Fourier-L1
test functions, by exact angular-symbol convergence and inversion. -/
theorem actual_annularTail_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>annularTail (angularAtom K (angularCutoff K n)) S l f x) atTop (𝓝 (annularTail K S l f x)):=by
  let Q:ℕ→Circle→ℂ:=fun n=>angularAtom K (angularCutoff K n)
  let B:ℝ:=S.card*(2*(∫z,‖K z‖ ∂circleProb))
  have hmQ:∀n,Measurable (Q n):=fun n=>angularAtom_measurable hmK (angularCutoff_measurable hmK n)
  have hQ:∀n,Integrable (Q n) circleProb:=fun n=>angularAtom_integrable hK (angularCutoff_measurable hmK n)
  apply actual_fourier_dominated_pointwise_limit _ _ (fun n=>hf.annularTail (hmQ n) (hQ n) S l)
    (hf.annularTail hmK hK S l) (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [annularTail_fourier (hmQ n) (hQ n) S l hf ξ,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _=>annularSymbol_cutoff_uniform hmK hK n ((2:ℝ)^j) ξ)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  · intro ξ
    simp_rw [annularTail_fourier (hmQ _) (hQ _) S l hf ξ,annularTail_fourier hmK hK S l hf ξ]
    exact (tendsto_finset_sum _ (fun j _=>actualAnnularSymbol_cutoff_tendsto hmK hK hZero ((2:ℝ)^j) ξ)).mul_const (𝓕 f ξ)
end
end R324
