import R366.CircleIntervalRange
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance zakBasisMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance zakBasisHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance zakBasisProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev SignalL2:=Lp ℂ 2 (volume:Measure ℝ)
abbrev CircleL2:=Lp ℂ 2 torusHaar

def zakInterval (k:ℤ):Set ℝ:=Ioc (-(k:ℝ)) (-(k:ℝ)+1)

lemma zakInterval_measurable (k:ℤ):MeasurableSet (zakInterval k):=measurableSet_Ioc
lemma zakInterval_cover:(⋃ k:ℤ,zakInterval k)=univ := by
  ext x
  simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
  refine ⟨1-⌈x⌉,?_⟩
  have h1:=Int.le_ceil x
  have h2:=Int.ceil_lt_add_one x
  change -(↑(1-⌈x⌉):ℝ)<x ∧ x≤ -(↑(1-⌈x⌉):ℝ)+1
  push_cast
  exact ⟨by linarith,by linarith⟩
lemma zakInterval_disjoint {k l:ℤ}(h:k≠l):Disjoint (zakInterval k) (zakInterval l):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change -(k:ℝ)<x ∧ x≤ -(k:ℝ)+1 at hx
  change -(l:ℝ)<x ∧ x≤ -(l:ℝ)+1 at hy
  rcases lt_or_gt_of_ne h with H|H
  · have H':(k:ℝ)+1≤l:=by exact_mod_cast (show k+1≤l by omega)
    linarith
  · have H':(l:ℝ)+1≤k:=by exact_mod_cast (show l+1≤k by omega)
    linarith

def localCharacter (i:Fin 2→ℤ)(x:ℝ):ℂ:=
  (zakInterval (i 1)).indicator (fun t=>fourier (i 0) (t:UnitAddCircle)) x

lemma localCharacter_memLp (i:Fin 2→ℤ):MemLp (localCharacter i) 2 volume := by
  unfold localCharacter
  have hI:volume (zakInterval (i 1))≠⊤:=by simp[zakInterval,Real.volume_Ioc]
  haveI:IsFiniteMeasure ((volume:Measure ℝ).restrict (zakInterval (i 1))):=⟨by simpa using lt_top_iff_ne_top.mpr hI⟩
  rw [memLp_indicator_iff_restrict (zakInterval_measurable _)]
  exact MemLp.of_le_mul (g:=fun _:ℝ=>(1:ℂ)) (c:=1) (memLp_const _)
    ((fourier (T:=1) (i 0)).continuous.comp (AddCircle.continuous_mk' 1)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x=>by rw [fourier_apply,Circle.norm_coe,norm_one,mul_one]))

def localBasisVector (i:Fin 2→ℤ):SignalL2:=(localCharacter_memLp i).toLp (localCharacter i)

lemma localBasisVector_ae (i:Fin 2→ℤ):localBasisVector i=ᵐ[volume] localCharacter i :=
  MemLp.coeFn_toLp _

lemma localBasis_inner_same {i j:Fin 2→ℤ}(h:i 1=j 1):
    inner ℂ (localBasisVector i) (localBasisVector j)=if i 0=j 0 then 1 else 0 := by
  have H: inner ℂ (localBasisVector i) (localBasisVector j)=
      ∫ x:ℝ, conj (localCharacter i x)*localCharacter j x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [localBasisVector_ae i,localBasisVector_ae j] with x hi hj
    simp [RCLike.inner_apply,hi,hj,mul_comm]
  rw [H]
  have hEq:(fun x:ℝ=>conj (localCharacter i x)*localCharacter j x)=
      (zakInterval (i 1)).indicator (fun x:ℝ=>conj (fourier (i 0) (x:UnitAddCircle))*fourier (j 0) (x:UnitAddCircle)):=by
    funext x
    by_cases hx:x∈zakInterval (i 1)
    · simp [localCharacter,←h,hx,indicator_of_mem]
    · simp [localCharacter,←h,hx,indicator_of_notMem]
  rw [hEq,integral_indicator (zakInterval_measurable _)]
  have hI:=AddCircle.integral_preimage (1:ℝ) (-(i 1:ℤ):ℝ)
    (fun u:UnitAddCircle=>conj (fourier (i 0) u)*fourier (j 0) u)
  change (∫ x in zakInterval (i 1),conj (fourier (i 0) (x:UnitAddCircle))*fourier (j 0) (x:UnitAddCircle)) =
    ∫ u:UnitAddCircle,conj (fourier (i 0) u)*fourier (j 0) u ∂(AddCircle.measureSpace (1:ℝ)).volume at hI
  rw [←torusHaar_eq_standard] at hI
  rw [hI]
  have H':inner ℂ (fourierLp (T:=1) 2 (i 0)) (fourierLp (T:=1) 2 (j 0))=if i 0=j 0 then 1 else 0:=
    (orthonormal_iff_ite.mp (orthonormal_fourier (T:=1))) _ _
  rw [ContinuousMap.inner_toLp] at H'
  simpa [torusHaar,mul_comm] using H'

lemma localBasis_inner_different {i j:Fin 2→ℤ}(h:i 1≠j 1):
    inner ℂ (localBasisVector i) (localBasisVector j)=0 := by
  rw [MeasureTheory.L2.inner_def]
  have H:(fun x:ℝ=>inner ℂ (localBasisVector i x) (localBasisVector j x))=ᵐ[volume] 0:=by
    filter_upwards [localBasisVector_ae i,localBasisVector_ae j] with x hi hj
    rw [hi,hj]
    by_cases hx:x∈zakInterval (i 1)
    · have hy:x∉zakInterval (j 1):=fun hy=>(Set.disjoint_left.mp (zakInterval_disjoint h) hx hy)
      simp [localCharacter,hx,hy]
    · simp [localCharacter,hx]
  rw [integral_congr_ae H]
  simp

theorem localBasis_orthonormal:Orthonormal ℂ localBasisVector := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h:i 1=j 1
  · rw [localBasis_inner_same h]
    congr 1
    apply propext
    constructor
    · intro h0;funext k;fin_cases k <;> assumption
    · rintro rfl;rfl
  · have h':i≠j:=fun H=>h (congrFun H 1)
    rw [localBasis_inner_different h,if_neg h']

/-- Actual L² restriction to one integer interval, transported to the circle. -/
def signalSlice (f:SignalL2)(k:ℤ):CircleL2:=
  ((Lp.memLp f).mono_measure (Measure.restrict_le_self (s:=zakInterval k)) |>.comp_measurePreserving (intRep_measurePreserving (-(k:ℝ)))).toLp
    (fun u=>f (intRep (-(k:ℝ)) u))

lemma signalSlice_ae (f:SignalL2)(k:ℤ):signalSlice f k=ᵐ[torusHaar] fun u=>f (intRep (-(k:ℝ)) u):=
  MemLp.coeFn_toLp _

lemma signalSlice_fourier (f:SignalL2)(i:Fin 2→ℤ):
    (fourierBasis (T:=1)).repr (signalSlice f (i 1)) (i 0) = inner ℂ (localBasisVector i) f := by
  rw [fourierBasis_repr, fourierCoeff]
  rw [MeasureTheory.L2.inner_def]
  have H: (∫ x:ℝ,inner ℂ (localBasisVector i x) (f x))=
      ∫ x in zakInterval (i 1),conj (fourier (i 0) (x:UnitAddCircle))*f x := by
    rw [←integral_indicator (zakInterval_measurable _)]
    apply integral_congr_ae
    filter_upwards [localBasisVector_ae i] with x hx
    rw [hx]
    by_cases h:x∈zakInterval (i 1)
    · simp [localCharacter,h,RCLike.inner_apply,mul_comm]
    · simp [localCharacter,h]
  rw [H]
  unfold zakInterval
  change (∫ t:UnitAddCircle,fourier (-i 0) t • (signalSlice f (i 1)) t ∂torusHaar)=_
  rw [←intRep_integral (-(i 1:ℤ):ℝ) (fun x=>conj (fourier (i 0) (x:UnitAddCircle))*f x)]
  apply integral_congr_ae
  filter_upwards [signalSlice_ae f (i 1)] with u hu
  rw [hu,intRep_coe,smul_eq_mul,fourier_neg]

theorem localBasis_complete:(Submodule.span ℂ (range localBasisVector))ᗮ=⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  have hzero:∀ i:Fin 2→ℤ,inner ℂ (localBasisVector i) f=0:=
    fun i=>(Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨i,rfl⟩)
  have hSlice:∀ k,signalSlice f k=0:=by
    intro k
    apply (fourierBasis (T:=1)).repr.injective
    apply lp.ext
    funext n
    rw [map_zero,lp.coeFn_zero]
    change (fourierBasis (T:=1)).repr (signalSlice f k) n = 0
    exact signalSlice_fourier f ![n,k] |>.trans (hzero ![n,k])
  have hAE:∀ k:ℤ,∀ᵐ x:ℝ ∂volume.restrict (zakInterval k),f x=0 := by
    intro k
    have H:=signalSlice_ae f k
    rw [hSlice k] at H
    have H':∀ᵐ u:UnitAddCircle ∂torusHaar,f (intRep (-(k:ℝ)) u)=0:=by
      filter_upwards [H,(Lp.coeFn_zero ℂ 2 torusHaar)] with u hu h0
      exact hu.symm.trans (by simpa using h0)
    have Hmk:∀ᵐ x:ℝ ∂volume.restrict (zakInterval k),f (intRep (-(k:ℝ)) (x:UnitAddCircle))=0:=
      (interval_mk_measurePreserving (-(k:ℝ))).quasiMeasurePreserving.ae H'
    filter_upwards [Hmk,ae_restrict_mem (zakInterval_measurable k)] with x hx hI
    rwa [intRep_ofReal hI] at hx
  apply Lp.ext
  have H:∀ᵐ x:ℝ ∂volume.restrict (⋃ k:ℤ,zakInterval k),f x=0:=(ae_restrict_iUnion_iff _ _).mpr hAE
  rw [zakInterval_cover,Measure.restrict_univ] at H
  filter_upwards [H,(Lp.coeFn_zero ℂ 2 (volume:Measure ℝ))] with x h1 h2
  exact h1.trans h2.symm

def realZakBasis:HilbertBasis (Fin 2→ℤ) ℂ SignalL2:=
  HilbertBasis.mkOfOrthogonalEqBot localBasis_orthonormal localBasis_complete

/-- Actual unitary Zak transformation on the entire complex L² signal space. -/
def actualZak : SignalL2 ≃ₗᵢ[ℂ] TorusL2 :=
  realZakBasis.repr.trans (UnitAddTorus.mFourierBasis (d:=Fin 2)).repr.symm

theorem actualZak_coeff (f:SignalL2)(i:Fin 2→ℤ):
    UnitAddTorus.mFourierCoeff (actualZak f) i= inner ℂ (localBasisVector i) f := by
  rw [←UnitAddTorus.mFourierBasis_repr]
  change (UnitAddTorus.mFourierBasis (d:=Fin 2)).repr ((UnitAddTorus.mFourierBasis (d:=Fin 2)).repr.symm (realZakBasis.repr f)) i=_
  rw [LinearIsometryEquiv.apply_symm_apply,HilbertBasis.repr_apply_apply]
  have H:⇑realZakBasis=localBasisVector:=HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  rw [H]

end
end R366
