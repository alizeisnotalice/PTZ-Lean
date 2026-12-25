import R407.ActualFourierMat
namespace R407
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

section CountedL2
variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
variable (μ:Measure X) [SigmaFinite μ]

abbrev FiberFamily := lp (fun _ : I=>Lp ℂ 2 μ) 2
abbrev ProductL2 := Lp ℂ 2 (μ.prod (Measure.count:Measure I))

lemma actualLp2_energy {A : Type*} [MeasurableSpace A] {ν:Measure A} (f:Lp ℂ 2 ν) :
    ENNReal.ofReal (‖f‖^2)=∫⁻ x,‖f x‖ₑ^2 ∂ν := by
  rw [Lp.norm_def,←ENNReal.toReal_pow,ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))]
  rw [eLpNorm_eq_eLpNorm' (by norm_num:(2:ℝ≥0∞) ≠ 0) (by norm_num:(2:ℝ≥0∞) ≠ ⊤)]
  simp only [eLpNorm',ENNReal.toReal_ofNat]
  rw [←ENNReal.rpow_natCast _ 2,←ENNReal.rpow_mul]
  norm_num

lemma memLp2_of_energy {A : Type*} [MeasurableSpace A] {ν:Measure A} {f:A → ℂ}
    (hf:Measurable f) (he:∫⁻x,‖f x‖ₑ^2 ∂ν < ∞) : MemLp f 2 ν := by
  refine ⟨hf.aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_eLpNorm' (by norm_num:(2:ℝ≥0∞) ≠ 0) (by norm_num:(2:ℝ≥0∞) ≠ ⊤)]
  simp only [eLpNorm',ENNReal.toReal_ofNat,ENNReal.rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) he.ne

lemma counted_ae_eq {f g:X×I → ℂ} (hf:Measurable f) (hg:Measurable g) :
    f=ᵐ[μ.prod (Measure.count:Measure I)] g ↔ ∀ i:I,(fun x=>f (x,i))=ᵐ[μ] fun x=>g (x,i) := by
  change (∀ᵐ p ∂μ.prod (Measure.count:Measure I),f p=g p) ↔ _
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg),
    Measure.ae_ae_comm (p:=fun (x:X) (i:I)=>f (x,i)=g (x,i)) (measurableSet_eq_fun hf hg),Measure.ae_count_iff]
  rfl

def familyFun (f:FiberFamily (I:=I) μ) (p:X×I) : ℂ := f p.2 p.1
lemma familyFun_measurable (f:FiberFamily (I:=I) μ) : Measurable (familyFun μ f) :=
  measurable_from_prod_countable (fun i=>(Lp.stronglyMeasurable (f i)).measurable)

lemma familyFun_energy (f:FiberFamily (I:=I) μ) :
    ∫⁻ p,‖familyFun μ f p‖ₑ^2 ∂μ.prod Measure.count =
      ENNReal.ofReal (∑' i:I,‖f i‖^2) := by
  rw [lintegral_prod_symm _ ((familyFun_measurable μ f).enorm.pow_const 2).aemeasurable,lintegral_count]
  simp only [familyFun,←actualLp2_energy]
  rw [ENNReal.ofReal_tsum_of_nonneg]
  · intro i; positivity
  · simpa using (lp.memℓp f).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)

lemma familyFun_memLp (f:FiberFamily (I:=I) μ) : MemLp (familyFun μ f) 2 (μ.prod Measure.count) :=
  memLp2_of_energy (familyFun_measurable μ f) (by rw [familyFun_energy];exact ENNReal.ofReal_lt_top)

def assembleCountL2 (f:FiberFamily (I:=I) μ) : ProductL2 (I:=I) μ :=
  (familyFun_memLp μ f).toLp (familyFun μ f)

lemma assembleCountL2_ae (f:FiberFamily (I:=I) μ) :
    (assembleCountL2 μ f : X×I → ℂ)=ᵐ[μ.prod Measure.count] familyFun μ f :=
  (familyFun_memLp μ f).coeFn_toLp

lemma assembleCountL2_norm (f:FiberFamily (I:=I) μ) :
    ‖assembleCountL2 μ f‖=‖f‖ := by
  have h : ENNReal.ofReal (‖assembleCountL2 μ f‖^2) =
      ENNReal.ofReal (∑' i:I,‖f i‖^2) := by
    rw [actualLp2_energy,←familyFun_energy μ f]
    exact lintegral_congr_ae ((assembleCountL2_ae μ f).mono (fun _ h=>by dsimp only at h ⊢; rw [h]))
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (tsum_nonneg (fun _=>sq_nonneg _))] at hh
  have hnorm : ‖f‖^2 = ∑' i:I,‖f i‖^2 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,←Real.sqrt_eq_rpow,Real.sq_sqrt (tsum_nonneg (fun _=>sq_nonneg _))]
  nlinarith [norm_nonneg (assembleCountL2 μ f),norm_nonneg f]

def assembleCountIso : FiberFamily (I:=I) μ →ₗᵢ[ℂ] ProductL2 (I:=I) μ where
  toFun := assembleCountL2 μ
  map_add' f g := by
    apply Lp.ext
    have h1 := assembleCountL2_ae μ (f+g)
    have h2 := assembleCountL2_ae μ f
    have h3 := assembleCountL2_ae μ g
    have h4 := Lp.coeFn_add (assembleCountL2 μ f) (assembleCountL2 μ g)
    have h5 : familyFun μ (f+g)=ᵐ[μ.prod Measure.count] fun p=>familyFun μ f p+familyFun μ g p := by
      apply (counted_ae_eq μ (familyFun_measurable μ (f+g)) ((familyFun_measurable μ f).add (familyFun_measurable μ g))).mpr
      intro i
      simp only [familyFun,lp.coeFn_add,Pi.add_apply]
      exact Lp.coeFn_add (f i) (g i)
    filter_upwards [h1,h2,h3,h4,h5] with p h1 h2 h3 h4 h5
    rw [h1,h5,h4]
    change familyFun μ f p+familyFun μ g p = assembleCountL2 μ f p+assembleCountL2 μ g p
    rw [h2,h3]
  map_smul' c f := by
    apply Lp.ext
    have h1 := assembleCountL2_ae μ (c•f)
    have h2 := assembleCountL2_ae μ f
    have h3 := Lp.coeFn_smul c (assembleCountL2 μ f)
    have h4 : familyFun μ (c•f)=ᵐ[μ.prod Measure.count] fun p=>c•familyFun μ f p := by
      apply (counted_ae_eq μ (familyFun_measurable μ (c•f)) ((familyFun_measurable μ f).const_smul c)).mpr
      intro i
      simp only [familyFun,lp.coeFn_smul,Pi.smul_apply]
      exact Lp.coeFn_smul c (f i)
    filter_upwards [h1,h2,h3,h4] with p h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4,h3]
    change c•familyFun μ f p = c•assembleCountL2 μ f p
    rw [h2]
  norm_map' := assembleCountL2_norm μ

lemma productEnergy_tsum (f:ProductL2 (I:=I) μ) :
    ∑' i:I,∫⁻ x,‖f (x,i)‖ₑ^2 ∂μ = ENNReal.ofReal (‖f‖^2) := by
  rw [actualLp2_energy,lintegral_prod_symm _ ((Lp.stronglyMeasurable f).measurable.enorm.pow_const 2).aemeasurable,lintegral_count]

lemma fiber_memLp (f:ProductL2 (I:=I) μ) (i:I) : MemLp (fun x=>f (x,i)) 2 μ := by
  apply memLp2_of_energy ((Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_right)
  have h := ENNReal.le_tsum (f:=fun i:I=>∫⁻ x,‖f (x,i)‖ₑ^2 ∂μ) i
  rw [productEnergy_tsum μ f] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

def fiberLp (f:ProductL2 (I:=I) μ) (i:I) : Lp ℂ 2 μ :=
  (fiber_memLp μ f i).toLp _

lemma fiberLp_ae (f:ProductL2 (I:=I) μ) (i:I) :
    (fiberLp μ f i:X → ℂ)=ᵐ[μ] fun x=>f (x,i) :=
  (fiber_memLp μ f i).coeFn_toLp

lemma fiberLp_energy (f:ProductL2 (I:=I) μ) :
    ∑' i:I,ENNReal.ofReal (‖fiberLp μ f i‖^2) = ENNReal.ofReal (‖f‖^2) := by
  rw [←productEnergy_tsum μ f]
  congr 1
  funext i
  rw [actualLp2_energy]
  exact lintegral_congr_ae ((fiberLp_ae μ f i).mono (fun _ h=>by dsimp only at h ⊢; rw [h]))

def fiberFamily (f:ProductL2 (I:=I) μ) : FiberFamily (I:=I) μ :=
  ⟨fiberLp μ f,memℓp_gen (by
    have h := ENNReal.summable_toReal (f:=fun i:I=>ENNReal.ofReal (‖fiberLp μ f i‖^2))
      (by rw [fiberLp_energy];exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofNat,Real.rpow_two] using h)⟩

lemma assembleCountIso_surjective : Function.Surjective (assembleCountIso (I:=I) μ) := by
  intro f
  refine ⟨fiberFamily μ f,?_⟩
  apply Lp.ext
  have h1 := assembleCountL2_ae μ (fiberFamily μ f)
  have h2 : familyFun μ (fiberFamily μ f)=ᵐ[μ.prod Measure.count] f := by
    apply (counted_ae_eq μ (familyFun_measurable μ _) (Lp.stronglyMeasurable f).measurable).mpr
    intro i
    exact fiberLp_ae μ f i
  exact h1.trans h2

def assembleCountEquiv : FiberFamily (I:=I) μ ≃ₗᵢ[ℂ] ProductL2 (I:=I) μ :=
  LinearIsometryEquiv.ofSurjective (assembleCountIso μ) (assembleCountIso_surjective μ)

end CountedL2

end
end R407
