import R157.ActualRealSynthesisRestriction
namespace R157
open Set Filter Function MeasureTheory Complex
open scoped Topology ENNReal lp ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
variable {I:Type*}{d:ℕ}[DecidableEq I]

def actualRealSeqComplex (a:ℓ²(I,ℝ)):ℓ²(I,ℂ):=
  ⟨fun i=>(a i:ℂ),by
    have hS:Summable (fun i=>‖a i‖^2):=by
      simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using
        (lp.memℓp a).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    exact memℓp_gen (by simpa [Complex.norm_real,ENNReal.toReal_natCast,Real.rpow_natCast] using hS)⟩
lemma actualRealSeqComplex_apply (a:ℓ²(I,ℝ))(i:I):
    actualRealSeqComplex a i=(a i:ℂ):=rfl

def actualRealSeqPart (a:realCoeffSubspace I):ℓ²(I,ℝ):=
  ⟨fun i=>(a.1 i).re,by
    have hN:∀i,‖(a.1 i).re‖=‖a.1 i‖:=fun i=>by
      have H:conj (a.1 i)=a.1 i:=a.2 i
      calc
        ‖(a.1 i).re‖=‖((a.1 i).re:ℂ)‖:=(Complex.norm_real _).symm
        _=‖a.1 i‖:=congrArg norm (Complex.conj_eq_iff_re.1 H)
    have hS:Summable (fun i=>‖(a.1 i).re‖^2):=by
      simp_rw [hN]
      exact lp_scalar_square_summable a.1
    exact memℓp_gen (by simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hS)⟩
lemma actualRealSeqPart_apply (a:realCoeffSubspace I)(i:I):
    actualRealSeqPart a i=(a.1 i).re:=rfl

/-- The true real coefficient Hilbert space, not merely formal fixed
coefficients, is isometrically the conjugation-real subspace of
complex ℓ². -/
def actualRealSeqIso (I:Type*):ℓ²(I,ℝ)≃ₗᵢ[ℝ]realCoeffSubspace I where
  toFun a:=⟨actualRealSeqComplex a,fun i=>Complex.conj_ofReal _⟩
  invFun:=actualRealSeqPart
  left_inv a:=by apply lp.ext;funext i;simp [actualRealSeqPart_apply,actualRealSeqComplex_apply]
  right_inv a:=by
    apply Subtype.ext
    apply lp.ext;funext i
    change ((a.1 i).re:ℂ)=a.1 i
    exact Complex.conj_eq_iff_re.1 (a.2 i)
  map_add' a b:=by
    apply Subtype.ext
    apply lp.ext;funext i
    change ((a i+b i:ℝ):ℂ)=(a i:ℂ)+(b i:ℂ)
    exact Complex.ofReal_add _ _
  map_smul' c a:=by
    apply Subtype.ext
    apply lp.ext;funext i
    change ((c*a i:ℝ):ℂ)=(c:ℂ)*(a i:ℂ)
    exact Complex.ofReal_mul _ _
  norm_map' a:=by
    change ‖actualRealSeqComplex a‖=‖a‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [lp_square_norm,lp_square_norm]
    simp only [actualRealSeqComplex_apply,Complex.norm_real]

abbrev ActualRealL2 (d:ℕ):=Lp ℝ 2 (volume:Measure (X d))

def actualRealL2Embed (d:ℕ):ActualRealL2 d→L[ℝ]FreqL2 d:=
  Complex.ofRealCLM.compLpL (p:=2) (μ:=(volume:Measure (X d)))
def actualRealL2Part (d:ℕ):FreqL2 d→L[ℝ]ActualRealL2 d:=
  Complex.reCLM.compLpL (p:=2) (μ:=(volume:Measure (X d)))
lemma actualRealL2Embed_ae (f:ActualRealL2 d):
    actualRealL2Embed d f=ᵐ[volume] fun x=>(f x:ℂ):=
  Complex.ofRealCLM.coeFn_compLp f
lemma actualRealL2Part_ae (f:FreqL2 d):
    actualRealL2Part d f=ᵐ[volume] fun x=>(f x).re:=
  Complex.reCLM.coeFn_compLp f

lemma actualRealL2Embed_norm (f:ActualRealL2 d):‖actualRealL2Embed d f‖=‖f‖:=by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [actualRealL2Embed_ae f] with x hx
  rw [hx,Complex.norm_real]
lemma actualRealL2Embed_real (f:ActualRealL2 (d+1)):realLp (actualRealL2Embed (d+1) f):=by
  rw [realLp_iff_ae]
  filter_upwards [actualRealL2Embed_ae f] with x hx
  rw [hx,Complex.conj_ofReal]

/-- Genuine real-valued L² is isometrically the real subspace of the
literal complex physical L², with actual almost-everywhere re/embedding
maps establishing both inverse identities. -/
def actualRealL2Iso (d:ℕ):ActualRealL2 (d+1)≃ₗᵢ[ℝ]realPhysicalSubspace d where
  toFun f:=⟨actualRealL2Embed (d+1) f,(realPhysicalSubspace_mem _).2 (actualRealL2Embed_real f)⟩
  invFun f:=actualRealL2Part (d+1) f.1
  left_inv f:=by
    apply Lp.ext
    filter_upwards [actualRealL2Part_ae (actualRealL2Embed (d+1) f),actualRealL2Embed_ae f] with x hx hy
    rw [hx,hy,Complex.ofReal_re]
  right_inv f:=by
    apply Subtype.ext
    apply Lp.ext
    have hReal:realLp f.1:=(realPhysicalSubspace_mem _).1 f.2
    filter_upwards [actualRealL2Embed_ae (actualRealL2Part (d+1) f.1),actualRealL2Part_ae f.1,
      (realLp_iff_ae f.1).1 hReal] with x hx hy hz
    rw [hx,hy,Complex.conj_eq_iff_re.1 hz]
  map_add' f g:=Subtype.ext (map_add _ _ _)
  map_smul' c f:=Subtype.ext (map_smul _ _ _)
  norm_map' f:=actualRealL2Embed_norm f

/-- Ordinary real Riesz synthesis obtained by restricting the actual
complex synthesis to true real coefficients and true real L². -/
def actualRealRieszSynthesis
    (U:ℓ²(I,ℂ)≃L[ℂ]FreqL2 (d+1))(hU:∀i:I,realLp (U (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ)))):
    ℓ²(I,ℝ)≃L[ℝ]ActualRealL2 (d+1):=
  (actualRealSeqIso I).toContinuousLinearEquiv.trans
    ((actual_real_Riesz_restriction U hU).trans (actualRealL2Iso d).symm.toContinuousLinearEquiv)

lemma actualRealRieszSynthesis_embed
    (U:ℓ²(I,ℂ)≃L[ℂ]FreqL2 (d+1))(hU:∀i:I,realLp (U (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ))))
    (a:ℓ²(I,ℝ)):
    actualRealL2Embed (d+1) (actualRealRieszSynthesis U hU a)=U (actualRealSeqComplex a):=by
  let b:=actual_real_Riesz_restriction U hU (actualRealSeqIso I a)
  have H:actualRealL2Iso d ((actualRealL2Iso d).symm b)=b:=
    (actualRealL2Iso d).apply_symm_apply b
  exact congrArg Subtype.val H

lemma actualRealRieszSynthesis_single
    (U:ℓ²(I,ℂ)≃L[ℂ]FreqL2 (d+1))(hU:∀i:I,realLp (U (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ))))(i:I):
    actualRealL2Embed (d+1) (actualRealRieszSynthesis U hU (lp.single (E:=fun _ : I=>ℝ) 2 i (1:ℝ)))=
      U (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ)):=by
  classical
  rw [actualRealRieszSynthesis_embed]
  congr 1
  apply lp.ext
  funext j
  rw [actualRealSeqComplex_apply]
  by_cases h:j=i
  · subst j;rw [lp.single_apply_self,lp.single_apply_self];norm_num
  · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h];norm_num
end
end R157
