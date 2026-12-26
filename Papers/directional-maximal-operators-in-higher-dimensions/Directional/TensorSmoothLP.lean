import Directional.SmoothLPVector
namespace Directional
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1900000

-- The broader annular cutoff is one everywhere on the support of the
-- original dyadic profile, and still vanishes in a neighborhood of zero.
def wideOuterBump:ContDiffBump (0:ℝ):=⟨2,4,by norm_num,by norm_num⟩
def wideInnerBump:ContDiffBump (0:ℝ):=⟨1/4,1/2,by norm_num,by norm_num⟩
def bufferCutoff (x:ℝ):ℂ:=(wideOuterBump x:ℂ)*(1-(wideInnerBump x:ℂ))
lemma bufferCutoff_smooth:ContDiff ℝ ∞ bufferCutoff:=by
  unfold bufferCutoff
  have hA:ContDiff ℝ ∞ (fun x:ℝ=> (wideOuterBump x:ℂ)):=Complex.ofRealCLM.contDiff.comp wideOuterBump.contDiff
  have hB:ContDiff ℝ ∞ (fun x:ℝ=> (wideInnerBump x:ℂ)):=Complex.ofRealCLM.contDiff.comp wideInnerBump.contDiff
  exact hA.mul (contDiff_const.sub hB)
lemma bufferCutoff_one {x:ℝ}(h1:1/2 ≤ |x|)(h2:|x| ≤ 2):bufferCutoff x=1:=by
  have hA:wideOuterBump x=1:=wideOuterBump.one_of_mem_closedBall
    (by simpa [wideOuterBump,Metric.mem_closedBall,Real.dist_eq] using h2)
  have hB:wideInnerBump x=0:=wideInnerBump.zero_of_le_dist (by simpa [wideInnerBump,Real.dist_eq] using h1)
  simp [bufferCutoff,hA,hB]
lemma bufferCutoff_zero_small {x:ℝ}(hx:|x| ≤ 1/4):bufferCutoff x=0:=by
  have h:wideInnerBump x=1:=wideInnerBump.one_of_mem_closedBall
    (by simpa [wideInnerBump,Metric.mem_closedBall,Real.dist_eq] using hx)
  simp [bufferCutoff,h]
lemma bufferCutoff_zero_large {x:ℝ}(hx:4 ≤ |x|):bufferCutoff x=0:=by
  have h:wideOuterBump x=0:=wideOuterBump.zero_of_le_dist (by simpa [wideOuterBump,Real.dist_eq] using hx)
  simp [bufferCutoff,h]
lemma bufferCutoff_compact:HasCompactSupport bufferCutoff:=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-4:ℝ)) (b:=4))
  intro x hx
  by_contra h
  exact hx (bufferCutoff_zero_large (lt_of_not_ge (fun H=> h (abs_le.mp H))).le)
def bufferAnnularSymbol:AnnularSmoothSymbol where
  φ:=smoothCompactSchwartz bufferCutoff bufferCutoff_smooth bufferCutoff_compact
  compact:=bufferCutoff_compact
  zero_near:=⟨1/4,by norm_num,fun _ hx=> bufferCutoff_zero_small hx⟩
lemma basic_buffer_product (x:ℝ):basicAnnularSymbol.φ x*bufferAnnularSymbol.φ x=basicAnnularSymbol.φ x:=by
  change dyadicCutoff x*bufferCutoff x=dyadicCutoff x
  by_cases h1:|x| ≤ 1/2
  · simp [dyadicCutoff_zero_small h1]
  by_cases h2:2 ≤ |x|
  · simp [dyadicCutoff_zero_large h2]
  rw [bufferCutoff_one (by linarith [lt_of_not_ge h1]) (le_of_not_ge h2),mul_one]

variable {n:ℕ}
def tensorLP (P:AnnularSmoothSymbol):{m:ℕ} → (Fin m → Fin (n+1)) → (Fin m → ℤ) → (EVec (n+1) → ℂ) → EVec (n+1) → ℂ
  | 0,_,_,f=> f
  | m+1,u,j,f=> coordinateLP P (u 0) (j 0) (tensorLP P (fun i:Fin m=> u i.succ) (fun i:Fin m=> j i.succ) f)

lemma tensorLP_measurable (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Measurable f):Measurable (tensorLP P u j f):=by
  induction m with
  |zero =>  exact hf
  |succ m ih =>  exact coordinateLP_measurable P _ _ (ih _ _)
lemma tensorLP_integrable (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Measurable f)(hi:Integrable f):Integrable (tensorLP P u j f):=by
  induction m with
  |zero =>  exact hi
  |succ m ih =>  exact coordinateLP_integrable P _ _ (tensorLP_measurable P _ _ hf) (ih _ _)
lemma tensorLP_bound (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Measurable f){M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec (n+1)):
    ‖tensorLP P u j f x‖ ≤ M*(∫s:ℝ,‖schwartzInv P.φ s‖)^m:=by
  induction m generalizing x with
  |zero =>  simpa [tensorLP] using hM x
  |succ m ih => 
    refine (coordinateLP_bound P _ _ (tensorLP_measurable P _ _ hf) (fun y=> ih _ _ y) x).trans_eq ?_
    rw [pow_succ,mul_assoc]
lemma tensorLP_continuous (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (tensorLP P u j f):=by
  induction m with
  |zero =>  exact hf
  |succ m ih => 
    exact coordinateLP_continuous P _ _ (ih _ _) (tensorLP_bound P _ _ hf.measurable hM)
lemma tensorLP_fourier (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:EVec (n+1)):
    𝓕 (tensorLP P u j f) ξ=(∏k,P.φ ((dyadicRadius (j k)).val*ξ (u k)))*𝓕 f ξ:=by
  induction m with
  |zero =>  simp [tensorLP]
  |succ m ih => 
    change 𝓕 (coordinateLP P (u 0) (j 0) (tensorLP P (fun k:Fin m=> u k.succ) (fun k:Fin m=> j k.succ) f)) ξ=_
    rw [coordinateLP_fourier P _ _ (tensorLP_measurable P _ _ hf) (tensorLP_integrable P _ _ hf hi),ih,
      Fin.prod_univ_succ,mul_assoc]

/-- Actual tensor rectangular LP, with an arbitrary number of genuine
coordinates and finite label sets. Independent Hilbert components are
propagated through the full tensor decomposition. -/
theorem tensorLP_vector {I:Type*}[Fintype I](P:AnnularSmoothSymbol)(m:ℕ)(u:Fin m → Fin (n+1))(S:Finset ℤ)
    (f:I → EVec (n+1) → ℂ)(hf:∀a,Measurable (f a))(hi:∀a,Integrable (f a)){M:ℝ}(hM:∀a x,‖f a x‖ ≤ M)
    {p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j:Fin m → S,∑a,ENNReal.ofReal (‖tensorLP P u (fun k=> (j k).val) (f a) x‖^2))^(p/2)) ≤ 
      (smoothLPC P p)^m*(∫⁻x,(∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)):=by
  induction m with
  |zero =>  simp [tensorLP]
  |succ m ih => 
    let U:=fun k:Fin m=> u k.succ
    let g:((Fin m → S)×I) → EVec (n+1) → ℂ:=fun t=> tensorLP P U (fun k=> (t.1 k).val) (f t.2)
    have hm:∀t,Measurable (g t):=fun t=> tensorLP_measurable P _ _ (hf t.2)
    have hig:∀t,Integrable (g t):=fun t=> tensorLP_integrable P _ _ (hf t.2) (hi t.2)
    have hBg:∀t x,‖g t x‖ ≤ M*(∫s:ℝ,‖schwartzInv P.φ s‖)^m:=fun t x=> tensorLP_bound P _ _ (hf t.2) (hM t.2) x
    have hInner:=ih U
    have hOuter:=coordinateLP_vector P (u 0) S g hm hig hBg hp
    have he:∀x:EVec (n+1),(∑j:Fin (m+1) → S,∑a,ENNReal.ofReal (‖tensorLP P u (fun k=> (j k).val) (f a) x‖^2))=
        ∑j∈S,∑t:((Fin m → S)×I),ENNReal.ofReal (‖coordinateLP P (u 0) j (g t) x‖^2):=by
      intro x
      let e:=Fin.consEquiv (fun _:Fin (m+1)=> S)
      rw [←Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
      have hEq:∀j:S,∀l:Fin m → S,∀a:I,tensorLP P u (fun k=> (e (j,l) k).val) (f a) x=coordinateLP P (u 0) j.val (g (l,a)) x:=by
        intro j l a
        simp [tensorLP,e,Fin.consEquiv,g,U]
      simp_rw [hEq]
      have h0:∀j:S,(∑l:Fin m → S,∑a:I,ENNReal.ofReal (‖coordinateLP P (u 0) j.val (g (l,a)) x‖^2))=
        ∑t:((Fin m → S)×I),ENNReal.ofReal (‖coordinateLP P (u 0) j.val (g t) x‖^2):=fun j=> (Fintype.sum_prod_type (fun t:((Fin m→S)×I)=>ENNReal.ofReal (‖coordinateLP P (u 0) j.val (g t) x‖^2))).symm
      simp_rw [h0]
      exact Finset.sum_attach S (fun j:ℤ=>∑t:((Fin m→S)×I),ENNReal.ofReal (‖coordinateLP P (u 0) j (g t) x‖^2))
    have he':∀x:EVec (n+1),(∑t:((Fin m → S)×I),ENNReal.ofReal (‖g t x‖^2))=
        ∑j:Fin m → S,∑a:I,ENNReal.ofReal (‖tensorLP P U (fun k=> (j k).val) (f a) x‖^2):=by
      intro x
      rw [Fintype.sum_prod_type]
    simp_rw [←he,he'] at hOuter
    refine hOuter.trans ((mul_le_mul_left' hInner _).trans_eq ?_)
    rw [pow_succ]
    ring

end
end Directional
