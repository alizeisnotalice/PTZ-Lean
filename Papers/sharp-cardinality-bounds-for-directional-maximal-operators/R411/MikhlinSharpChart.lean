import R411.ActualFamilyUnion
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma actualSingle_outputLp {n : ℕ} (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>‖u x‖ₑ)=ENNReal.ofReal ‖u‖ := by
  rw [actualOutputLp,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u),eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  norm_num [ENNReal.rpow_ofNat]

lemma actualSymbol_singleton_family_bound {n : ℕ} {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q≤1) (m : Q→ActualSymbol n) (A : ℝ)
    (hA : 0≤A) (hm : ∀ a,(m a).C≤A) (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal A*ENNReal.ofReal ‖u‖ := by
  rcases isEmpty_or_nonempty Q with h|h
  · simp [actualOutputLp]
  · let a₀ : Q := Classical.choice h
    have hEq : (fun x : DVec n=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)=
      fun x=>‖actualFourierMultiplier (m a₀) u x‖ₑ := by
      funext x
      have H : ∀ a : Q,a=a₀ := fun a=>Fintype.card_le_one_iff.mp hQ a a₀
      have : (fun a : Q=>‖actualFourierMultiplier (m a) u x‖ₑ)=
        fun _=>‖actualFourierMultiplier (m a₀) u x‖ₑ := by funext a; rw [H a]
      rw [this,iSup_const]
    rw [hEq,actualSingle_outputLp,← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal ((actualFourierMultiplier_norm_le (m a₀) u).trans
      (mul_le_mul_of_nonneg_right (hm a₀) (norm_nonneg _)))

def zeroActualSymbol (n : ℕ) : ActualSymbol n where
  m _ := 0
  C := 0
  measurable := measurable_const
  bound _ := by simp

lemma actualFourierMultiplier_zeroSymbol {n : ℕ} (u : ActualL2 n) :
    actualFourierMultiplier (zeroActualSymbol n) u=0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · simpa [zeroActualSymbol] using actualFourierMultiplier_norm_le (zeroActualSymbol n) u
  · exact norm_nonneg _

lemma actualZero_family_bound {n : ℕ} {Q : Type*} [Countable Q] (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ _a : Q,‖actualFourierMultiplier (zeroActualSymbol n) u x‖ₑ)=0 := by
  have H : (fun x : DVec n=>⨆ _a : Q,‖actualFourierMultiplier (zeroActualSymbol n) u x‖ₑ)=ᵐ[volume] fun _=>0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume:Measure (DVec n))] with x hx
    simp_rw [actualFourierMultiplier_zeroSymbol]
    change (0:ActualL2 n) x=0 at hx
    rw [hx]
    simp
  unfold actualOutputLp
  have HE : (∫⁻ x : DVec n,(⨆ _a : Q,‖actualFourierMultiplier (zeroActualSymbol n) u x‖ₑ)^(2:ℝ))=0 := by
    calc
      _ = ∫⁻ _ : DVec n,(0:ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [H] with x hx
        rw [hx]
        norm_num
      _ = 0 := lintegral_zero
  rw [HE]
  norm_num

lemma mikhlin_local_log_cost {d : ℕ} (hd : 2≤d) (S : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ D : ℝ, 1≤D ∧ ∀ M : ℝ, 1≤M →
      Real.sqrt (S:ℝ)*C*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*M^(γ d/2) := by
  have hγ := (tree_exponents_order hd).1
  have hden : 0<((d+1:ℕ):ℝ) := by positivity
  obtain ⟨C₀,hC₀,hLog⟩ := log_two_add_le_const_rpow (div_pos hγ hden)
  let D := 1+Real.sqrt (S:ℝ)*C*C₀^(((d+1:ℕ):ℝ)/2)
  refine ⟨D,?_,?_⟩
  · unfold D
    have H : 0≤Real.sqrt (S:ℝ)*C*C₀^(((d+1:ℕ):ℝ)/2) := by positivity
    linarith
  intro M hM
  have H := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (hLog M hM)
    (show 0≤((d+1:ℕ):ℝ)/2 by positivity)
  rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg (by linarith) _),← Real.rpow_mul (by linarith : 0≤M),
    show γ d/((d+1:ℕ):ℝ)*(((d+1:ℕ):ℝ)/2)=γ d/2 by field_simp [hden.ne']] at H
  calc
    _ ≤ (Real.sqrt (S:ℝ)*C*C₀^(((d+1:ℕ):ℝ)/2))*M^(γ d/2) := by
      calc
        _ ≤ (Real.sqrt (S:ℝ)*C)*(C₀^(((d+1:ℕ):ℝ)/2)*M^(γ d/2)) := mul_le_mul_of_nonneg_left H (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
      unfold D
      linarith

/-- The paper's actual sharp direction-dependent Mikhlin chart receiver.
Exactly the original local Honzik result plus the supplied actual Chan
hierarchy, a bounded affine-independent simplex triangulation/assignment,
and explicit cell/count hypotheses remain external. Every analytic
operator, local envelope, sign/crossing argument, coordinate map, family
maximum, and cardinality exponent in this conclusion is real. -/
theorem actualMikhlin_chart_sharp_from_geometry_Honzik {d b bcap S : ℕ}
    (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap) (hS : 0<S) {Ccross : ℝ} (hC : 0<Ccross)
    (hHon : ActualHonzikLocalBound (d+1)) :
    ∃ G : ℝ,0<G ∧
    ∀ {Q : Type} [Fintype Q] {I : ℕ→Type} [∀ j,Fintype (I j)]
    (q : ℝ) (J : ℕ) (hq : 1≤q) (hJ : (b:ℝ)^J≤q)
    (y : Q→DVec d)
    (C : ∀ j,I j→Set (DVec d)) (leaf : ∀ j,I j→Bool)
    (par : ∀ j,I (j+1)→I j) (path : Q→∀ j,I j),
    (∀ a j,par j (path a (j+1))=path a j) →
    (∀ a,leaf (J+1) (path a (J+1))=true) →
    ∀ (z : ∀ j,I (j+1)→Fin S→Fin (d+1)→DVec d),
    (∀ j i s,AffineIndependent ℝ (z j i s)) →
    (∀ j i s,leaf (j+1) i=false → ∀ l,z j i s l∈closure (interior (C (j+1) i))) →
    ∀ (tri : Q→ℕ→Fin S) (lam : Q→ℕ→Fin (d+1)→ℝ),
    (∀ a j i,0≤lam a j i) → (∀ a j,∑ i,lam a j i=1) →
    (∀ a j,leaf (j+1) (path a (j+1))=false →
      y a=∑ i,lam a j i • z j (path a (j+1)) (tri a j) i) →
    ∀ (L : ℕ→ℕ),
    (∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j) →
    (∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap) →
    (∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=false→(Fintype.card {a : Q //path a (j+1)=i}:ℝ)≤2*q/(b:ℝ)^j) →
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true → Fintype.card {a : Q //path a (j+1)=i}≤1) →
    ∀ (A : ℝ), 0≤A → ∀ (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
      ENNReal.ofReal (G*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₀,hC₀,hUnion⟩ := actualSimplexUnion_from_Honzik hHon
  obtain ⟨D,hD,hCost⟩ := mikhlin_local_log_cost hd S hC₀
  obtain ⟨G,hG,hRec⟩ := actual_symbol_hierarchy_sharp_given_receivers hd hb hcap hC
  refine ⟨G*D,by positivity,?_⟩
  intro Q instQ I instI q J hq hJ y C leaf par path hpath hEnd z hz hVert tri lam hlam hsum hy L hcross hbranch hL hCard hLeafCard A hA m hm u
  let P (j : ℕ) (i : I j) := if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i)
  have hP (j : ℕ) (i : I j) : MeasurableSet (P j i) := by
    unfold P
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact (actualCrossMask_open (C j i)).measurableSet
  have hroot : ∀ i,P 0 i=univ := by intro i; simp [P]
  have hleaf : ∀ a,P (J+1) (path a (J+1))=∅ := by intro a; simp [P,hEnd a]
  let T (a : Q) := actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))
  let loc (a : Q) (j : ℕ) :=
    if j≤J then
      if leaf (j+1) (path a (j+1)) then T a
      else actualSimplexPullback (z j (path a (j+1)) (tri a j)) (lam a j) (hlam a j) (hsum a j) A (m a) (hm a)
    else zeroActualSymbol (d+1)
  have hloc (a : Q) (j : ℕ) (hj : j≤J) : ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉P (j+1) (path a (j+1)) →
      (T a).m ξ=(loc a j).m ξ := by
    cases H : leaf (j+1) (path a (j+1))
    · have HH := actualMikhlin_simplex_off_cross (z j (path a (j+1)) (tri a j))
        (hVert j _ _ H) (lam a j) (hlam a j) (hsum a j) (y a) (hy a j H) A (m a) (hm a)
      simpa [P,T,loc,hj,H] using HH
    · simp [loc,hj,H]
  let K (j : ℕ) := if j≤J then D*A*(2*q/(b:ℝ)^j)^(γ d/2) else 0
  have hK (j : ℕ) : 0≤K j := by
    unfold K
    split_ifs
    · have HM : 0≤2*q/(b:ℝ)^j := by positivity
      exact mul_nonneg (mul_nonneg (by linarith) hA) (Real.rpow_nonneg HM _)
    · rfl
  have hLocal (j : ℕ) (i : I (j+1)) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //path a (j+1)=i},‖actualFourierMultiplier (loc a.val j) v x‖ₑ)≤
        ENNReal.ofReal (K j)*ENNReal.ofReal ‖v‖ := by
    by_cases hj : j≤J
    · let M := 2*q/(b:ℝ)^j
      have hM : 1≤M := by
        unfold M
        rw [one_le_div (by positivity)]
        have HH := pow_le_pow_right₀ (show 1≤(b:ℝ) by exact_mod_cast (show 1≤b by omega)) hj
        linarith
      have hMP : 1≤M^(γ d/2) := Real.one_le_rpow hM (by linarith [(tree_exponents_order hd).1])
      cases H : leaf (j+1) i
      · have hLm := hUnion (fun a : {a : Q //path a (j+1)=i}=>tri a.val j) (z j i) (hz j i)
          (fun a=>lam a.val j) (fun a=>hlam a.val j) (fun a=>hsum a.val j) A hA
          (fun a=>m a.val) (fun a=>hm a.val) M (hCard j hj i H) v
        have he (a : {a : Q //path a (j+1)=i}) :
            actualFourierMultiplier (loc a.val j) v=actualFourierMultiplier
              (actualSimplexPullback (z j i (tri a.val j)) (lam a.val j) (hlam a.val j) (hsum a.val j) A (m a.val) (hm a.val)) v := by
          simp [loc,hj,a.property,H]
        simp_rw [he]
        refine hLm.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
        have Hcost := mul_le_mul_of_nonneg_right (hCost M hM) hA
        simp only [Fintype.card_fin]
        unfold K
        rw [if_pos hj]
        change Real.sqrt (S:ℝ)*C₀*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*A*M^(γ d/2)
        linarith [show Real.sqrt (S:ℝ)*C₀*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)*A =
          Real.sqrt (S:ℝ)*C₀*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2) by ring,
          show D*M^(γ d/2)*A=D*A*M^(γ d/2) by ring]
      · have he (a : {a : Q //path a (j+1)=i}) : loc a.val j=T a.val := by simp [loc,hj,a.property,H]
        simp_rw [he]
        refine (actualSymbol_singleton_family_bound (hLeafCard j hj i H) (fun a : {a : Q //path a (j+1)=i}=>T a.val) A hA (fun _=>le_rfl) v).trans ?_
        apply mul_le_mul_right'
        apply ENNReal.ofReal_le_ofReal
        unfold K
        rw [if_pos hj]
        change A≤D*A*M^(γ d/2)
        exact (le_mul_of_one_le_left hA hD).trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hA) hMP)
    · simp only [loc,if_neg hj,K]
      rw [actualZero_family_bound]
      simp
  have hEnv (j : ℕ) (i : I (j+1)) : ∃ e : ActualL2 (d+1)→ActualRealL2 (d+1),
      (∀ h,‖e h‖≤K j*‖h‖) ∧
      ∀ a : {a : Q //path a (j+1)=i},∀ h,∀ᵐ x : DVec (d+1) ∂volume,
        ‖actualFourierMultiplier (loc a.val j) h x‖≤e h x :=
    actualFamilyEnvelope_of_bound (fun a : {a : Q //path a (j+1)=i}=>loc a.val j) (K j) (hK j) (hLocal j i)
  choose env hEnvNorm hEnvDom using hEnv
  have hDom (a : Q) (j : ℕ) (h : ActualL2 (d+1)) : ∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFourierMultiplier (loc a j) h x‖≤env j (path a (j+1)) h x :=
    hEnvDom j (path a (j+1)) ⟨a,rfl⟩ h
  have H := hRec q J hq hJ T loc P par hP hroot path hpath hleaf hloc L hcross hbranch hL
    env K (D*A) (mul_nonneg (by linarith) hA) hK
    (fun j hj=>by simp [K,hj]) (fun j _=>hEnvNorm j) hDom u
  change actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (T a) u x‖ₑ) ≤ _
  convert H using 2
  ring

end
end R411
