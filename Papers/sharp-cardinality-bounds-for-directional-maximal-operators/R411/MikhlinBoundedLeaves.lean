import R411.MikhlinGlobalReceiver
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2700000

lemma actualSymbol_bounded_family_bound {n B : ℕ} {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q≤B) (m : Q→ActualSymbol n) (A : ℝ)
    (hA : 0≤A) (hm : ∀ a,(m a).C≤A) (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal (Real.sqrt (B:ℝ)*A)*ENNReal.ofReal ‖u‖ := by
  have hlocal (a : Q) (v : ActualL2 n) :
      actualOutputLp 2 (fun x=>⨆ b : {b : Q // b=a},‖actualFourierMultiplier (m b.val) v x‖ₑ)≤
        ENNReal.ofReal A*ENNReal.ofReal ‖v‖ :=
    actualSymbol_singleton_family_bound (Fintype.card_le_one_iff.mpr (fun b c=>Subtype.ext (b.property.trans c.property.symm)))
      (fun b=>m b.val) A hA (fun b=>hm b.val) v
  refine (actualFamily_union_L2 (fun a : Q=>a) m A hA hlocal u).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hQ)) hA

/-- The paper's actual sharp direction-dependent Mikhlin chart receiver.
Exactly the original local Honzik result plus the supplied actual Chan
hierarchy, a bounded affine-independent simplex triangulation/assignment,
and explicit cell/count hypotheses remain external. Every analytic
operator, local envelope, sign/crossing argument, coordinate map, family
maximum, and cardinality exponent in this conclusion is real. -/
theorem actualMikhlin_chart_bounded_leaves_from_geometry_Honzik {d b bcap S B : ℕ}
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
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true → Fintype.card {a : Q //path a (j+1)=i}≤B) →
    ∀ (A : ℝ), 0≤A → ∀ (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
      ENNReal.ofReal (G*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₀,hC₀,hUnion⟩ := actualSimplexUnion_from_Honzik hHon
  obtain ⟨D₀,hD₀,hCost₀⟩ := mikhlin_local_log_cost hd S hC₀
  let D := max D₀ (Real.sqrt (B:ℝ))
  have hD : 1≤D := hD₀.trans (le_max_left _ _)
  have hCost (M : ℝ) (hM : 1≤M) : Real.sqrt (S:ℝ)*C₀*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*M^(γ d/2) :=
    (hCost₀ M hM).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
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
        refine (actualSymbol_bounded_family_bound (hLeafCard j hj i H) (fun a : {a : Q //path a (j+1)=i}=>T a.val) A hA (fun _=>le_rfl) v).trans ?_
        apply mul_le_mul_right'
        apply ENNReal.ofReal_le_ofReal
        unfold K
        rw [if_pos hj]
        change Real.sqrt (B:ℝ)*A≤D*A*M^(γ d/2)
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hA).trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hA) hMP)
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
