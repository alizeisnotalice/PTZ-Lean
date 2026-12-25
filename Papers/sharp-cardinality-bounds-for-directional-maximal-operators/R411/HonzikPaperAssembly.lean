import R411.HonzikWholeSimplex
import R411.MainTwoIngredients
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma honzikSymbolSum {n : ℕ} (s p m : ActualSymbol n) (h : ∀ ξ,s.m ξ=p.m ξ+m.m ξ)
    (u : ActualL2 n) : actualFourierMultiplier s u=actualFourierMultiplier p u+actualFourierMultiplier m u := by
  apply (actualFourierL2 n).injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae s u,actualFourierMultiplier_freq_ae p u,
    actualFourierMultiplier_freq_ae m u,Lp.coeFn_add (actualFourierL2 n (actualFourierMultiplier p u)) (actualFourierL2 n (actualFourierMultiplier m u))] with ξ hs hp hm ha
  rw [hs,ha,Pi.add_apply,hp,hm,h,add_mul]

theorem honzikBothOrthants (n : ℕ) (hn : 0<n) :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q]
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0≤a q i) (hs : ∀ q,∑ i,a q i=1)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (u : ActualL2 n),
      actualOutputLp 2 (fun x=>⨆ q : Q,‖actualFourierMultiplier
        (actualMarcinkiewiczSymbol A (actualSimplexLocal (a q) (m q))
          (actualSimplexLocal_Marcinkiewicz (ha q) (hs q) (hm q))) u x‖ₑ)≤
        ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hH⟩:=honzikOrthantFamily n
  refine ⟨2*C,by positivity,?_⟩
  intro Q inst a ha hs A m hm u
  let s (q : Q) := actualMarcinkiewiczSymbol A (actualSimplexLocal (a q) (m q))
      (actualSimplexLocal_Marcinkiewicz (ha q) (hs q) (hm q))
  let p (q : Q) := honzikRestrictedSymbol (honzikOrthant (n:=n) 1) (honzikOrthant_measurable 1)
      (a q) (ha q) (hs q) 1 (by norm_num) (fun _ h=>h) A (m q) (hm q)
  let t (q : Q) := honzikRestrictedSymbol (honzikOrthant (n:=n) (-1)) (honzikOrthant_measurable (-1))
      (a q) (ha q) (hs q) (-1) (by norm_num) (fun _ h=>h) A (m q) (hm q)
  have hSymbol (q : Q) (ξ : DVec n) : (s q).m ξ=(p q).m ξ+(t q).m ξ := by
    have hp : ξ ∈ honzikOrthant 1 ↔ (fun i=>ξ i) ∈ positiveOrthant n := by
      simp [honzikOrthant,positiveOrthant]
    have ht : ξ ∈ honzikOrthant (-1) ↔ (fun i=>ξ i) ∈ negativeOrthant n := by
      simp only [honzikOrthant,negativeOrthant,mem_setOf_eq]
      constructor <;> intro h i <;> have H := h i <;> rw [div_neg,div_one] at * <;> linarith
    have hForm : simplexForm (a q) (fun i=>ξ i)=honzikSimplexForm (a q) ξ := by
      rw [simplexForm_apply,honzikSimplexForm_apply]
    change actualSimplexLocal (a q) (m q) (fun i=>ξ i)=
          (honzikOrthant (n:=n) 1).indicator (fun ξ=>m q (honzikSimplexForm (a q) ξ)) ξ+
          (honzikOrthant (n:=n) (-1)).indicator (fun ξ=>m q (honzikSimplexForm (a q) ξ)) ξ
    unfold actualSimplexLocal
    rw [hForm]
    simp only [mem_union,← hp,← ht]
    by_cases h1 : ξ ∈ honzikOrthant 1
    · have h2 : ξ ∉ honzikOrthant (-1) := by
        intro h
        have H1 := (hp.mp h1) ⟨0,hn⟩
        have H2 := (ht.mp h) ⟨0,hn⟩
        exact (lt_asymm H1 H2)
      simp [h1,h2,indicator_of_mem,indicator_of_notMem]
    · by_cases h2 : ξ ∈ honzikOrthant (-1)
      · simp [h1,h2,indicator_of_mem,indicator_of_notMem]
      · simp [h1,h2,indicator_of_mem,indicator_of_notMem]
  let F (q : Q) := actualFourierMultiplier (s q) u
  let P (q : Q) := actualFourierMultiplier (p q) u
  let T (q : Q) := actualFourierMultiplier (t q) u
  have hEq (q : Q) : F q=P q+T q := honzikSymbolSum _ _ _ (hSymbol q) u
  have hB : ∀ᵐ x : DVec n ∂volume,actualFamilyMax F x≤actualFamilyMax P x+actualFamilyMax T x := by
    filter_upwards [ae_all_iff.mpr (fun q : Q=>Lp.coeFn_add (P q) (T q))] with x hx
    unfold actualFamilyMax
    apply iSup_le
    intro q
    rw [hEq q,hx q,Pi.add_apply]
    exact (enorm_add_le (P q x) (T q x)).trans (add_le_add
      (le_iSup (fun a : Q=>‖P a x‖ₑ) q) (le_iSup (fun a : Q=>‖T a x‖ₑ) q))
  have Hmono : actualOutputLp 2 (actualFamilyMax F)≤actualOutputLp 2 (actualFamilyMax P+actualFamilyMax T) := by
    unfold actualOutputLp
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply lintegral_mono_ae
    filter_upwards [hB] with x hx
    exact ENNReal.rpow_le_rpow hx (by norm_num)
  have Hadd : actualOutputLp 2 (actualFamilyMax P+actualFamilyMax T)≤actualOutputLp 2 (actualFamilyMax P)+actualOutputLp 2 (actualFamilyMax T) :=
    ENNReal.lintegral_Lp_add_le (actualFamilyMax_measurable P).aemeasurable (actualFamilyMax_measurable T).aemeasurable (by norm_num)
  have H1 := hH a ha hs A m hm 1 (Or.inl rfl) u
  have H2 := hH a ha hs A m hm (-1) (Or.inr rfl) u
  have H := Hmono.trans (Hadd.trans (add_le_add H1 H2))
  let K := C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2)
  change actualOutputLp 2 (actualFamilyMax F)≤_
  convert H using 1
  rw [show 2*C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2)=2*K by unfold K; ring,
     ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat,two_mul,add_mul]

theorem actualSimplexLocalFamily_proved {d : ℕ} :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q]
    (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (lam : Q→Fin (d+1)→ℝ) (hlam : ∀ a i,0≤lam a i) (hsum : ∀ a,∑ i,lam a i=1)
    (A : ℝ) (hA : 0≤A) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualSimplexPullback z (lam a) (hlam a) (hsum a) A (m a) (hm a)) u x‖ₑ) ≤
      ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^(((d+1:ℕ):ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hLocal⟩ := honzikBothOrthants (d+1) (Nat.succ_pos d)
  refine ⟨C,hC,?_⟩
  intro Q inst z hz lam hlam hsum A hA m hm u
  let f (a : Q) := actualSimplexLocal (lam a) (m a)
  have hM (a : Q) : ActualMarcinkiewiczCondition (d+1) A (f a) :=
    actualSimplexLocal_Marcinkiewicz (hlam a) (hsum a) (hm a)
  let s (a : Q) := actualMarcinkiewiczSymbol A (f a) (hM a)
  let B := actualSimplexCoordinates z hz
  have H := actual_symbol_family_coordinate_bound_L2 B s
    (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^(((d+1:ℕ):ℝ)/2)) (by
      have hL : 0≤Real.log (2+(Fintype.card Q:ℝ)) := Real.log_nonneg (by linarith [show 0≤(Fintype.card Q:ℝ) by positivity])
      exact mul_nonneg (mul_nonneg hC.le hA) (Real.rpow_nonneg hL _))
    (hLocal lam hlam hsum A m hm) u
  have hEq (a : Q) : actualFourierMultiplier (actualSimplexPullback z (lam a) (hlam a) (hsum a) A (m a) (hm a)) u =
      actualFourierMultiplier (actualPulledSymbol B (s a)) u := by
    apply actualFourierMultiplier_congr
    intro ξ
    change actualSimplexLocal (lam a) (m a) (fun i=>actualChartEval ξ (z i)) =
      actualSimplexLocal (lam a) (m a) (fun i=>B ξ i)
    unfold B
    simp_rw [actualSimplexCoordinates_apply]
  simp_rw [hEq]
  exact H


theorem actualSimplexUnion_proved {d : ℕ} :
    ∃ C : ℝ,0<C ∧ ∀ {Q S : Type} [Fintype Q] [Fintype S]
    (group : Q→S) (z : S→Fin (d+1)→DVec d) (hz : ∀ s,AffineIndependent ℝ (z s))
    (lam : Q→Fin (d+1)→ℝ) (hlam : ∀ a i,0≤lam a i) (hsum : ∀ a,∑ i,lam a i=1)
    (A : ℝ) (hA : 0≤A) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (M : ℝ) (hM : (Fintype.card Q:ℝ)≤M) (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualSimplexPullback (z (group a)) (lam a) (hlam a) (hsum a) A (m a) (hm a)) u x‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card S:ℝ)*C*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hLocal⟩ := actualSimplexLocalFamily_proved (d:=d)
  refine ⟨C,hC,?_⟩
  intro Q S instQ instS group z hz lam hlam hsum A hA m hm M hM u
  let symbols (a : Q) := actualSimplexPullback (z (group a)) (lam a) (hlam a) (hsum a) A (m a) (hm a)
  let K := C*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)
  have hM0 : 0≤M := (Nat.cast_nonneg _).trans hM
  have hLog : 0≤Real.log (2+M) := Real.log_nonneg (by linarith)
  have hK : 0≤K := mul_nonneg (mul_nonneg hC.le hA) (Real.rpow_nonneg hLog _)
  have HB (s : S) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //group a=s},‖actualFourierMultiplier (symbols a.val) v x‖ₑ)≤
        ENNReal.ofReal K*ENNReal.ofReal ‖v‖ := by
    have H := hLocal (z s) (hz s) (fun a : {a : Q //group a=s}=>lam a.val)
      (fun a=>hlam a.val) (fun a=>hsum a.val) A hA (fun a=>m a.val) (fun a=>hm a.val) v
    have hc0 : (Fintype.card {a : Q //group a=s}:ℝ)≤(Fintype.card Q:ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (fun a : Q=>group a=s)
    have hc := hc0.trans hM
    have hlog' : Real.log (2+(Fintype.card {a : Q //group a=s}:ℝ))≤Real.log (2+M) :=
      Real.log_le_log (by positivity) (by linarith)
    have hp : (Real.log (2+(Fintype.card {a : Q //group a=s}:ℝ)))^(((d+1:ℕ):ℝ)/2)≤
        (Real.log (2+M))^(((d+1:ℕ):ℝ)/2) :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith [show 0≤(Fintype.card {a : Q //group a=s}:ℝ) by positivity])) hlog' (by positivity)
    have HE (a : {a : Q //group a=s}) :
      actualFourierMultiplier (symbols a.val) v =
        actualFourierMultiplier (actualSimplexPullback (z s) (lam a.val) (hlam a.val) (hsum a.val) A (m a.val) (hm a.val)) v := by
      apply actualFourierMultiplier_congr
      intro ξ
      unfold symbols
      simp [a.property]
    simp_rw [HE]
    exact H.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le hA))) _)
  have H := actualFamily_union_L2 group symbols K hK HB u
  convert H using 2
  unfold K
  ring


theorem actualMikhlin_chart_bounded_leaves_from_geometry {d b bcap S B : ℕ}
    (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap) (hS : 0<S) {Ccross : ℝ} (hC : 0<Ccross) :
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
  obtain ⟨C₀,hC₀,hUnion⟩ := actualSimplexUnion_proved (d:=d)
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


theorem actualMikhlinChartUpper_of_geometry {d : ℕ} (hd : 2≤d)
    (hGeo : ActualMikhlinGeometricDensity d) :
    ActualMikhlinChartUpper d := by
  obtain ⟨b,bcap,S,B,Ccross,hb,hcap,hS,hC,hGeo'⟩ := hGeo
  obtain ⟨G,hG,hT⟩ := actualMikhlin_chart_bounded_leaves_from_geometry (B:=B) hd hb hcap hS hC
  apply actualMikhlinChartUpper_of_dense d G hG
  intro Q instQ q hq hc
  refine ⟨{z : Q→DVec d|Nonempty (ActualMikhlinTreeData d b bcap S B Ccross q Q z)},hGeo' q hq hc,?_⟩
  intro y hy A m hm u
  have D := Classical.choice hy
  letI := D.instI
  rcases isEmpty_or_nonempty Q with h|h
  · haveI := h
    simp [actualOutputLp]
  have hA : 0≤A := (actualMikhlinSymbol A (m (Classical.choice h)) (hm (Classical.choice h))
        (actualChartDirection (y (Classical.choice h)))).C_nonneg
  exact hT q D.J hq D.hJ y D.C D.leaf D.par D.path D.hpath D.hEnd
    D.z D.hz D.hVert D.tri D.lam D.hlam D.hsum D.hy D.L D.hcross D.hbranch D.hL D.hCard D.hLeafCard A hA m hm u


theorem paper_mikhlin_from_geometry
    (hGeo : ∀ d : ℕ,2≤d→ActualMikhlinGeometricDensity d) : PaperMikhlinTheorem :=
  ⟨actualMikhlin_global_upper_from_chart (fun d hd=>actualMikhlinChartUpper_of_geometry hd (hGeo d hd)),
    paper_mikhlin_lower⟩


/-- All exact main conclusions require only the named geometric tree existence
and density theorem. The analytic simplex multipliers are proved internally
with the genuine orthant frequency grids and multi-parameter Haar estimates;
no general Marcinkiewicz maximal theorem is assumed. -/
theorem paper_R411_main_from_one_ingredient
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d) :
    PaperR411MainTheorems := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  let hLine := paper_line_theorem_from_external_ingredients P facetRadialCutoff actualKatzPlanarBound_proved hGeom
    (fun d _ F=>actualFacetSwitchLocalTheorem_proved d F P) scalarHilbertWeakOne_proved
  exact ⟨hLine,paper_mikhlin_from_geometry
    (fun d hd=>actualMikhlinGeometricDensity_of_smooth (hGeom d hd)),
    paper_thin_from_actual_line hLine⟩

end
end R411
