import R339.CSWZIndexedABCCollision
import R339.CSWZActualABC
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma indexedLiteralSpread_mono_constant {I:Type*}{k m j:ℕ}{cells:I→Set (Param (k*m))}{F:Finset I}{γ C D:ℝ}
    (h:C≤D)(H:IndexedLiteralSpread j cells F γ C):IndexedLiteralSpread j cells F γ D:=by
  intro T hT ℓ hS
  refine (H T hT ℓ hS).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)

lemma indexed_direction_code_cover {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(g:I)(G:Finset (Param k×Param m)):
    (G.image (indexedDirectionSumCode j center g)).card=
      projectionCoverCount (dyScale j) (G.image (fun p=>p.1+slopeApply (center g) p.2)):=by
  unfold projectionCoverCount indexedDirectionSumCode
  rw [Finset.image_image]
  rfl

theorem actual_indexed_ABC {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α β γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hβ:0 < β)(hβm:β ≤ m)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀j ≥ J,
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀T:Finset (Param m),T.Nonempty→GridPoints (dyScale j) T→
      (∀x∈T,∀i,|x i| ≤ 1)→DiscreteFrostman T (dyScale j) β ((dyScale j)^(-χ))→
      ∀{I:Type}[DecidableEq I](center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I),
      F.Nonempty→(∀i∈F,∀a,|center i a| ≤ 1)→(∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)→
      IndexedLiteralSpread j cells F γ ((dyScale j)^(-χ))→
      ∃g∈F,∀G⊆A×ˢT,(dyScale j)^χ*(A.card:ℝ)*T.card ≤ G.card→
       (dyScale j)^(-χ)*(A.card:ℝ) ≤ 
         (projectionCoverCount (dyScale j) (G.image (fun p=>p.1+slopeApply (center g) p.2)):ℝ) := by
  obtain ⟨ε0,hε0,J0,H⟩ := actual_indexed_matrix_flattening hd hk hm frame α γ hα hαk hγ hγ1
  let e := min ε0 (1/2)
  have he:0 < e := lt_min hε0 (by norm_num)
  have he0:e ≤ ε0 := min_le_left _ _
  have he1:e ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let χ := min (e/10) (e*β/10)
  have hχ:0 < χ := lt_min (by positivity) (by positivity)
  have hχe:χ ≤ e/10 := min_le_left _ _
  have hχβ:χ ≤ e*β/10 := min_le_right _ _
  have hχε:χ ≤ ε0 := by linarith only [hχe,he0,he]
  let D:ℝ := ((9:ℕ):ℝ)^k
  have hD:0 < D := by unfold D;positivity
  have hTail:∀ᶠ j:ℕ in atTop,(2*D)*(dyScale j)^χ < 1 := 
    ((dyScale_pos_power_zero hχ).const_mul (2*D)).eventually (gt_mem_nhds (by simp:(2*D)*0 < 1))
  obtain ⟨J1,hJ1⟩ := eventually_atTop.mp hTail
  refine ⟨χ,hχ,max J0 J1+1,?_⟩
  intro j hj A hA hAg hAb hAc T hT hTg hTb hFrost I _ center cells F hF hFC hCell hSpread
  let δ := dyScale j
  have hδ:0 < δ := dyScale_pos _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  classical
  by_contra! hBad
  have hEvery:∀g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ indexedFullDirectionCollisions j center A T g := by
    intro g hg
    obtain ⟨G,hG,hGL,hGS⟩ := hBad g hg
    rw [←indexed_direction_code_cover] at hGS
    exact bad_indexed_direction_collision center g A T hA hT χ G hG hGL hGS
  have hLower:δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card ≤ ∑g∈F,indexedFullDirectionCollisions j center A T g := by
    calc
      _=∑g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 := by simp;ring
      _ ≤ _ := Finset.sum_le_sum hEvery
  have hSpread0:IndexedLiteralSpread j cells F γ (δ^(-ε0)) := 
    indexedLiteralSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχε])) hSpread
  let near := fun b b':Param m=>euclideanDist (b-b') 0 < δ^e
  have hN:∀b∈T,∀b'∈T,indexedFirstMomentCollision j 3 center A F (b-b') ≤ 
      D*(A.card:ℝ)*F.card*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ)*F.card := by
    intro b hb b' hb'
    by_cases hNear:near b b'
    · rw [if_pos hNear,mul_one]
      have H1 := indexed_firstMoment_trivial 3 center A F (b-b') hAg
      have H2:0 ≤ D*δ^e*(A.card:ℝ)*F.card := by positivity
      change indexedFirstMomentCollision j 3 center A F (b-b') ≤ D*(A.card:ℝ)*F.card at H1
      linarith only [H1,H2]
    · rw [if_neg hNear,mul_zero,zero_add]
      have hFar:δ^e ≤ euclideanDist (b-b') 0 := le_of_not_gt hNear
      have hbbox:∀i,|(b-b') i| ≤ 2 := by
        intro i
        change |b i-b' i| ≤ 2
        exact (abs_sub _ _).trans (by linarith only [hTb b hb i,hTb b' hb' i])
      have hFar0:δ^ε0 ≤ euclideanDist (b-b') 0 := 
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0).trans hFar
      have hFlat := H j (by omega) A hA hAg hAb hAc center cells F hF hFC hCell hSpread0 (b-b') hbbox hFar0
      have H1 := indexed_firstMoment_l2_bound 3 center A F (b-b') hA hF hAg ε0 hFlat.le
      change indexedFirstMomentCollision j 3 center A F (b-b') ≤ D*δ^ε0*A.card*F.card at H1
      exact H1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0) hD.le)
          hA'.le) hF'.le)
  have hr:δ ≤ δ^e:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he1
  have hNearCount := nearDiff_frostman_count T hr hFrost
  change (∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0) ≤ δ^(-χ)*(δ^e)^β*(T.card:ℝ)^2 at hNearCount
  rw [←Real.rpow_mul hδ.le,←Real.rpow_add hδ,show -χ+e*β=e*β-χ by ring] at hNearCount
  have hNearExp:δ^(e*β-χ) ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχβ,hχ])
  have hFarExp:δ^e ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχe,hχ])
  have H1:(∑b∈T,∑b'∈T,indexedFirstMomentCollision j 3 center A F (b-b')) ≤ 
      2*D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by
    calc
      _ ≤ ∑b∈T,∑b'∈T,(D*(A.card:ℝ)*F.card*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ)*F.card) := 
        Finset.sum_le_sum fun b hb=>Finset.sum_le_sum fun b' hb'=>hN b hb b' hb'
      _=D*(A.card:ℝ)*F.card*(∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0)+
          D*δ^e*(A.card:ℝ)*F.card*(T.card:ℝ)^2 := by
        simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ D*(A.card:ℝ)*F.card*(δ^(4*χ)*(T.card:ℝ)^2)+
          D*δ^(4*χ)*(A.card:ℝ)*F.card*(T.card:ℝ)^2 := add_le_add
        (mul_le_mul_of_nonneg_left (hNearCount.trans (mul_le_mul_of_nonneg_right hNearExp (sq_nonneg _))) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hFarExp hD.le) hA'.le) hF'.le) (sq_nonneg _))
      _=_ := by ring
  have hU := hLower.trans ((indexed_ABC_total_collision_upper center A T F).trans H1)
  have hPos:0 < (δ^(3*χ))*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by positivity
  have hSmall:(2*D)*δ^χ < 1 := hJ1 j (by omega)
  have hStrict:2*D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card < 
      δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by
    have H2 := mul_lt_mul_of_pos_right hSmall hPos
    have hE:δ^(4*χ)=δ^χ*δ^(3*χ) := by rw [←Real.rpow_add hδ];congr 1;ring
    rw [hE]
    calc
      _=(2*D*δ^χ)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card):=by ring
      _<_:=by simpa using H2
  exact hStrict.not_le hU
end
end R339.CSWZ
