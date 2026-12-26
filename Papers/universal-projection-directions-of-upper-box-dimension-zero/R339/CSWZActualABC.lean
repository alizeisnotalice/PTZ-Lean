import R339.CSWZABCCollision
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma literalSpread_mono_constant {k m B N:ℕ}{F:Finset (Fin (k*m)→ℕ)}{γ C D:ℝ}
    (h:C ≤ D)(H:LiteralSpread B N F γ C):LiteralSpread B N F γ D := by
  intro T hT ℓ hS
  refine (H T hT ℓ hS).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)

lemma nearDiff_frostman_count {m:ℕ}(T:Finset (Param m)){δ r β C:ℝ}(hr:δ ≤ r)
    (hT:DiscreteFrostman T δ β C):
    (∑b∈T,∑b'∈T,if euclideanDist (b-b') 0 < r then (1:ℝ) else 0) ≤ C*r^β*(T.card:ℝ)^2 := by
  have hNear:∀b:Param m,T.filter (fun b'=>euclideanDist (b-b') 0 < r)⊆T.filter (fun b'=>b'∈ball b r) := by
    intro b b' hb'
    obtain ⟨hb',hD⟩ := Finset.mem_filter.mp hb'
    refine Finset.mem_filter.mpr ⟨hb',?_⟩
    have H := dist_le_euclideanDist (b-b') 0
    rw [dist_zero_right,←dist_eq_norm,dist_comm] at H
    exact H.trans_lt hD
  calc
    _ ≤ ∑b∈T,C*r^β*T.card := by
      apply Finset.sum_le_sum
      intro b hb
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (by exact_mod_cast Finset.card_le_card (hNear b) : ((T.filter fun b'=>euclideanDist (b-b') 0 < r).card:ℝ) ≤ 
        (T.filter fun b'=>b'∈ball b r).card).trans (hT b r hr)
    _=_ := by simp;ring

lemma direction_code_cover {k m B N:ℕ}(g:Fin (k*m)→ℕ)(G:Finset (Param k×Param m)):
    (G.image (directionSumCode B N g)).card=
      projectionCoverCount (baseScale B N) (G.image (fun p=>p.1+slopeApply (directionCenter B N g) p.2)) := by
  unfold projectionCoverCount directionSumCode
  rw [Finset.image_image]
  rfl

/-- Actual all-subsets ABC sum-product statement on the
positive slope chart required for R339. Proof directly uses
the L² flattening established from the true inverse theorem
and the exact finite first-moment collision identity. In
particular the chosen arbitrary G may depend on direction;
no simultaneous selection or regularity of G is assumed. -/
theorem actual_ABC {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α β γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hβ:0 < β)(hβm:β ≤ m)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀B N:ℕ,J ≤ B*N→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (baseScale B N) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (baseScale B N)^(-α)→
      ∀T:Finset (Param m),T.Nonempty→GridPoints (baseScale B N) T→
      (∀x∈T,∀i,|x i| ≤ 1)→DiscreteFrostman T (baseScale B N) β ((baseScale B N)^(-χ))→
      ∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
      LiteralSpread B N F γ ((baseScale B N)^(-χ))→
      ∃g∈F,∀G⊆A×ˢT,(baseScale B N)^χ*(A.card:ℝ)*T.card ≤ G.card→
       (baseScale B N)^(-χ)*(A.card:ℝ) ≤ 
         (projectionCoverCount (baseScale B N) (G.image (fun p=>p.1+slopeApply (directionCenter B N g) p.2)):ℝ) := by
  obtain ⟨ε0,hε0,J0,H⟩ := actual_matrix_flattening hd hk hm frame α γ hα hαk hγ hγ1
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
  intro B N hj A hA hAg hAb hAc T hT hTg hTb hFrost F hF hFC hSpread
  let j := B*N
  let δ := baseScale B N
  have hδ:0 < δ := baseScale_pos _ _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  by_contra! hBad
  have hEvery:∀g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ fullDirectionCollisions B N A T g := by
    intro g hg
    obtain ⟨G,hG,hGL,hGS⟩ := hBad g hg
    rw [←direction_code_cover] at hGS
    exact bad_restricted_direction_collision g A T hA hT χ G hG hGL hGS
  have hLower:δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card ≤ ∑g∈F,fullDirectionCollisions B N A T g := by
    calc
      _=∑g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 := by simp;ring
      _ ≤ _ := Finset.sum_le_sum hEvery
  have hSpread0:LiteralSpread B N F γ (δ^(-ε0)) := 
    literalSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχε])) hSpread
  let near := fun b b':Param m=>euclideanDist (b-b') 0 < δ^e
  have hN:∀b∈T,∀b'∈T,firstMomentCollision B N 3 A F (b-b') ≤ 
      D*(A.card:ℝ)*F.card*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ)*F.card := by
    intro b hb b' hb'
    by_cases hNear:near b b'
    · rw [if_pos hNear,mul_one]
      have H1 := firstMoment_trivial 3 A F (b-b') hAg
      have H2:0 ≤ D*δ^e*(A.card:ℝ)*F.card := by positivity
      change firstMomentCollision B N 3 A F (b-b') ≤ D*(A.card:ℝ)*F.card at H1
      linarith only [H1,H2]
    · rw [if_neg hNear,mul_zero,zero_add]
      have hFar:δ^e ≤ euclideanDist (b-b') 0 := le_of_not_gt hNear
      have hbbox:∀i,|(b-b') i| ≤ 2 := by
        intro i
        change |b i-b' i| ≤ 2
        exact (abs_sub _ _).trans (by linarith only [hTb b hb i,hTb b' hb' i])
      have hFar0:δ^ε0 ≤ euclideanDist (b-b') 0 := 
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0).trans hFar
      have hFlat := H B N (by omega) A hA hAg hAb hAc F hF hFC hSpread0 (b-b') hbbox hFar0
      have H1 := firstMoment_l2_bound 3 A F (b-b') hA hF hAg ε0 hFlat.le
      change firstMomentCollision B N 3 A F (b-b') ≤ D*δ^ε0*A.card*F.card at H1
      exact H1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0) hD.le)
          hA'.le) hF'.le)
  have hr:δ ≤ δ^e:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he1
  have hNearCount := nearDiff_frostman_count T hr hFrost
  change (∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0) ≤ δ^(-χ)*(δ^e)^β*(T.card:ℝ)^2 at hNearCount
  rw [←Real.rpow_mul hδ.le,←Real.rpow_add hδ,show -χ+e*β=e*β-χ by ring] at hNearCount
  have hNearExp:δ^(e*β-χ) ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχβ,hχ])
  have hFarExp:δ^e ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχe,hχ])
  have H1:(∑b∈T,∑b'∈T,firstMomentCollision B N 3 A F (b-b')) ≤ 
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
  have hU := hLower.trans ((ABC_total_collision_upper A T F).trans H1)
  have hPos:0 < (δ^(3*χ))*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by positivity
  have hSmall:(2*D)*δ^χ < 1 := hJ1 j (by unfold j;omega)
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
