import R339.CSWZSignedSourceTheorems
import R339.CSWZRegularInterpolation
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma choose_coarse_dyadic {j:ℕ}{r:ℝ}(hr:dyScale j ≤ r)(hr1:r ≤ 1):
    ∃i ≤ j,r ≤ dyScale i∧dyScale i ≤ 2*r:=by
  have H:=choose_coarse_block (B:=1) (n:=j) (by omega) (by simpa [baseScale] using hr) hr1
  simpa [baseScale] using H

lemma gridFrostman_to_discrete {m j:ℕ}{T:Finset (Param m)}{β C:ℝ}(hβ:0 ≤ β)(hβm:β ≤ m)(hC:1 ≤ C)
    (hTg:GridPoints (dyScale j) T)(hT:LiteralGridFrostman (dyScale j) β C j T):
    DiscreteFrostman T (dyScale j) β ((10:ℝ)^m*C):=by
  intro x r hr
  have hr0:0 < r:=(dyScale_pos j).trans_le hr
  have hCm:0 ≤ C:=by linarith
  by_cases hr1:r ≤ 1
  · obtain ⟨i,hi,hri,hir⟩:=choose_coarse_dyadic hr hr1
    let s:=dyScale i
    let U:=gridNeighbors 2 (gridIndex s x)
    let P:=T.filter fun y=> y∈ball x r
    let F:=fun u:Lattice m=> T.filter fun y=> y∈gridCell s u
    have hSub:P⊆U.biUnion F:=by
      intro p hp
      obtain ⟨hp,hD⟩:=Finset.mem_filter.mp hp
      have hD':dist p x ≤ (1:ℕ)*s:=by simpa using (Metric.mem_ball.mp hD).le.trans hri
      exact Finset.mem_biUnion.mpr ⟨gridIndex s p,gridNeighbors_mem (fun a=> by simpa using gridIndex_near (dyScale_pos i) p x 1 hD' a),Finset.mem_filter.mpr ⟨hp,(gridCell_iff (dyScale_pos i) _ _).mpr rfl⟩⟩
    have hCard:∀u∈U,((F u).card:ℝ) ≤ C*s^β*T.card:=by
      intro u hu
      have h := hT i hi u
      rw [gridPoint_card (dyScale_pos j) hTg,gridPoint_card (dyScale_pos j) (gridPoint_subset hTg (Finset.filter_subset _ _))] at h
      exact h
    have hSum:(P.card:ℝ) ≤ (U.card:ℝ)*(C*s^β*T.card):=by
      calc
        _ ≤ ((U.biUnion F).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
        _ ≤ ∑u∈U,((F u).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑_u∈U,C*s^β*T.card:=Finset.sum_le_sum hCard
        _=_:=by simp
    have hU:(U.card:ℝ)=(5:ℝ)^m:=by
      have H:=gridNeighbors_card (by norm_num:0 ≤ (2:ℤ)) (gridIndex s x)
      convert congrArg (fun n:ℕ=> (n:ℝ)) H using 1  <;>  simp [U]
    have hpow:s^β ≤ (2:ℝ)^m*r^β:=by
      calc
        _ ≤ (2*r)^β:=Real.rpow_le_rpow (dyScale_pos i).le hir hβ
        _=(2:ℝ)^β*r^β:=Real.mul_rpow (by norm_num) hr0.le
        _ ≤ (2:ℝ)^m*r^β:=by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
          rw [←Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβm
    change (P.card:ℝ) ≤ _
    rw [hU] at hSum
    exact hSum.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCm) (Nat.cast_nonneg _)) (by positivity)).trans_eq (by
      have hP10:(10:ℝ)^m=5^m*2^m:=by rw [←mul_pow];norm_num
      rw [hP10]
      ring))
  · have hP:1 ≤ r^β:=Real.one_le_rpow (le_of_not_ge hr1) hβ
    have hS:1 ≤ (10:ℝ)^m:=one_le_pow₀ (by norm_num)
    have h1:1 ≤ (10:ℝ)^m*C:=by nlinarith only [hS,hC,mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hC)]
    have HH:1 ≤ ((10:ℝ)^m*C)*r^β:=by nlinarith only [h1,hP,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hP)]
    exact (by exact_mod_cast Finset.card_filter_le _ _ : ((T.filter fun y=> y∈ball x r).card:ℝ) ≤ T.card).trans (by
      simpa using mul_le_mul_of_nonneg_right HH (Nat.cast_nonneg (α:=ℝ) T.card))

/-- Source regularity of uniform probability on finite grid points
using its literal Euclidean balls. -/
def EuclideanGridFrostman {m:ℕ}(T:Finset (Param m))(δ β C:ℝ):Prop:=
  ∀x:Param m,∀r ≥ δ,((T.filter fun y=> euclideanDist y x < r).card:ℝ) ≤ C*r^β*T.card

lemma euclideanFrostman_to_discrete {m:ℕ}{T:Finset (Param m)}{δ β C:ℝ}(hδ:0 < δ)(hβ:0 ≤ β)(hβm:β ≤ m)(hC:0 ≤ C)
    (hT:EuclideanGridFrostman T δ β C):
    DiscreteFrostman T δ β (((m:ℝ)+1)^m*C):=by
  intro x r hr
  have hr0:=hδ.trans_le hr
  let M:ℝ:=(m:ℝ)+1
  have hM:1 ≤ M:=by unfold M;linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hMr:r ≤ M*r:=by simpa using mul_le_mul_of_nonneg_right hM hr0.le
  have hSub:T.filter (fun y=> y∈ball x r)⊆T.filter (fun y=> euclideanDist y x < M*r):=by
    intro p hp
    obtain ⟨hp,hD⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,(euclideanDist_le_mul_dist p x).trans_lt (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hD) (by linarith))⟩
  calc
    _ ≤ ((T.filter fun y=> euclideanDist y x < M*r).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _ ≤ C*(M*r)^β*T.card:=hT x _ (hr.trans hMr)
    _ ≤ ((M^m)*C)*r^β*T.card:=by
      rw [Real.mul_rpow (by linarith :0 ≤ M) hr0.le]
      have hP:M^β ≤ M^m:=by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hM hβm
      calc
        _ ≤ C*(M^m*r^β)*T.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hr0.le _)) hC) (Nat.cast_nonneg _)
        _=_:=by ring

/-- The actual signed-grid arbitrary-G ABC estimate. Either literal
dyadic cube Frostman or true Euclidean uniform probability Frostman
is accepted. Uniform over compact-contained parameter rectangles. -/
theorem actual_signed_ABC_uniform {k m:ℕ}
    (hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)(frame:OrthonormalBasis (Fin k) ℝ E)
    (αmax βmin γmin:ℝ)(hαmax:0 ≤ αmax)(hαk:αmax < k)(hβ:0 < βmin)(hβm:βmin ≤ m)(hγ:0 < γmin)(hγ1:γmin ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀j ≥ J,∀α β γ:ℝ,0 ≤ α→α ≤ αmax→βmin ≤ β→β ≤ m→γmin ≤ γ→γ ≤ 1→
      ∀A:Finset (Param k),GridPoints (dyScale j) A→(∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀T:Finset (Param m),T.Nonempty→GridPoints (dyScale j) T→(∀x∈T,∀i,|x i| ≤ 1)→
      (LiteralGridFrostman (dyScale j) β ((dyScale j)^(-χ)) j T ∨ EuclideanGridFrostman T (dyScale j) β ((dyScale j)^(-χ)))→
      ∀Θ:Finset (Param (k*m)),Θ.Nonempty→GridPoints (dyScale j) Θ→(∀θ∈Θ,∀a,|θ a| ≤ 1)→
      SignedGridSpread j Θ γ ((dyScale j)^(-χ))→
      ∃θ∈Θ,∀G⊆A×ˢT,(dyScale j)^χ*(A.card:ℝ)*T.card ≤ G.card→
        (dyScale j)^(-χ)*(A.card:ℝ) ≤ (projectionCoverCount (dyScale j) (G.image fun p=> p.1+slopeApply θ p.2):ℝ):=by
  obtain ⟨χ0,hχ0,J0,H⟩:=actual_indexed_ABC hd hk hm frame αmax βmin γmin hαmax hαk hβ hβm hγ hγ1
  let χ:=χ0/2
  have hχ:0 < χ:=by unfold χ;positivity
  have hχχ:χ ≤ χ0:=by unfold χ;linarith
  let D:ℝ:=max ((10:ℝ)^m) (((m:ℝ)+1)^m)
  have hD:0 ≤ D:=le_max_of_le_left (by positivity)
  have hTail:∀ᶠ j:ℕ in atTop,D*(dyScale j)^χ < 1:=
    ((dyScale_pos_power_zero hχ).const_mul D).eventually (gt_mem_nhds (by simp:D*0 < 1))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨χ,hχ,max J0 J1,?_⟩
  intro j hj α β γ hα hαm hβmin hβ' hγmin hγ' A hAg hAb hAc T hT hTg hTb hTF Θ hΘ hΘg hΘb hS
  let δ:=dyScale j
  have hδ:=dyScale_pos j
  have hδ1:=dyScale_le_one j
  by_cases hA:A.Nonempty
  · have hAmax:(A.card:ℝ) ≤ δ^(-αmax):=hAc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hαm]))
    have hC:1 ≤ δ^(-χ):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -χ ≤ 0 by linarith)
    have hF:DiscreteFrostman T δ β (D*δ^(-χ)):=by
      rcases hTF with hF|hF
      · intro x r hr
        exact (gridFrostman_to_discrete (hβ.trans_le hβmin).le hβ' hC hTg hF x r hr).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (hδ.trans_le hr).le _)) (Nat.cast_nonneg _))
      · intro x r hr
        exact (euclideanFrostman_to_discrete hδ (hβ.trans_le hβmin).le hβ' (by linarith) hF x r hr).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (hδ.trans_le hr).le _)) (Nat.cast_nonneg _))
    have hTail':D*δ^χ ≤ 1:=(hJ1 j (le_trans (le_max_right _ _) hj)).le
    have hScale:D*δ^(-χ) ≤ δ^(-χ0):=by
      have hE:δ^(-χ)=δ^χ*δ^(-χ0):=by rw [←Real.rpow_add hδ];congr 1;unfold χ;ring
      rw [hE,←mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hTail' (Real.rpow_nonneg hδ.le (-χ0))
    have hF0:DiscreteFrostman T δ β (δ^(-χ0)):=fun x r hr=> (hF x r hr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg (hδ.trans_le hr).le _)) (Nat.cast_nonneg _))
    have hC0:1 ≤ δ^(-χ0):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -χ0 ≤ 0 by linarith)
    have hFmin:=discreteFrostman_mono_exp hδ hβ.le hβmin hC0 hF0
    have hS0:IndexedLiteralSpread j (signedCells j) Θ γmin (δ^(-χ0)):=
      indexedLiteralSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχχ]))
        (indexedLiteralSpread_mono_gamma hγmin (Real.rpow_nonneg hδ.le _) hS)
    obtain ⟨θ,hθ,h⟩:=H j (le_trans (le_max_left _ _) hj) A hA hAg hAb hAmax T hT hTg hTb hFmin id (signedCells j) Θ hΘ hΘb (signed_cell_near hΘg) hS0
    refine ⟨θ,hθ,?_⟩
    intro G hG hGL
    have hGL0:δ^χ0*(A.card:ℝ)*T.card ≤ G.card:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hχχ) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hGL
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχχ])) (Nat.cast_nonneg _)).trans (h G hG hGL0)
  · obtain ⟨θ,hθ⟩:=hΘ
    exact ⟨θ,hθ,fun G hG _=> by simp [Finset.not_nonempty_iff_eq_empty.mp hA]⟩
end
end R339.CSWZ
