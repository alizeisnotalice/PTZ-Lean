import R339.CSWZBoundedUnitCharts
import R339.CSWZArbitrarySparseGain
import R339.CSWZPositiveCriticalTransfer
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Critical lower bound on a fixed bounded translated chart. The
normalization uses an actual largest occupied integer cube, preserving
all fine point-grid counts and actual direction labels. -/
theorem actual_bounded_critical_gain {k m:ℕ}{s η:ℝ}
    (hCrit:PositiveCriticalFurst 1 k m s η)(R:ℕ){ρ:ℝ}(hρ:0<ρ):
    ∃ε:ℝ,0<ε∧∃J:ℕ,∀j ≥ J,∀P:Finset (Param (k+m)),P.Nonempty→
      GridPoints (dyScale j) P→(∀p∈P,∀i,|p i| ≤ (R:ℝ))→
      LiteralGridFrostman (dyScale j) (k:ℝ) ((dyScale j)^(-ε)) j P→
      ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→
      (∀p∈P,directionGridSpread j (S p) s ((dyScale j)^(-ε)))→
      (dyScale j)^(η+ρ-(k:ℝ))*(M:ℝ)≤(affineGridFamily j P S).card:=by
  unfold PositiveCriticalFurst at hCrit
  simp only [baseScale,one_mul] at hCrit
  obtain ⟨e,J0,he,H⟩:=hCrit (ρ/2) (by positivity)
  let ε:=e/2
  have hε:0<ε:=by unfold ε;positivity
  let K:ℝ:=((2*R+3:ℕ):ℝ)^(k+m)
  let A:ℝ:=(5:ℝ)^k
  have hK:0≤K:=by unfold K;positivity
  have hA:0<A:=by unfold A;positivity
  have hTail:∀ᶠ j:ℕ in atTop,K≤(dyScale j)^(-ε)∧A≤(dyScale j)^(-(ρ/2)):=by
    filter_upwards [(subexpBudget_const hK).2 ε hε,(subexpBudget_const hA.le).2 (ρ/2) (by positivity)] with j h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,hε,max J0 J1,?_⟩
  intro j hj P hP hPg hBox hPF M hM S hS hDir hSp
  obtain ⟨hKP,hAP⟩:=hJ1 j ((le_max_right _ _).trans hj)
  obtain ⟨u,hQn,hQHalf,hQg,hCount,hQcard,hQsub,hCells⟩:=actual_bounded_unit_normalize R hP hPg hBox
  let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  let V:=fun q=>S (q+unitOrigin u)
  have hF:LiteralGridFrostman (dyScale j) (k:ℝ) ((dyScale j)^(-e)) j Q:=by
    intro i hi v
    have HL:=hCells i hi v
    have HP:=hPF i hi (v+unitShiftCode i u)
    rw [gridPoint_card (dyScale_pos j) hPg] at HP
    rw [gridPoint_card (dyScale_pos j) hQg]
    have hK':(dyScale j)^(-ε)*K ≤ (dyScale j)^(-e):=by
      calc
        _≤(dyScale j)^(-ε)*(dyScale j)^(-ε):=mul_le_mul_of_nonneg_left hKP (Real.rpow_nonneg (dyScale_pos j).le _)
        _=_:=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;unfold ε;ring
    refine HL.trans (HP.trans ?_)
    calc
      _≤ (dyScale j)^(-ε)*(dyScale i)^(k:ℝ)*(K*Q.card):=mul_le_mul_of_nonneg_left hCount (mul_nonneg (Real.rpow_nonneg (dyScale_pos j).le _) (Real.rpow_nonneg (dyScale_pos i).le _))
      _=((dyScale j)^(-ε)*K)*(dyScale i)^(k:ℝ)*Q.card:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg (dyScale_pos i).le _)) (Nat.cast_nonneg _)
  have hSC:∀q∈Q,(V q).card=M:=fun q hq=>hS _ (hQsub q hq)
  have hSD:∀q∈Q,∀g∈V q,StrictGridDirection j g:=fun q hq g hg=>hDir _ (hQsub q hq) g hg
  have hSpC:(dyScale j)^(-ε)≤(dyScale j)^(-e):=Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by unfold ε;linarith only [he])
  have hVS:∀q∈Q,directionGridSpread j (V q) s ((dyScale j)^(-e)):=fun q hq=>
    directionGridSpread_mono_constant hSpC (hSp _ (hQsub q hq))
  have HG:dyScale j^(η+ρ/2-(k:ℝ))*(M:ℝ) ≤ (affineGridFamily j Q V).card:=by
    simpa only [baseScale,one_mul] using H j ((le_max_left _ _).trans hj) Q hQn hQHalf hQg hF M hM V hSC hSD hVS
  have hTrans:((affineGridFamily j Q V).card:ℝ)≤A*((affineGridFamily j P S).card:ℝ):=by
    unfold A V
    exact_mod_cast actual_positive_unit_translate_count P Q u S hQsub
  apply (le_of_mul_le_mul_left ?_ hA)
  calc
    _≤dyScale j^(-(ρ/2))*(dyScale j^(η+ρ-(k:ℝ))*(M:ℝ)):=mul_le_mul_of_nonneg_right hAP (mul_nonneg (Real.rpow_nonneg (dyScale_pos j).le _) (Nat.cast_nonneg _))
    _=dyScale j^(η+ρ/2-(k:ℝ))*(M:ℝ):=by rw [←mul_assoc,←Real.rpow_add (dyScale_pos j)];congr 2;ring
    _≤_:=HG.trans hTrans

/-- Sparse KT gain on a genuine fixed bounded anisotropic chart.
Point count as well as affine-cell count is preserved up to the actual
integer chart cover, paid from a strictly positive gain reserve. -/
theorem actual_bounded_sparse_gain {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s≤1)(hη:0 < η)(ht:0 < t)(htk:t < (k:ℝ))
    (hKT:PositiveKTFurst 1 k m s η)(R:ℕ):
    ∃ε ρ:ℝ,0<ε∧0<ρ∧ρ<η∧∃J:ℕ,∀j ≥ J,∀P:Finset (Param (k+m)),P.Nonempty→
      GridPoints (dyScale j) P→(∀p∈P,∀i,|p i| ≤ (R:ℝ))→
      (P.card:ℝ)≤dyScale j^(-t)→
      LiteralGridKatzTao (dyScale j) (k:ℝ) ((dyScale j)^(-ε)) j P→
      ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→
      (∀p∈P,directionGridSpread j (S p) s ((dyScale j)^(-ε)))→
      (dyScale j)^(η-ρ)*(P.card:ℝ)*(M:ℝ)≤(affineGridFamily j P S).card:=by
  obtain ⟨ε,r,hε,hr,hrη,J0,H⟩:=actual_arbitrary_sparse_gain hk hm hs hs1 hη ht htk hKT
  let ρ:=r/2
  have hρ:0<ρ:=by unfold ρ;positivity
  have hρη:ρ<η:=by unfold ρ;linarith only [hη,hrη]
  let K:ℝ:=((2*R+3:ℕ):ℝ)^(k+m)
  let A:ℝ:=(5:ℝ)^k
  have hK:0≤K:=by unfold K;positivity
  have hA:0<A:=by unfold A;positivity
  have hTail:∀ᶠ j:ℕ in atTop,A*K≤(dyScale j)^(-(r/2)):=
    (subexpBudget_const (mul_nonneg hA.le hK)).2 (r/2) (by positivity)
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,ρ,hε,hρ,hρη,max J0 J1,?_⟩
  intro j hj P hP hPg hBox hSize hPKT M hM S hS hDir hSp
  obtain ⟨u,hQn,hQHalf,hQg,hCount,hQcard,hQsub,hCells⟩:=actual_bounded_unit_normalize R hP hPg hBox
  let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  let V:=fun q=>S (q+unitOrigin u)
  have hF:LiteralGridKatzTao (dyScale j) (k:ℝ) ((dyScale j)^(-ε)) j Q:=fun i hi v=>
    (hCells i hi v).trans (hPKT i hi (v+unitShiftCode i u))
  have hQSize:(Q.card:ℝ)≤dyScale j^(-t):=(show (Q.card:ℝ)≤(P.card:ℝ) by exact_mod_cast hQcard).trans hSize
  have HG:=H j ((le_max_left _ _).trans hj) Q hQn hQHalf hQg hQSize hF M hM V
    (fun q hq=>hS _ (hQsub q hq)) (fun q hq g hg=>hDir _ (hQsub q hq) g hg) (fun q hq=>hSp _ (hQsub q hq))
  have hTrans:((affineGridFamily j Q V).card:ℝ)≤A*((affineGridFamily j P S).card:ℝ):=by
    unfold A V
    exact_mod_cast actual_positive_unit_translate_count P Q u S hQsub
  have hB:=hJ1 j ((le_max_right _ _).trans hj)
  apply (le_of_mul_le_mul_left ?_ hA)
  calc
    _≤A*(dyScale j^(η-ρ)*(K*Q.card)*(M:ℝ)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (Real.rpow_nonneg (dyScale_pos j).le _)) (Nat.cast_nonneg _)) hA.le
    _=(A*K)*dyScale j^(η-ρ)*(Q.card:ℝ)*(M:ℝ):=by ring
    _≤(dyScale j)^(-(r/2))*dyScale j^(η-ρ)*(Q.card:ℝ)*(M:ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (dyScale_pos j).le _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _=dyScale j^(η-r)*(Q.card:ℝ)*(M:ℝ):=by rw [←Real.rpow_add (dyScale_pos j)];congr 3;unfold ρ;ring
    _≤_:=HG.trans hTrans
end
end R339.CSWZ
