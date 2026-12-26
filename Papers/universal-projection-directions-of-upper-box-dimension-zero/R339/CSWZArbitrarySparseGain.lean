import R339.CSWZMacroExtractionBudget
import R339.CSWZDepthShadingCoarsen
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Actual sparse point theorem (CSWZ II Lemma 3.5(ii) geometry): all
physical dyadic depths, arbitrary finite point-dependent shadings,
not only uniform point sets or depths divisible by a macro block.
The earlier actual KT exponent is the sole self-improvement input. -/
theorem actual_arbitrary_sparse_gain {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(ht:0 < t)(htk:t < (k:ℝ))
    (hKT:PositiveKTFurst 1 k m s η):
    ∃ε ρ:ℝ,0 < ε∧0 < ρ∧ρ<η∧∃J:ℕ,∀j ≥ J,
      ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i<1)→
      GridPoints (dyScale j) P→(P.card:ℝ) ≤ dyScale j^(-t)→
      LiteralGridKatzTao (dyScale j) (k:ℝ) ((dyScale j)^(-ε)) j P→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
        (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→
        (∀p∈P,directionGridSpread j (S p) s ((dyScale j)^(-ε)))→
      (dyScale j)^(η-ρ)*(P.card:ℝ)*(M:ℝ) ≤ (affineGridFamily j P S).card:=by
  let t':ℝ:=(t+(k:ℝ))/2
  have ht':0<t':=by unfold t';linarith only [ht,htk]
  have ht'k:t'<(k:ℝ):=by unfold t';linarith only [htk]
  have htt':t<t':=by unfold t';linarith only [htk]
  obtain ⟨eU,ρU,heU,hρU,hAll⟩:=actual_uniform_sparse_gain_allB hk hm hs hs1 hη ht' ht'k hKT
  let r:=min ρU (η/2)
  have hr:0<r:=lt_min hρU (by positivity)
  have hrU:r≤ρU:=min_le_left _ _
  have hrη:r≤η/2:=min_le_right _ _
  let ε:=eU/4
  let ρ:=r/2
  let ζ:=r/8
  have hε:0<ε:=by unfold ε;positivity
  have hρ:0<ρ:=by unfold ρ;positivity
  have hζη:0<ζ:=by unfold ζ;positivity
  have hρη:ρ<η:=by unfold ρ;linarith only [hη,hrη]
  have hgap:0<r-ρ-ζ:=by unfold ρ ζ;linarith only [hr]
  have hEgap:0<eU-ε:=by unfold ε;linarith only [heU]
  obtain ⟨B,hB,hLoss⟩:=actual_macro_extract_budget (k+m) hζη
  obtain ⟨J0,hGain⟩:=hAll B hB
  let Kp:ℝ:=(2:ℝ)^((B+2)*(k+m))
  let Kd:ℝ:=(2:ℝ)^((B+2)*(k*m))
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let Cp:ℝ:=(dyScale B)^(-ε)*((dyScale B)⁻¹)^(k:ℝ)
  let Cd:ℝ:=Kd^2*(dyScale B)^(-ε)
  let Cs:ℝ:=(dyScale B)^(-t)
  have hKp:0<Kp:=by unfold Kp;positivity
  have hKd:0<Kd:=by unfold Kd;positivity
  have hKf:0<Kf:=by unfold Kf;positivity
  have hCp:0≤Cp:=mul_nonneg (Real.rpow_nonneg (dyScale_pos B).le _) (Real.rpow_nonneg (inv_nonneg.mpr (dyScale_pos B).le) _)
  have hCd:0≤Cd:=mul_nonneg (sq_nonneg Kd) (Real.rpow_nonneg (dyScale_pos B).le _)
  have hCs:0≤Cs:=Real.rpow_nonneg (dyScale_pos B).le _
  have hEventually:∀ᶠ n:ℕ in atTop,J0≤n∧Cp ≤ (baseScale B n)^(-(eU-ε))∧Cd ≤ (baseScale B n)^(-(eU-ε))∧
      Cs ≤ (baseScale B n)^(-(t'-t))∧Kf*Kp*Kd ≤ (baseScale B n)^(-(r-ρ-ζ)):=by
    filter_upwards [eventually_ge_atTop J0,baseScale_fixed_budget hB hCp hEgap,
      baseScale_fixed_budget hB hCd hEgap,baseScale_fixed_budget hB hCs (sub_pos.mpr htt'),
      baseScale_fixed_budget hB (mul_nonneg (mul_nonneg hKf.le hKp.le) hKd.le) hgap] with n h0 h1 h2 h3 h4
    exact ⟨h0,h1,h2,h3,h4⟩
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hEventually
  refine ⟨ε,ρ,hε,hρ,hρη,J*B,?_⟩
  intro j hj P hP hHalf hPg hSize hPKT M hM S hS hDir hSp
  let n:=j/B
  let N:=B*n
  let δ:=baseScale B n
  have hδ:0<δ:=baseScale_pos B n
  have hδ1:δ≤1:=dyScale_le_one _
  have hn:J≤n:=(Nat.le_div_iff_mul_le hB).mpr hj
  obtain ⟨hJ0,hB1,hB2,hB3,hB4⟩:=hJ n hn
  obtain ⟨hN,hGap,hScale⟩:=macro_depth_decomp (j:=j) hB
  change N≤j at hN
  change j-N<B at hGap
  have hScale':dyScale N=δ:=rfl
  have hKbound:∀d:ℕ,(depthFiberBound d j N:ℝ)≤(2:ℝ)^((B+2)*d):=by
    intro d
    unfold depthFiberBound
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega : j-N+2≤B+2))
  have hPcoarse:dyScale N≤1:=dyScale_le_one _
  let Q:=P.image (snap (dyScale N))
  have hQn:Q.Nonempty:=hP.image _
  have hQG:GridPoints δ Q:=snap_grid _ _
  have hQHalf:∀p∈Q,∀i,0≤p i∧p i<1:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact actual_snap_half (hHalf p hp)
  obtain ⟨U,hUQ,hUniform,hLossU⟩:=cube_uniform_extract (B:=B) n Q hQn hQG hQHalf
  have hUn:U.Nonempty:=cubeUniform_nonempty hUniform
  have hUG:=gridPoint_subset hQG hUQ
  have hUHalf:∀p∈U,∀i,0≤p i∧p i<1:=fun p hp=>hQHalf p (hUQ hp)
  have hCoarseSize:(U.card:ℝ) ≤ δ^(-t'):=by
    have H:(U.card:ℝ) ≤ P.card:=by exact_mod_cast (Finset.card_le_card hUQ).trans Finset.card_image_le
    calc
      _≤dyScale j^(-t):=H.trans hSize
      _≤Cs*δ^(-t):=macro_depth_negPower hB ht.le
      _≤δ^(-(t+(t'-t))):=baseScale_mul_negPower_le hB3
      _=_:=by congr 1;ring
  have hBranchSize:=baseScale_card_branch_upper hB hUG hUn hCoarseSize
  have hQKT0:=actual_depth_KT hN hPg (Real.rpow_nonneg (dyScale_pos j).le (-ε)) hPKT
  have hKTc:(dyScale j)^(-ε)*(dyScale N/dyScale j)^(k:ℝ) ≤ δ^(-eU):=by
    have H1:=macro_depth_negPower (j:=j) hB hε.le
    have H2:=Real.rpow_le_rpow (div_nonneg (dyScale_pos N).le (dyScale_pos j).le)
      (macro_depth_ratio (j:=j) hB) (Nat.cast_nonneg k)
    calc
      _ ≤ (dyScale B)^(-ε)*δ^(-ε)*((dyScale B)⁻¹)^(k:ℝ):=
        mul_le_mul H1 H2 (Real.rpow_nonneg (div_nonneg (dyScale_pos N).le (dyScale_pos j).le) _) (mul_nonneg (Real.rpow_nonneg (dyScale_pos B).le _) (Real.rpow_nonneg hδ.le _))
      _=Cp*δ^(-ε):=by unfold Cp;ring
      _≤δ^(-(ε+(eU-ε))):=baseScale_mul_negPower_le hB1
      _=_:=by congr 1;ring
  have hUKT:LiteralGridKatzTao δ (k:ℝ) (δ^(-eU)) N U:=
    actual_gridKT_subset_const hδ hQG hUQ hKTc hQKT0
  have hBranchTail:=baseScale_KT_tail_small hB hUG hUniform hUKT
  have hDense:=hGain n hJ0 U hUG hUniform hUHalf hBranchTail hBranchSize
  have hBox:∀p∈P,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  obtain ⟨M',hM',hMM',T,hT,hTd,hTsp,hCount⟩:=actual_depth_shading_coarsen hN P hP hBox M hM S s
    ((dyScale j)^(-ε)) (Real.rpow_nonneg (dyScale_pos j).le _) hS hDir hSp
  have hMle:(M:ℝ)≤Kd*M':=hMM'.trans (mul_le_mul_of_nonneg_right (hKbound _) (Nat.cast_nonneg _))
  have hTconst:((depthFiberBound (k*m) j N:ℝ)^2)*(dyScale j)^(-ε)≤δ^(-eU):=by
    calc
      _≤Kd^2*((dyScale B)^(-ε)*δ^(-ε)):=mul_le_mul
        (pow_le_pow_left₀ (by positivity) (hKbound _) 2) (macro_depth_negPower hB hε.le)
        (Real.rpow_nonneg (dyScale_pos j).le _) (by positivity)
      _=Cd*δ^(-ε):=by unfold Cd;ring
      _≤δ^(-(ε+(eU-ε))):=baseScale_mul_negPower_le hB2
      _=_:=by congr 1;ring
  have hTspU:∀p∈U,directionGridSpread N (T p) s (δ^(-eU)):=fun p hp=>
    directionGridSpread_mono_constant hTconst (hTsp p (hUQ hp))
  have hDensity:(U.card:ℝ)≤δ^(-eU)*U.card:=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (baseScale_negPower_one_le B n heU.le) (Nat.cast_nonneg (α:=ℝ) U.card)
  have HG:=hDense U hUn (Finset.Subset.rfl) hDensity M' hM' T
    (fun p hp=>hT p (hUQ hp)) (fun p hp=>hTd p (hUQ hp)) hTspU
  have heq:Real.exp (macroLog B*(cubeBranchLog B U n-(η-ρU)*(n:ℝ)))=(U.card:ℝ)*δ^(η-ρU):=by
    rw [show macroLog B*(cubeBranchLog B U n-(η-ρU)*(n:ℝ))=
      macroLog B*cubeBranchLog B U n+macroLog B*(-(η-ρU)*(n:ℝ)) by ring,Real.exp_add,
      ←cubeBranchLog_cardExp hB hUG hUn,←baseScale_macroExp]
  rw [heq] at HG
  have hGainR:δ^(η-r)*(U.card:ℝ)*(M':ℝ)≤Kf*((affineGridFamily j P S).card:ℝ):=by
    have H0:δ^(η-r)≤δ^(η-ρU):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hrU])
    have HF:(affineGridFamily N U T).card≤(affineGridFamily N Q T).card:=by
      apply Finset.card_le_card
      intro c hc
      obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
      exact affineGridFamily_mem.mpr ⟨p,hUQ hp,g,hg,rfl⟩
    have Hcount:((affineGridFamily N U T).card:ℝ)≤Kf*((affineGridFamily j P S).card:ℝ):=by
      unfold Kf
      exact_mod_cast HF.trans hCount
    exact (show _≤(U.card:ℝ)*δ^(η-ρU)*(M':ℝ) by rw [mul_comm (U.card:ℝ)];gcongr).trans (HG.trans Hcount)
  have hPcard:(P.card:ℝ)≤Kp*δ^(-ζ)*(U.card:ℝ):=by
    have H0:(P.card:ℝ)≤(depthFiberBound (k+m) j N:ℝ)*Q.card:=by exact_mod_cast point_depth_parent_card hN P hPg
    have H1:(Q.card:ℝ)≤(((2*(B*(k+m)+1):ℕ):ℝ)^n)*(U.card:ℝ):=by exact_mod_cast hLossU
    have H2:(Q.card:ℝ)≤δ^(-ζ)*U.card:=H1.trans (mul_le_mul_of_nonneg_right (hLoss n) (Nat.cast_nonneg _))
    exact H0.trans (calc
      _≤Kp*(δ^(-ζ)*U.card):=mul_le_mul (hKbound _) H2 (Nat.cast_nonneg _) hKp.le
      _=_:=by ring)
  have hScaleMono:dyScale j^(η-ρ)≤δ^(η-ρ):=Real.rpow_le_rpow (dyScale_pos j).le (dyScale_le _ _ hN) (by linarith only [hρη])
  have hCoeff:Kf*(δ^(η-ρ)*(Kp*δ^(-ζ))*Kd)≤δ^(η-r):=by
    calc
      _=(Kf*Kp*Kd)*(δ^(η-ρ)*δ^(-ζ)):=by ring
      _=(Kf*Kp*Kd)*δ^(η-ρ-ζ):=by rw [←Real.rpow_add hδ];congr 2 <;> ring
      _≤δ^(-(r-ρ-ζ))*δ^(η-ρ-ζ):=mul_le_mul_of_nonneg_right hB4 (Real.rpow_nonneg hδ.le _)
      _=_:=by rw [←Real.rpow_add hδ];congr 1;ring
  apply (le_of_mul_le_mul_left ?_ hKf)
  calc
    _≤Kf*(δ^(η-ρ)*(Kp*δ^(-ζ)*U.card)*(Kd*M')):=by gcongr
    _=Kf*(δ^(η-ρ)*(Kp*δ^(-ζ))*Kd)*(U.card:ℝ)*(M':ℝ):=by ring
    _≤δ^(η-r)*(U.card:ℝ)*(M':ℝ):=by gcongr
    _≤_:=hGainR
end
end R339.CSWZ
