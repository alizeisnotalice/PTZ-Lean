import R339.CSWZMacroExtractionBudget
import R339.CSWZDepthShadingCoarsen
import R339.CSWZDepthCoarsen
import R339.CSWZUniformCriticalImprove
import R339.CSWZCriticalReflectionReverse
import R339.CSWZCriticalToKT
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Remove all macro-depth and uniformity restrictions from the actual
critical improvement. Exact bounded last-level coarsening, relative
Frostman density, and the actual uniform extraction are paid explicitly. -/
theorem actual_positive_critical_improvement {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(hηk:η ≤ (k:ℝ))
    (hCrit:PositiveCriticalFurst 1 k m s η)(hKT:PositiveKTFurst 1 k m s η):
    ∃η':ℝ,0 ≤ η'∧η' < η∧PositiveCriticalFurst 1 k m s η':=by
  obtain ⟨eU,rU,heU,hrU,hrUη,HAll⟩:=actual_uniform_critical_gain_allB hk hm hs hs1 hη hCrit hKT
  let ε:=eU/4
  let ζ:=eU/4
  let r:=rU/2
  have hε:0 < ε:=by unfold ε;positivity
  have hζ:0 < ζ:=by unfold ζ;positivity
  have hr:0 < r:=by unfold r;positivity
  have hgap:0 < rU-r:=by unfold r;linarith only [hrU]
  have hη':0 ≤ η-r:=by unfold r;linarith only [hrUη,hη]
  have hq:0 ≤ (k:ℝ)-η+r:=by linarith only [hηk,hr]
  obtain ⟨B,hB,hLoss⟩:=actual_macro_extract_budget (k+m) hζ
  obtain ⟨J0,Hgain⟩:=HAll B hB
  let Kp:ℝ:=(2:ℝ)^((B+2)*(k+m))
  let Kd:ℝ:=(2:ℝ)^((B+2)*(k*m))
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let Cp:=Kp*(dyScale B)^(-ε)
  let Cd:=Kd^2*(dyScale B)^(-ε)
  let Kδ:ℝ:=(dyScale B)^(-((k:ℝ)-η+r))
  have hKp:0 < Kp:=by unfold Kp;positivity
  have hKd:0 < Kd:=by unfold Kd;positivity
  have hKf:0 < Kf:=by unfold Kf;positivity
  have hCp:0 ≤ Cp:=mul_nonneg hKp.le (Real.rpow_nonneg (dyScale_pos B).le _)
  have hCd:0 ≤ Cd:=mul_nonneg (sq_nonneg Kd) (Real.rpow_nonneg (dyScale_pos B).le _)
  have hKδ:0 ≤ Kδ:=Real.rpow_nonneg (dyScale_pos B).le _
  have hEp:0 < eU-ε-ζ:=by unfold ε ζ;linarith only [heU]
  have hEd:0 < eU-ε:=by unfold ε;linarith only [heU]
  have hEvt:∀ᶠ n:ℕ in atTop,J0 ≤ n∧Cp ≤ (baseScale B n)^(-(eU-ε-ζ))∧Cd ≤ (baseScale B n)^(-(eU-ε))∧
      Kf*Kδ*Kd ≤ (baseScale B n)^(-(rU-r)):=by
    filter_upwards [eventually_ge_atTop J0,baseScale_fixed_budget hB hCp hEp,
      baseScale_fixed_budget hB hCd hEd,baseScale_fixed_budget hB (mul_nonneg (mul_nonneg hKf.le hKδ) hKd.le) hgap] with n h0 h1 h2 h3
    exact ⟨h0,h1,h2,h3⟩
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hEvt
  refine ⟨η-r,hη',by linarith only [hr],?_⟩
  unfold PositiveCriticalFurst
  simp only [baseScale,one_mul]
  intro ρ hρ
  refine ⟨ε,J*B,hε,?_⟩
  intro j hj P hP hHalf hPg hPF M hM S hS hDir hSp
  let n:=j/B
  let N:=B*n
  let δ:=baseScale B n
  have hδ:0 < δ:=baseScale_pos B n
  have hδ1:δ ≤ 1:=dyScale_le_one _
  have hn:J ≤ n:=(Nat.le_div_iff_mul_le hB).mpr hj
  obtain ⟨hJ0,hB1,hB2,hB3⟩:=hJ n hn
  obtain ⟨hN,hGap,hScale⟩:=macro_depth_decomp (j:=j) hB
  change N ≤ j at hN
  change j-N < B at hGap
  have hKbound:∀d:ℕ,(depthFiberBound d j N:ℝ) ≤ (2:ℝ)^((B+2)*d):=by
    intro d
    unfold depthFiberBound
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega : j-N+2 ≤ B+2))
  let Q:=P.image (snap (dyScale N))
  have hQn:Q.Nonempty:=hP.image _
  have hQg:GridPoints δ Q:=snap_grid _ _
  have hQHalf:∀p∈Q,∀i,0 ≤ p i∧p i < 1:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=mem_image_actual.mp hq
    exact actual_snap_half (hHalf p hp)
  obtain ⟨U,hUQ,hU,hLossU⟩:=cube_uniform_extract (B:=B) n Q hQn hQg hQHalf
  have hUn:=cubeUniform_nonempty hU
  have hUg:=gridPoint_subset hQg hUQ
  have hUHalf:∀p∈U,∀i,0 ≤ p i∧p i < 1:=fun p hp=>hQHalf p (hUQ hp)
  have hQF:=actual_depth_frostman hN hPg (Real.rpow_nonneg (dyScale_pos j).le (-ε)) hPF
  have hQDen:(Q.card:ℝ) ≤ δ^(-ζ)*U.card:=by
    have H:(Q.card:ℝ) ≤ (((2*(B*(k+m)+1):ℕ):ℝ)^n)*(U.card:ℝ):=by exact_mod_cast hLossU
    exact H.trans (mul_le_mul_of_nonneg_right (hLoss n) (Nat.cast_nonneg _))
  have hQconst:(depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε) ≤ Cp*δ^(-ε):=by
    exact (mul_le_mul (hKbound _) (macro_depth_negPower hB hε.le) (Real.rpow_nonneg (dyScale_pos j).le _) hKp.le).trans_eq (by unfold Cp;ring)
  have hUconst:((depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε))*δ^(-ζ) ≤ δ^(-eU):=by
    calc
      _ ≤ Cp*δ^(-ε)*δ^(-ζ):=mul_le_mul_of_nonneg_right hQconst (Real.rpow_nonneg hδ.le _)
      _=Cp*δ^(-(ε+ζ)):=by rw [mul_assoc,←Real.rpow_add hδ];congr 2;ring
      _ ≤ δ^(-(ε+ζ+(eU-ε-ζ))):=baseScale_mul_negPower_le hB1
      _=_:=by congr 1;ring
  have hUF:LiteralGridFrostman δ (k:ℝ) (δ^(-eU)) N U:=by
    intro i hi v
    have H:=hQF i hi v
    change (projectionCoverCount δ (Q.filter fun x=>x∈gridCell (dyScale i) v):ℝ) ≤
      (depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε)*dyScale i^(k:ℝ)*(projectionCoverCount δ Q:ℝ) at H
    rw [gridPoint_card hδ hQg,gridPoint_card hδ (gridPoint_subset hQg (Finset.filter_subset _ _))] at H
    rw [gridPoint_card hδ hUg,gridPoint_card hδ (gridPoint_subset hUg (Finset.filter_subset _ _))]
    have hSub:U.filter (fun x=>x∈gridCell (dyScale i) v)⊆Q.filter (fun x=>x∈gridCell (dyScale i) v):=Finset.filter_subset_filter _ hUQ
    have hCard:((U.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ) ≤ ((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    have hNN:0 ≤ (depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε):=mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (dyScale_pos j).le _)
    refine hCard.trans (H.trans ?_)
    calc
      _ ≤ ((depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε))*dyScale i^(k:ℝ)*(δ^(-ζ)*U.card):=mul_le_mul_of_nonneg_left hQDen (mul_nonneg hNN (Real.rpow_nonneg (dyScale_pos i).le _))
      _=((depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε)*δ^(-ζ))*dyScale i^(k:ℝ)*U.card:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUconst (Real.rpow_nonneg (dyScale_pos i).le _)) (Nat.cast_nonneg _)
  have hLow:∀i ≤ n,(k:ℝ)*(i:ℝ)-eU*(n:ℝ) ≤ cubeBranchLog B U i:=by
    intro i hi
    have H:=cubeBranchLog_frostman hB hUg hU (Real.rpow_pos_of_pos hδ _) hUF i hi
    rw [Real.log_rpow hδ,show Real.log δ=-(macroLog B)*(n:ℝ) from baseScale_log B n,show (-eU)*(-(macroLog B)*(n:ℝ))=eU*(n:ℝ)*macroLog B by ring,mul_div_cancel_right₀ _ (macroLog_pos hB).ne'] at H
    exact H
  have hBox:∀p∈P,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  obtain ⟨M',hM',hMM',T,hT,hTd,hTsp,hCount⟩:=actual_depth_shading_coarsen hN P hP hBox M hM S s ((dyScale j)^(-ε))
    (Real.rpow_nonneg (dyScale_pos j).le _) hS hDir hSp
  have hMle:(M:ℝ) ≤ Kd*M':=hMM'.trans (mul_le_mul_of_nonneg_right (hKbound _) (Nat.cast_nonneg _))
  have hTconst:((depthFiberBound (k*m) j N:ℝ)^2)*(dyScale j)^(-ε) ≤ δ^(-eU):=by
    calc
      _ ≤ Kd^2*((dyScale B)^(-ε)*δ^(-ε)):=mul_le_mul (pow_le_pow_left₀ (by positivity) (hKbound _) 2) (macro_depth_negPower hB hε.le) (Real.rpow_nonneg (dyScale_pos j).le _) (by positivity)
      _=Cd*δ^(-ε):=by unfold Cd;ring
      _ ≤ δ^(-(ε+(eU-ε))):=baseScale_mul_negPower_le hB2
      _=_:=by congr 1;ring
  have HG:=Hgain n hJ0 U hUg hU hUHalf hLow M' hM' T (fun p hp=>hT p (hUQ hp)) (fun p hp=>hTd p (hUQ hp))
    (fun p hp=>directionGridSpread_mono_constant hTconst (hTsp p (hUQ hp)))
  have hFmono:(affineGridFamily N U T).card ≤ (affineGridFamily N Q T).card:=Finset.card_le_card (affineGridFamily_mono hUQ (fun _ _=>Finset.Subset.rfl))
  have hGF:δ^(η-(k:ℝ)-rU)*(M':ℝ) ≤ Kf*(affineGridFamily j P S).card:=HG.trans (show _ ≤ _ by unfold Kf;exact_mod_cast hFmono.trans hCount)
  have hDepth:dyScale j^(η-(k:ℝ)-r) ≤ Kδ*δ^(η-(k:ℝ)-r):=by
    have H:=macro_depth_negPower (j:=j) hB hq
    simpa only [show -((k:ℝ)-η+r)=η-(k:ℝ)-r by ring,Kδ,δ,n] using H
  have hMain:dyScale j^(η-r-(k:ℝ))*(M:ℝ) ≤ (affineGridFamily j P S).card:=by
    apply (le_of_mul_le_mul_left ?_ hKf)
    calc
      _ ≤ Kf*((Kδ*δ^(η-(k:ℝ)-r))*(Kd*M')):=by
        rw [show η-r-(k:ℝ)=η-(k:ℝ)-r by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hDepth hMle (Nat.cast_nonneg _) (mul_nonneg hKδ (Real.rpow_nonneg hδ.le _))) hKf.le
      _=(Kf*Kδ*Kd)*δ^(η-(k:ℝ)-r)*(M':ℝ):=by ring
      _ ≤ δ^(-(rU-r))*δ^(η-(k:ℝ)-r)*(M':ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB3 (Real.rpow_nonneg hδ.le _)) (Nat.cast_nonneg _)
      _=δ^(η-(k:ℝ)-rU)*(M':ℝ):=by rw [←Real.rpow_add hδ];congr 2;ring
      _ ≤ _:=hGF
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [hρ])) (Nat.cast_nonneg _)).trans hMain

/-- Actual self-improvement for the original minus-chart critical
predicate, using only the actual prior critical exponent. -/
theorem actual_critical_selfImprovement (k m:ℕ)(hk:0 < k)(hm:0 < m){s:ℝ}(hs:0 < s)(hs1:s ≤ 1):
    ∀η:ℝ,0 < η→η ≤ (k:ℝ)→CriticalFurst 1 k m s η→∃η':ℝ,0 ≤ η'∧η' < η∧CriticalFurst 1 k m s η':=by
  intro η hη hηk H
  have hCrit:=CriticalFurst_positive (B:=1) (by norm_num) H
  have hKT0:=critical_to_KT (B:=1) (by norm_num) hk hm H
  have hKT:=KTFurst_positive (B:=1) (by norm_num) hKT0
  obtain ⟨η',hη'0,hη',H'⟩:=actual_positive_critical_improvement hk hm hs hs1 hη hηk hCrit hKT
  exact ⟨η',hη'0,hη',PositiveCriticalFurst_to_actual (B:=1) (by norm_num) H'⟩
end
end R339.CSWZ
