import R339.CSWZUniformNonsticky
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual uniform critical-reference gain. A high terminal cardinality
is handled directly by the verified high branch gain; otherwise the
reference is near-linear (true sticky theorem) or has a quantitatively
nonsticky intermediate scale. No artificial terminal size cap is needed. -/
theorem actual_uniform_critical_gain_allB {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)
    (hCrit:PositiveCriticalFurst 1 k m s η)(hKT:PositiveKTFurst 1 k m s η):
    ∃e r:ℝ,0 < e∧0 < r∧r < η∧∀B:ℕ,0 < B→∃J:ℕ,∀j≥J,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
      (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
      (∀i ≤ j,(k:ℝ)*(i:ℝ)-e*(j:ℝ) ≤ cubeBranchLog B U i)→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
        (∀p∈U,(S p).card=M)→(∀p∈U,∀g∈S p,StrictGridDirection (B*j) g)→
        (∀p∈U,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-e)))→
      (baseScale B j)^(η-(k:ℝ)-r)*(M:ℝ) ≤ (affineGridFamily (B*j) U S).card:=by
  let D:ℝ:=((k+m:ℕ):ℝ)
  have hkD:(k:ℝ) < D:=by unfold D;exact_mod_cast Nat.lt_add_of_pos_right hm
  obtain ⟨eR,heR,JR,Hreg⟩:=actual_regular_furst_uniform_exponent hk hm D s (η/2) (by unfold D;positivity) hs hs1 (by positivity)
  let ξ:=eR/8
  have hξ:0 < ξ:=by unfold ξ;positivity
  obtain ⟨μ,eN,ω,hμ,hμη,heN,hω,Hns⟩:=actual_uniform_nonsticky_gain hk hm hs hs1 hη hξ hCrit hKT
  let t:=min ((k:ℝ)+ω) D
  have ht:(k:ℝ) < t:=lt_min (by linarith only [hω]) hkD
  have htD:t ≤ D:=min_le_right _ _
  obtain ⟨eH,rH,heH,hrH,Hhigh⟩:=actual_uniform_high_gain_allB hk hm hs hs1 hη ht htD hKT
  let r:=min (η/2) (min μ rH)
  have hr:0 < r:=lt_min (by positivity) (lt_min hμ hrH)
  have hrη:r ≤ η/2:=min_le_left _ _
  have hrN:r ≤ μ:=(min_le_right _ _).trans (min_le_left _ _)
  have hrH':r ≤ rH:=(min_le_right _ _).trans (min_le_right _ _)
  let e:=min ξ (min eN eH)
  have he:0 < e:=lt_min hξ (lt_min heN heH)
  have heξ:e ≤ ξ:=min_le_left _ _
  have heN':e ≤ eN:=(min_le_right _ _).trans (min_le_left _ _)
  have heH':e ≤ eH:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e,r,he,hr,by linarith only [hrη,hη],?_⟩
  intro B hB
  obtain ⟨JN,Hn⟩:=Hns B hB
  obtain ⟨JH,Hh⟩:=Hhigh B hB
  let K:ℝ:=(5:ℝ)^(2*(k+m))*((2:ℝ)^B)^(2*(k:ℝ))*(2:ℝ)^(k:ℝ)
  have hK:0 ≤ K:=by unfold K;positivity
  have hEventually:∀ᶠ j:ℕ in atTop,JR ≤ j∧JN ≤ j∧JH ≤ j∧K ≤ (baseScale B j)^(-(eR-2*ξ)):=by
    filter_upwards [eventually_ge_atTop JR,eventually_ge_atTop JN,eventually_ge_atTop JH,
      baseScale_fixed_budget (a:=eR-2*ξ) hB hK (by unfold ξ;linarith only [heR])] with j h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hEventually
  refine ⟨J,?_⟩
  intro j hj U hUg hU hHalf hLow M hM S hS hDir hSp
  let δ:=baseScale B j
  have hδ:=baseScale_pos B j
  have hδ1:δ ≤ 1:=dyScale_le_one _
  have hUn:=cubeUniform_nonempty hU
  have hJR:JR ≤ B*j:=(hJ j hj).1.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  obtain ⟨_,hJN,hJH,hBudget⟩:=hJ j hj
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have hLowN:∀i ≤ j,(k:ℝ)*(i:ℝ)-eN*(j:ℝ) ≤ cubeBranchLog B U i:=fun i hi=>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right heN' (Nat.cast_nonneg _)) _).trans (hLow i hi)
  have hLowH:∀i ≤ j,(k:ℝ)*(i:ℝ)-eH*(j:ℝ) ≤ cubeBranchLog B U i:=fun i hi=>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right heH' (Nat.cast_nonneg _)) _).trans (hLow i hi)
  by_cases hHigh:((k:ℝ)+ω)*(j:ℝ) ≤ cubeBranchLog B U j
  · have hSize:(t-eH)*(j:ℝ) ≤ cubeBranchLog B U j:=by
      have H:=mul_le_mul_of_nonneg_right (min_le_left ((k:ℝ)+ω) D) (Nat.cast_nonneg (α:=ℝ) j)
      linarith only [H,hHigh,mul_nonneg heH.le (Nat.cast_nonneg (α:=ℝ) j)]
    have HH:=Hh j hJH U hUg hU hHalf hLowH hSize
    have hDens:(U.card:ℝ) ≤ δ^(-eH)*U.card:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (baseScale_negPower_one_le B j heH.le) (Nat.cast_nonneg (α:=ℝ) U.card)
    have HG:=HH U hUn Finset.Subset.rfl hDens M hM S hS hDir
      (fun p hp=>directionGridSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [heH'])) (hSp p hp))
    rw [←show δ^(η-(k:ℝ)-rH)=Real.exp (macroLog B*(((k:ℝ)-η+rH)*(j:ℝ))) by rw [baseScale_macroExp];congr 1;ring] at HG
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hrH'])) (Nat.cast_nonneg _)).trans HG
  · by_cases hNear:∀i ≤ j,cubeBranchLog B U i ≤ (k:ℝ)*(i:ℝ)+ξ*(j:ℝ)
    · have hNear':∀i ≤ j,|cubeBranchLog B U i-(k:ℝ)*(i:ℝ)| ≤ ξ*(j:ℝ):=by
        intro i hi
        have H:=hLow i hi
        have H2:=mul_le_mul_of_nonneg_right heξ (Nat.cast_nonneg (α:=ℝ) j)
        exact abs_le.mpr ⟨by linarith only [H,H2],by linarith only [hNear i hi]⟩
      have hReg:=uniform_nearlinear_dense_regular hB hUg hU hBox Finset.Subset.rfl hUn
        (Nat.cast_nonneg (α:=ℝ) k) hξ.le (by norm_num:0 ≤ (1:ℝ)) (by simp) hNear'
      have hRegConst:max (1*δ^(-ξ)) (K*δ^(-2*ξ)) ≤ δ^(-eR):=by
        apply max_le
        · rw [one_mul]
          exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ξ;linarith only [heR])
        · calc
            _ ≤ δ^(-(eR-2*ξ))*δ^(-2*ξ):=mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg hδ.le _)
            _=_:=by rw [←Real.rpow_add hδ];congr 1;ring
      have hRegR:RegularGridSupport (B*j) U (k:ℝ) (δ^(-eR)):=regularGridSupport_mono hRegConst hReg
      have hRSp:∀p∈U,directionGridSpread (B*j) (S p) s (δ^(-eR)):=fun p hp=>
        directionGridSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ξ at heξ;linarith only [heξ,heR])) (hSp p hp)
      have HG:=Hreg (k:ℝ) ⟨Nat.cast_nonneg _,hkD.le⟩ (B*j) hJR U hRegR M hM S hS
        (fun p hp g hg=>strictGridDirection_unit (hDir p hp g hg)) hRSp
      rw [min_self] at HG
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hrη])) (Nat.cast_nonneg _)).trans HG
    · push_neg at hNear
      obtain ⟨n,hn,hEx⟩:=hNear
      have HG:=Hn j hJN U hUg hU hHalf hLowN (le_of_not_ge hHigh) ⟨n,hn,hEx.le⟩ M hM S hS hDir
        (fun p hp=>directionGridSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [heN'])) (hSp p hp))
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hrN])) (Nat.cast_nonneg _)).trans HG
end
end R339.CSWZ
