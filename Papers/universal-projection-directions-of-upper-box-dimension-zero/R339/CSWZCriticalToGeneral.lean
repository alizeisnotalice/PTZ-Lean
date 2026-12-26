import R339.CSWZCriticalToKT
import R339.CSWZFrostmanSample
import R339.CSWZFurstRestrict
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

lemma katzTao_mono_exponent {d J:ℕ}{P:Finset (Param d)}{t k C C':ℝ}
    (hC:0≤C)(hCC:C≤C')(ht:t≤k)
    (hP:LiteralGridKatzTao (dyScale J) t C J P):
    LiteralGridKatzTao (dyScale J) k C' J P:=by
  intro i hi u
  have hScale:1≤dyScale i/dyScale J:=(le_div_iff₀ (dyScale_pos J)).mpr (by simpa using dyScale_le i J hi)
  exact (hP i hi u).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hScale ht) hC).trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (by positivity) _)))

/-- Actual subcritical general Frostman estimate follows from the
critical exponent zero bound, via finite random thinning and
the actual affine incidence count, not a discrete substitute. -/
theorem literalAffine_of_critical_zero {B k m:ℕ}(hB:0<B)(hk:0<k)(hm:0 < m)
    (hCrit:∀s:ℝ,0<s→s≤1→CriticalFurst B k m s 0):
    LiteralAffineFurstenbergInput B k m:=by
  intro s t η hs hs1 ht htk hη
  obtain ⟨ε0,J0,he0,hKT⟩:=critical_to_KT hB hk hm (hCrit s hs hs1) (η/2) (by linarith)
  let ε:=min (ε0/4) (min (η/8) (t/4))
  have he:0<ε:=lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hE:2*ε≤ε0:=by linarith [min_le_left (ε0/4) (min (η/8) (t/4))]
  have hEt:2*ε<t:=by have H:ε≤t/4:=(min_le_right _ _).trans (min_le_right _ _);linarith
  have hEη:3*ε≤η/2:=by have H:ε≤η/8:=(min_le_right _ _).trans (min_le_left _ _);linarith
  obtain ⟨J1,hSample⟩:=sample_frostman_to_KT (k+m) ht (show 0<2*ε by linarith) hEt
  let K:ℝ:=max ((5:ℝ)^(k+m)) (32*(5:ℝ)^k)
  have hK:0<K:=lt_of_lt_of_le (by positivity:0<(5:ℝ)^(k+m)) (le_max_left _ _)
  have hKD:(5:ℝ)^(k+m)≤K:=le_max_left _ _
  have hKk:32*(5:ℝ)^k≤K:=le_max_right _ _
  have hSmall:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<K⁻¹:=(baseScale_positive_power_tendsto hB he).eventually (gt_mem_nhds (inv_pos.mpr hK))
  obtain ⟨J2,hJ2⟩:=eventually_atTop.mp hSmall
  refine ⟨ε,max (max J0 J1) (max J2 1),he,?_⟩
  intro N hN F hF hCube P hP hPC hPg hPF M hM S hS
  let δ:=baseScale B N
  have hδ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB (by omega))
  have hδE:0<δ^ε:=Real.rpow_pos_of_pos hδ _
  have hSmallK:K*δ^ε<1:=by
    have H:=hJ2 N (by omega:J2≤N)
    change δ^ε<K⁻¹ at H
    rwa [←one_div,lt_div_iff₀ hK,mul_comm] at H
  have hSmallD:(5:ℝ)^(k+m)*δ^ε≤1:=(mul_le_mul_of_nonneg_right hKD hδE.le).trans hSmallK.le
  have hSmallk:32*(5:ℝ)^k*δ^ε≤1:=(mul_le_mul_of_nonneg_right hKk hδE.le).trans hSmallK.le
  have hBudget:(5:ℝ)^(k+m)*δ^(-ε)≤δ^(-(2*ε)):=by
    have H:(5:ℝ)^(k+m)≤δ^(-ε):=by rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ hδE];exact hSmallD
    refine (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hδ.le _)).trans_eq ?_
    rw [←Real.rpow_add hδ,show -ε + -ε = -(2*ε) by ring]
  obtain ⟨u,hQ⟩:=unit_part_frostman hP hPg hPC (Real.rpow_nonneg hδ.le _) hPF
  let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  obtain ⟨hQN,hQh,hQg,hQF⟩:=hQ
  have hQU:∀q∈Q,q∈unitCube (k+m):=fun q hq i=>⟨(hQh q hq i).1,(hQh q hq i).2.le⟩
  have hJ1:J1≤B*N:=(show J1≤N by omega).trans (Nat.le_mul_of_pos_left N hB)
  obtain ⟨A,hAQ,hALow,hAN,hAKT⟩:=hSample (B*N) hJ1 Q hQN hQg hQU (literalFrostman_mono hBudget hQF)
  have hAKT':LiteralGridKatzTao δ (k:ℝ) (δ^(-ε0)) (B*N) A:=katzTao_mono_exponent
    (Real.rpow_nonneg hδ.le _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) htk hAKT
  have hAP:∀a∈A,a+unitOrigin u∈P:=by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hAQ ha)
    simpa using (Finset.mem_filter.mp hp).1
  let S':=fun a=>S (a+unitOrigin u)
  have hS':∀a∈A,S' a⊆F∧(S' a).card=M∧LiteralSpread B N (S' a) s (δ^(-ε0)):=by
    intro a ha
    obtain ⟨h1,h2,h3⟩:=hS (a+unitOrigin u) (hAP a ha)
    refine ⟨h1,h2,?_⟩
    intro T hT l hSing
    have hB:δ^(-ε)≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    exact (h3 T hT l hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
  have hLower:=hKT N (by omega) F hF hCube A hAN (fun a ha=>hQh a (hAQ ha)) (gridPoint_subset hQg hAQ) hAKT' M hM S' hS'
  have hUpper:((affineCellCount (B:=B) (N:=N) F A S').card:ℝ)≤(5:ℝ)^k*((affineCellCount (B:=B) (N:=N) F P S).card:ℝ):=by exact_mod_cast affine_count_restrict_shift F P A u hAP S
  have hAbsorb:32*(5:ℝ)^k*δ^(η/2-2*ε)≤1:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity)).trans hSmallk
  have hFinal:(5:ℝ)^k*(δ^(η-t)*(M:ℝ))≤δ^(0+η/2)*(A.card:ℝ)*(M:ℝ):=by
    calc
      _=(32*(5:ℝ)^k*δ^(η/2-2*ε))*(δ^(η/2)*(δ^(2*ε-t)/32)*(M:ℝ)):=by
        have H:δ^(η/2-2*ε)*δ^(η/2)*δ^(2*ε-t)=δ^(η-t):=by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
        calc
          _=(5:ℝ)^k*(δ^(η/2-2*ε)*δ^(η/2)*δ^(2*ε-t))*(M:ℝ):=by rw [H];ring
          _=_:=by ring
      _≤δ^(η/2)*(δ^(2*ε-t)/32)*(M:ℝ):=mul_le_of_le_one_left (by positivity) hAbsorb
      _≤_:=by rw [zero_add];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hALow (Real.rpow_nonneg hδ.le _)) (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left (hFinal.trans (hLower.trans hUpper)) (by positivity:0<(5:ℝ)^k)
end
end R339.CSWZ
