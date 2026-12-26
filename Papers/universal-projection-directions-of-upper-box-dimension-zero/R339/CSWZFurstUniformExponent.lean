import R339.CSWZFurstStickyComplete
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma regularGridSupport_perturb_exponent {d j:ℕ}{P:Finset (Param d)}{t t' C a:ℝ}
    (ht:0 ≤ t)(ht':0 ≤ t')(ha:0 ≤ a)(hClose:|t-t'| ≤ a)(hC:0 ≤ C)
    (H:RegularGridSupport j P t C):
    RegularGridSupport j P t' (C*(dyScale j)^(-a)):=by
  let δ:=dyScale j
  have hδ:=dyScale_pos j
  have hδ1:=dyScale_le_one j
  have hDa:1 ≤ δ^(-a):=by simpa [δ] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr ha)
  have hTa:t' ≤ t+a:=by linarith only [(abs_le.mp hClose).1]
  have hT'a:t ≤ t'+a:=by linarith only [(abs_le.mp hClose).2]
  refine ⟨H.1,H.2.1,H.2.2.1,?_,?_⟩
  · change δ^(-t') ≤ C*δ^(-a)*(P.card:ℝ)
    have hPow:δ^(-t') ≤ δ^(-t)*δ^(-a):=by
      rw [←Real.rpow_add hδ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hTa])
    exact hPow.trans ((mul_le_mul_of_nonneg_right H.2.2.2.1 (Real.rpow_nonneg hδ.le _)).trans_eq (by ring))
  · intro x r R hr hR
    have hr0:0 < r:=hδ.trans_le hr
    have hR0:0 < R:=hr0.trans_le hR
    have hRatio:1 ≤ R/r:=(one_le_div hr0).mpr hR
    by_cases hr1:r ≤ 1
    · let T:=min R 1
      have hTr:r ≤ T:=le_min hR hr1
      have hT1:T ≤ 1:=min_le_right _ _
      have hT0:0 < T:=hr0.trans_le hTr
      have hRatio1:1 ≤ T/r:=(one_le_div hr0).mpr hTr
      have hRatio2:T/r ≤ δ⁻¹:=by
        have H1:T/r ≤ 1/r:=div_le_div_of_nonneg_right hT1 hr0.le
        exact H1.trans (by rw [one_div];exact inv_anti₀ hδ hr)
      have hU:(projectionCoverCount r (closedPart P x R):ℝ) ≤ C*(T/r)^t:=by
        by_cases H':R ≤ 1
        · simpa [T,min_eq_left H'] using H.2.2.2.2 x r R hr hR
        · have hS:closedPart P x R⊆P:=fun p hp=>(closedPart_mem.mp hp).1
          rw [show T=1 from min_eq_right (le_of_lt (lt_of_not_ge H'))]
          have HH:=H.2.2.2.2 0 r 1 hr hr1
          rw [unit_closedPart_eq H.2.2.1] at HH
          exact (by exact_mod_cast coverCount_mono r hS : (projectionCoverCount r (closedPart P x R):ℝ) ≤ projectionCoverCount r P).trans HH
      have hPwr:(T/r)^t ≤ (R/r)^t'*δ^(-a):=by
        calc
          _ ≤ (T/r)^(t'+a):=Real.rpow_le_rpow_of_exponent_le hRatio1 hT'a
          _=(T/r)^t'*(T/r)^a:=Real.rpow_add (div_pos hT0 hr0) _ _
          _ ≤ (R/r)^t'*(δ⁻¹)^a:=mul_le_mul (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (min_le_left _ _) hr0.le) ht')
            (Real.rpow_le_rpow (by positivity) hRatio2 ha) (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
          _=_:=by rw [Real.inv_rpow hδ.le,Real.rpow_neg hδ.le]
      exact hU.trans ((mul_le_mul_of_nonneg_left hPwr hC).trans_eq (by ring))
    · have hrL:1 ≤ r:=le_of_lt (lt_of_not_ge hr1)
      have hAll:P=closedPart P 0 r:=by
        apply Finset.Subset.antisymm
        · intro p hp
          have H':p∈closedPart P 0 1:=by rw [unit_closedPart_eq H.2.2.1];exact hp
          exact closedPart_mem.mpr ⟨hp,(closedPart_mem.mp H').2.trans hrL⟩
        · exact fun p hp=>(closedPart_mem.mp hp).1
      have hU:=H.2.2.2.2 0 r r hr le_rfl
      rw [←hAll,div_self hr0.ne',Real.one_rpow,mul_one] at hU
      have hS:closedPart P x R⊆P:=fun p hp=>(closedPart_mem.mp hp).1
      have hBound:(projectionCoverCount r (closedPart P x R):ℝ) ≤ C:=
        (by exact_mod_cast coverCount_mono r hS : (projectionCoverCount r (closedPart P x R):ℝ) ≤ projectionCoverCount r P).trans hU
      exact hBound.trans ((le_mul_of_one_le_right hC hDa).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hRatio ht')))

/-- Uniform version of the sticky theorem over a compact interval
of dimensions, obtained by actual exponent perturbation and a
finite compact subcover, as needed in CSWZ II Lemma 3.7. -/
theorem actual_regular_furst_uniform_exponent {k m:ℕ}(hk:0 < k)(hm:0 < m)(D γ η:ℝ)
    (hD:0 ≤ D)(hγ:0 < γ)(hγ1:γ ≤ 1)(hη:0 < η):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀t∈Icc (0:ℝ) D,∀j ≥ J,∀P:Finset (Param (k+m)),
      RegularGridSupport j P t ((dyScale j)^(-ε))→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
        (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m))→
        (∀p∈P,directionGridSpread j (S p) γ ((dyScale j)^(-ε)))→
      (dyScale j)^(η-min t k)*(M:ℝ) ≤ (affineGridFamily j P S).card:=by
  let I:=Icc (0:ℝ) D
  have hLocal:=fun t:I=>actual_sticky_regular_furst hk hm t.1 γ (η/2) t.2.1 hγ hγ1 (by positivity)
  choose ε hε J hLocal using hLocal
  let r:=fun t:I=>min (ε t/4) (η/4)
  have hr:∀t,0 < r t:=fun t=>lt_min (div_pos (hε t) (by norm_num)) (div_pos hη (by norm_num))
  have hCover:I⊆⋃t:I,Metric.ball t.1 (r t):=by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,by rw [Metric.mem_ball,dist_self];exact hr _⟩
  obtain ⟨T,hT⟩:=isCompact_Icc.elim_finite_subcover (fun t:I=>Metric.ball t.1 (r t)) (fun _=>isOpen_ball) hCover
  have hTn:T.Nonempty:=by
    obtain ⟨t,ht,_⟩:=Set.mem_iUnion₂.mp (hT (show (0:ℝ)∈I from ⟨le_rfl,hD⟩))
    exact ⟨t,ht⟩
  let e:=T.inf' hTn (fun t=>ε t/4)
  let j0:=T.sup J
  have he:0 < e:=by
    obtain ⟨t,ht,he⟩:=Finset.exists_min_image T (fun t=>ε t/4) hTn
    have H:e=ε t/4:=le_antisymm (Finset.inf'_le _ ht) (Finset.le_inf' _ _ he)
    rw [H];exact div_pos (hε t) (by norm_num)
  refine ⟨e,he,j0,?_⟩
  intro t ht j hj P hReg M hM S hS hDir hSp
  obtain ⟨t',ht',hNear⟩:=Set.mem_iUnion₂.mp (hT ht)
  have hClose:|t-(t':ℝ)| ≤ r t':=by exact le_of_lt (by simpa [Real.dist_eq] using hNear)
  have he' :e+r t' ≤ ε t':=by
    have H:e ≤ ε t'/4:=Finset.inf'_le _ ht'
    have HH:r t' ≤ ε t'/4:=min_le_left _ _
    linarith only [H,HH,hε t']
  have hReg':RegularGridSupport j P (t':ℝ) ((dyScale j)^(-ε t')):=by
    apply regularGridSupport_mono _ (regularGridSupport_perturb_exponent ht.1 t'.2.1 (hr t').le hClose (Real.rpow_nonneg (dyScale_pos j).le _) hReg)
    rw [←Real.rpow_add (dyScale_pos j)]
    exact Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [he'])
  have hSp':∀p∈P,directionGridSpread j (S p) γ ((dyScale j)^(-ε t')):=by
    intro p hp
    apply directionGridSpread_mono_constant _ (hSp p hp)
    exact Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [he',hr t'])
  have hJe:J t' ≤ j:=(Finset.le_sup (f:=J) ht').trans hj
  have HG:=hLocal t' j hJe P hReg' M hM S hS hDir hSp'
  have hMin : min t (k:ℝ) ≤ min (t':ℝ) (k:ℝ)+η/4:=by
    by_cases hk':(t':ℝ) ≤ (k:ℝ)
    · rw [min_eq_left hk']
      linarith only [(abs_le.mp hClose).2,min_le_left t (k:ℝ),show r t' ≤ η/4 from min_le_right _ _]
    · rw [min_eq_right (le_of_not_ge hk')]
      linarith only [min_le_right t (k:ℝ),hη]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [hMin,hη])) (Nat.cast_nonneg _)).trans HG

end
end R339.CSWZ
