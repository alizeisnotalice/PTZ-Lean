import R339.EndpointDigitLaw
namespace R339.Actual
open R339.CSWZ MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Exactly the constants in public v2 §3. The depth rounding below
may use one extra level on exact dyadic multiples, which fits these
printed allowances. -/
def endpointOffset (D:ℕ):ℕ:=⌈Real.log (2*Real.sqrt (D:ℝ))/Real.log 2⌉₊
def endpointDepth (D B i:ℕ):ℕ:=(i+endpointOffset D)/B+1
def endpointK (B M:ℕ):ℕ:=M*(B+1)
def endpointH (D B M:ℕ):ℕ:=B*(M+3)+endpointOffset D+3
def endpointC (D:ℕ):ℝ:=(-Real.log (1-((2:ℝ)^D)⁻¹))/Real.log 2
def endpointGeomBeta (D B M:ℕ):ℝ:=(baseInv (2^B))^M/(32*Real.sqrt (D:ℝ))
def endpointBeta (D B M:ℕ):ℝ:=
  min (endpointGeomBeta D B M) (min (endpointC D/(endpointK B M:ℝ)) (1/2))
def endpointConst (D B M:ℕ):ℝ:=(2:ℝ)^((endpointBeta D B M)*(endpointH D B M:ℝ))

lemma endpoint_offset_bounds {D:ℕ}(hD:0 < D):
    2*Real.sqrt (D:ℝ) ≤ (2:ℝ)^(endpointOffset D) ∧
    (2:ℝ)^(endpointOffset D) ≤ 4*Real.sqrt (D:ℝ):=by
  let s:=Real.sqrt (D:ℝ)
  let z:=Real.log (2*s)/Real.log 2
  have hD1:1 ≤ (D:ℝ):=by exact_mod_cast (show 1 ≤ D by omega)
  have hs:1 ≤ s:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD1
  have hs0:0 < s:=by linarith only [hs]
  have hz:0 ≤ z:=div_nonneg (Real.log_nonneg (by linarith only [hs])) (Real.log_pos (by norm_num)).le
  have hLo:z ≤ (endpointOffset D:ℝ):=Nat.le_ceil _
  have hHi:(endpointOffset D:ℝ) < z+1:=Nat.ceil_lt_add_one hz
  have hPow:(2:ℝ)^z=2*s:=by
    rw [Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
    unfold z
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num:1 < (2:ℝ))).ne',Real.exp_log (by positivity:0 < 2*s)]
  constructor
  · rw [←Real.rpow_natCast,←hPow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLo
  · rw [←Real.rpow_natCast]
    calc
      _ ≤ (2:ℝ)^(z+1):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hHi.le
      _=_:=by rw [Real.rpow_add (by norm_num:0 < (2:ℝ)),hPow,Real.rpow_one];ring

lemma endpoint_offset_inside {D B:ℕ}(hD:0 < D)(hB:0 < B)(i:ℕ):
    Real.sqrt (D:ℝ)*(baseInv (2^B))^(endpointDepth D B i) < dyScale i:=by
  let g:=endpointOffset D
  have hG:= (endpoint_offset_bounds hD).1
  have hg:Real.sqrt (D:ℝ)*dyScale g ≤ 1/2:=by
    unfold dyScale
    rw [inv_pow,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hG]
  have hNat:i+g ≤ B*endpointDepth D B i:=by
    unfold endpointDepth g
    have H:=Nat.mod_lt (i+endpointOffset D) hB
    have H2:=Nat.mod_add_div (i+endpointOffset D) B
    rw [Nat.mul_add,mul_one]
    omega
  have H:dyScale (B*endpointDepth D B i) ≤ dyScale (i+g):=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hNat
  rw [←dyScale_eq_base]
  refine (mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)).trans_lt ?_
  have hδ:0 < dyScale i:=pow_pos (by norm_num) _
  calc
    _=dyScale i*(Real.sqrt (D:ℝ)*dyScale g):=by unfold dyScale;rw [pow_add];ring
    _ ≤ dyScale i*(1/2):=mul_le_mul_of_nonneg_left hg hδ.le
    _ < _:=mul_lt_of_lt_one_right hδ (by norm_num)

lemma endpoint_beta_pos {D B M:ℕ}(hD:0 < D)(hM:0 < M):0 < endpointBeta D B M:=by
  have hL:1 < (2:ℝ)^D:=one_lt_pow₀ (by norm_num) hD.ne'
  have hp:0 < 1-((2:ℝ)^D)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hp1:1-((2:ℝ)^D)⁻¹ < 1:=sub_lt_self _ (by positivity)
  have hC:0 < endpointC D:=div_pos (neg_pos.mpr (Real.log_neg hp hp1)) (Real.log_pos (by norm_num))
  unfold endpointBeta endpointGeomBeta
  exact lt_min (div_pos (pow_pos (by unfold baseInv;positivity) _) (by positivity))
    (lt_min (div_pos hC (by unfold endpointK;positivity)) (by norm_num))

lemma endpoint_beta_child {D B M i n:ℕ}(hD:0 < D)(hB:0 < B)(hn:0 < n)
    (ha:n ≤ endpointDepth D B i+M):
    endpointBeta D B M*dyScale i ≤ ((2^B:ℕ):ℝ)*(baseInv (2^B))^n/8:=by
  let g:=endpointOffset D
  let b:=2^B
  let s:=Real.sqrt (D:ℝ)
  have hs:0 < s:=Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hb:0 < (b:ℝ):=by unfold b;positivity
  have hG:(2:ℝ)^g ≤ 4*s:=(endpoint_offset_bounds hD).2
  have hg:(4*s)⁻¹ ≤ dyScale g:=by
    unfold dyScale
    rw [inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hG
  have hN:B*(n-1) ≤ i+g+B*M:=by
    have H0:n ≤ (i+g)/B+1+M:=ha
    have h0:n-1 ≤ (i+g)/B+M:=by omega
    have H:=Nat.mul_le_mul_left B h0
    rw [Nat.mul_add] at H
    have H2:=Nat.div_mul_le_self (i+g) B
    rw [mul_comm] at H2
    omega
  have hS:dyScale (i+g+B*M) ≤ dyScale (B*(n-1)):=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
  have hSide:dyScale (B*(n-1))=(b:ℝ)*(baseInv b)^n:=by
    rw [dyScale_eq_base]
    change (baseInv b)^(n-1)=(b:ℝ)*(baseInv b)^n
    have hnEq:n-1+1=n:=Nat.sub_add_cancel (by omega)
    conv_rhs=>rw [←hnEq,pow_succ]
    unfold baseInv
    field_simp [hb.ne'] <;> ring
  have hβ:endpointBeta D B M ≤ endpointGeomBeta D B M:=min_le_left _ _
  calc
    _ ≤ endpointGeomBeta D B M*dyScale i:=mul_le_mul_of_nonneg_right hβ (by unfold dyScale;positivity)
    _=(dyScale i*(baseInv b)^M)*(4*s)⁻¹/8:=by unfold endpointGeomBeta s b;field_simp [hs.ne'];ring
    _ ≤ (dyScale i*(baseInv b)^M)*dyScale g/8:=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by unfold dyScale baseInv;positivity)) (by norm_num)
    _=dyScale (i+g+B*M)/8:=by
      rw [←dyScale_eq_base B M]
      unfold dyScale
      rw [pow_add,pow_add]
      ring
    _ ≤ dyScale (B*(n-1))/8:=div_le_div_of_nonneg_right hS (by norm_num)
    _=_:=by rw [hSide]

/-- Printed K=M(B+1) is sufficient for every charged actual level,
using exact integer scale counts. -/
lemma endpoint_depth_fiber_count (D B M n:ℕ)(hB:0 < B)(hn:0 < n)
    (S:Finset ℕ)(h:∀i∈S,endpointDepth D B i < n ∧ n ≤ endpointDepth D B i+M):
    S.card ≤ endpointK B M:=by
  let g:=endpointOffset D
  have hInj:Function.Injective (fun i:ℕ=>i+g):=fun x y h=>Nat.add_right_cancel h
  have hsub:S.image (fun i=>i+g)⊆Finset.Ico (B*(n-(M+1))) (B*(n-1)):=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    have H:=h i hi
    unfold endpointDepth at H
    change (i+g)/B+1 < n ∧ n ≤ (i+g)/B+1+M at H
    simp only [Finset.mem_Ico]
    have H1n:n-(M+1) ≤ (i+g)/B:=Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_assoc,Nat.add_comm 1 M] using H.2)
    have H1:=Nat.mul_le_mul_left B H1n
    have H2:=Nat.div_mul_le_self (i+g) B
    rw [mul_comm] at H2
    have H3:B*((i+g)/B+1) ≤ B*(n-1):=Nat.mul_le_mul_left B (by simpa only [Nat.pred_eq_sub_one] using Nat.le_pred_of_lt H.1)
    have H4:=Nat.mod_lt (i+g) hB
    have H5:=Nat.mod_add_div (i+g) B
    rw [Nat.mul_add,mul_one] at H3
    exact ⟨H1.trans H2,by omega⟩
  have H:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hInj,Nat.card_Ico,←Nat.mul_sub_left_distrib] at H
  exact H.trans ((Nat.mul_le_mul_left B (show n-1-(n-(M+1)) ≤ M by omega)).trans (by unfold endpointK;rw [Nat.mul_comm B M];exact Nat.mul_le_mul_left M (Nat.le_succ B)))

/-- At any dyadic depth j (not just base-block depths), the late
radii have no more than the printed H. -/
lemma endpoint_depth_late_count (D B M j:ℕ)(hB:0 < B):
    ((Finset.range (j+1)).filter (fun i=>j/B-M < endpointDepth D B i)).card ≤ endpointH D B M:=by
  let N:=j/B
  let g:=endpointOffset D
  let S:=(Finset.range (j+1)).filter (fun i=>N-M < endpointDepth D B i)
  have hInj:Function.Injective (fun i:ℕ=>i+g):=fun x y h=>Nat.add_right_cancel h
  have hsub:S.image (fun i=>i+g)⊆Finset.Icc (B*(N-M)) (j+g):=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hiJ,hiD⟩:=Finset.mem_filter.mp hi
    have hiJ':i ≤ j:=by have H:=Finset.mem_range.mp hiJ;omega
    change N-M < (i+g)/B+1 at hiD
    have H1:=Nat.mul_le_mul_left B (show N-M ≤ (i+g)/B by omega)
    have H2:=Nat.div_mul_le_self (i+g) B
    rw [mul_comm] at H2
    exact Finset.mem_Icc.mpr ⟨H1.trans H2,by omega⟩
  have H:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hInj,Nat.card_Icc] at H
  have hj:j < B*N+B:=by
    change j < B*(j/B)+B
    have H1:=Nat.mod_add_div j B
    have H2:=Nat.mod_lt j hB
    omega
  have hD:B*N ≤ B*(N-M)+B*M:=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left B (by omega)
  change S.card ≤ _
  refine H.trans ?_
  unfold endpointH
  rw [Nat.mul_add]
  omega

/-- Arbitrary active sequence satisfying the literal finite block
condition: the next active level after an early depth is at most M
levels later, with no imposed spacing recurrence. -/
lemma endpoint_nextActive_le (n:ℕ→ℕ)(hn:StrictMono n){N M h:ℕ}(hh:h+M ≤ N)
    (hGap:∀a:ℕ,a+M ≤ N→∃i:ℕ,a < n i ∧ n i ≤ a+M):
    n (prefixCount n hn h) ≤ h+M:=by
  obtain ⟨i,hi,hi'⟩:=hGap h hh
  have HA:prefixCount n hn h ≤ i:=by
    by_contra! hc
    exact hi.not_le (prefixCount_inside n hn h i hc)
  exact (hn.monotone HA).trans hi'

end
end R339.Actual
