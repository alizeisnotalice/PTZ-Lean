import R339.EndpointDigitLaw
namespace R339.Actual
open R339.CSWZ MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Euclidean open-ball singularity with a unit Euclidean normal.
This includes every model hyperplane allowed in v2. -/
def endpointSingular {D:ℕ}(Θ:Set (Param D))(x:Param D)(r β:ℝ):Prop:=
  ∃v:Param D,∃u:ℝ,euclideanDist v 0=1 ∧
    ∀y∈Θ,euclideanDist y x<r→|scalarDot v y-u|≤β*r

def endpointSingularScales {D:ℕ}(Θ:Set (Param D))(x:Param D)(j:ℕ)(β:ℝ):Finset ℕ:=
  (Finset.range (j+1)).filter fun i=>endpointSingular Θ x (dyScale i) β

def endpointL1Norm {D:ℕ}(v:Param D):ℝ:=∑i,|v i|

lemma endpointL1_nonneg {D:ℕ}(v:Param D):0≤endpointL1Norm v:=Finset.sum_nonneg fun i _=>abs_nonneg _

lemma endpoint_unitL2_L1_ge_one {D:ℕ}(v:Param D)(hv:euclideanDist v 0=1):1≤endpointL1Norm v:=by
  have HH:∑i:Fin D,(v i)^2=1:=by
    have H:=Real.sq_sqrt (show 0≤∑i:Fin D,(v i-0)^2 from Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    change Real.sqrt (∑i:Fin D,(v i-(0:Param D) i)^2)=1 at hv
    simp only [Pi.zero_apply,sub_zero] at hv
    simp only [sub_zero,hv,one_pow] at H
    exact H.symm
  let L:=endpointL1Norm v
  have hL:0≤L:=endpointL1_nonneg v
  have hsq:∑i:Fin D,(v i)^2≤L^2:=by
    calc
      _=∑i:Fin D,|v i| *|v i|:=by simp [←sq, sq_abs]
      _≤∑i:Fin D,|v i| *L:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _=>abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg _)
      _=L^2:=by rw [←Finset.sum_mul];unfold L endpointL1Norm;ring
  rw [HH] at hsq
  change 1≤L
  simpa only [abs_one,abs_of_nonneg hL] using (sq_le_sq.mp (show (1:ℝ)^2≤L^2 by simpa using hsq)) 

lemma endpoint_euclidean_bound {D:ℕ}(x y:Param D){e:ℝ}(he:0≤e)
    (h:∀i,|x i-y i|≤e):euclideanDist x y≤Real.sqrt (D:ℝ)*e:=by
  unfold euclideanDist
  calc
    _≤Real.sqrt ((D:ℝ)*e^2):=Real.sqrt_le_sqrt (calc
      _≤∑_:Fin D,e^2:=Finset.sum_le_sum fun i _=>by
        exact sq_le_sq.mpr ((h i).trans_eq (abs_of_nonneg he).symm)
      _=_:=by simp)
    _=_:=by rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq he]

lemma endpoint_dot_error_le {D:ℕ}(v x y:Param D){e:ℝ}(h:∀i,|x i-y i|≤e):
    |scalarDot v x-scalarDot v y|≤endpointL1Norm v*e:=by
  rw [←scalarDot_sub]
  unfold scalarDot endpointL1Norm
  calc
    _≤∑i,|v i*((x-y) i)|:=Finset.abs_sum_le_sum_abs _ _
    _=∑i,|v i| *|x i-y i|:=by simp [abs_mul]
    _≤∑i,|v i| *e:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _=_:=by rw [←Finset.sum_mul]

def endpointChildBase {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(a:ℕ)(w:Word D):Param D:=
  fun i=>endpointPrefix b n ω i a+(endpointDigitNat b (w i):ℝ)*(baseInv b)^(n a)

lemma endpointPrefix_succ {D b:ℕ}(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):
    endpointPrefix b n ω i (a+1)=endpointPrefix b n ω i a+endpointTerm b n ω i a:=by
  unfold endpointPrefix
  rw [Finset.sum_range_succ]

lemma endpoint_child_error {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    (a:ℕ)(w:Word D)(hξ:ξ∈prefixCylinder a ω)(hw:ξ a=w)(i:Fin D):
    |endpointPoint b n ξ i-endpointChildBase b n ω a w i|≤(baseInv b)^(n a):=by
  rw [endpointPoint_split hb n hn ξ i (a+1),endpointPrefix_succ,endpointPrefix_eq_of_prefix n ω ξ i a hξ]
  unfold endpointChildBase endpointTerm
  rw [hw,add_sub_cancel_left,abs_of_nonneg (endpointTail_nonneg hb n ξ i (a+1))]
  exact endpointTail_le_depth hb n hn ξ i (hn (Nat.lt_succ_self a))

lemma endpoint_corner_gap {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(a:ℕ)(v:Param D):
    scalarDot v (endpointChildBase b n ω a (cornerMax v))-
      scalarDot v (endpointChildBase b n ω a (cornerMin v))=
      ((b:ℝ)-1)*(baseInv b)^(n a)*endpointL1Norm v:=by
  rw [←scalarDot_sub]
  unfold scalarDot endpointL1Norm
  have hDigits:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by simpa using (Nat.cast_sub (R:=ℝ) (show 1≤b by omega))
  have H:∀i:Fin D,v i*((endpointChildBase b n ω a (cornerMax v)-endpointChildBase b n ω a (cornerMin v)) i)
      = |v i| *(((b:ℝ)-1)*(baseInv b)^(n a)):=by
    intro i
    change v i*(endpointChildBase b n ω a (cornerMax v) i-endpointChildBase b n ω a (cornerMin v) i)=_
    by_cases h:0≤v i
    · simp [endpointChildBase,cornerMin,cornerMax,h,endpointDigitNat,hDigits,abs_of_nonneg h]
      <;> ring
    · simp [endpointChildBase,cornerMin,cornerMax,h,endpointDigitNat,hDigits,abs_of_neg (lt_of_not_ge h)]
      <;> ring
  rw [Finset.sum_congr rfl (fun i _=>H i),←Finset.sum_mul,mul_comm]

/-- A full child is absent using the actual endpoint geometry; the
hypothesis βr≤b·b^{-n}/8 is guaranteed by the original β_M. -/
theorem endpoint_missing_child {D b:ℕ}(hb:8≤b)(n:ℕ→ℕ)(hn:StrictMono n)(Θ:Set (Param D))
    (ω:Paths D){a h:ℕ}{r β:ℝ}(hh:h<n a)
    (hr:Real.sqrt (D:ℝ)*(baseInv b)^h<r)
    (hβ:β*r≤(b:ℝ)*(baseInv b)^(n a)/8)
    (hs:endpointSingular Θ (endpointPoint b n ω) r β):
    ∃w:Word D,∀ξ∈prefixCylinder a ω,ξ a=w→endpointPoint b n ξ∉Θ:=by
  have hb4:4≤b:=by omega
  have hbR:8≤(b:ℝ):=by exact_mod_cast hb
  obtain ⟨v,u,hv,hSing⟩:=hs
  let x:=endpointChildBase b n ω a (cornerMax v)
  let y:=endpointChildBase b n ω a (cornerMin v)
  let e:ℝ:=(baseInv b)^(n a)
  let L:=endpointL1Norm v
  have he:0<e:=pow_pos (baseInv_pos hb4) _
  have hL:1≤L:=endpoint_unitL2_L1_ge_one v hv
  have hL0:0<L:=by linarith only [hL]
  have hGap:scalarDot v x-scalarDot v y=((b:ℝ)-1)*e*L:=endpoint_corner_gap hb4 n ω a v
  let K:=((b:ℝ)-1)*e*L/2
  have hExist:∃w:Word D,K≤ |scalarDot v (endpointChildBase b n ω a w)-u|:=by
    by_cases hx:K≤ |scalarDot v x-u|
    · exact ⟨cornerMax v,hx⟩
    · refine ⟨cornerMin v,?_⟩
      change K≤ |scalarDot v y-u|
      by_contra! hy
      have hX:=abs_lt.mp (lt_of_not_ge hx)
      have hY:=abs_lt.mp hy
      unfold K at hX hY
      linarith only [hX.2,hY.1,hGap]
  obtain ⟨w,hw⟩:=hExist
  refine ⟨w,?_⟩
  intro ξ hξ hξw hmem
  have hball:euclideanDist (endpointPoint b n ξ) (endpointPoint b n ω)<r:=
    (endpoint_euclidean_bound _ _ (pow_nonneg (baseInv_pos hb4).le _) (endpoint_coord_diff_le hb4 n hn ω ξ hh hξ)).trans_lt hr
  have hErr:|scalarDot v (endpointPoint b n ξ)-scalarDot v (endpointChildBase b n ω a w)|≤L*e:=
    endpoint_dot_error_le v _ _ (endpoint_child_error hb4 n hn ω ξ a w hξ hξw)
  have hStrip:=hSing (endpointPoint b n ξ) hmem hball
  have hAbs:|scalarDot v (endpointChildBase b n ω a w)-u|≤
      |scalarDot v (endpointPoint b n ξ)-u|+
      |scalarDot v (endpointPoint b n ξ)-scalarDot v (endpointChildBase b n ω a w)|:=by
    have H:=abs_add_le (scalarDot v (endpointPoint b n ξ)-u)
      (scalarDot v (endpointChildBase b n ω a w)-scalarDot v (endpointPoint b n ξ))
    convert H using 1
    · ring_nf
    · rw [abs_sub_comm (scalarDot v (endpointChildBase b n ω a w)) _]
  have hMargin:(b:ℝ)*e/8<K-L*e:=by
    have h1:((b:ℝ)/4)*e≤((b:ℝ)-3)/2*e:=mul_le_mul_of_nonneg_right (by linarith only [hbR]) he.le
    have h2:((b:ℝ)-3)/2*e≤((b:ℝ)-3)/2*e*L:=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (mul_nonneg (by linarith only [hbR]:0≤((b:ℝ)-3)/2) he.le)
    have h3:0<(b:ℝ)*e/8:=by positivity
    unfold K
    nlinarith only [h1,h2,h3]
  linarith only [hw,hAbs,hStrip,hErr,hβ,hMargin]

end
end R339.Actual
