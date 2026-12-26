import R339.ActualUpperBox
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def scalarDot {D:ℕ}(v x:Param D):ℝ:=∑i,v i*x i
def unitL1 {D:ℕ}(v:Param D):Prop:=(∑i,|v i|)=1
def actualSingular {D:ℕ}(Θ:Set (Param D))(x:Param D)(r β:ℝ):Prop:=
  ∃ v:Param D,∃ u:ℝ,unitL1 v ∧ ∀y∈Θ,dist y x<r/(D+1)→|scalarDot v y-u|≤β*r

def cornerMax {D:ℕ}(v:Param D):Word D := fun i=>decide (0≤v i)
def cornerMin {D:ℕ}(v:Param D):Word D := fun i=>!(cornerMax v i)
def childCenter {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(a:ℕ)(w:Word D):Param D:=
  fun i=>digitPrefix b n ω i a+(digitNat b (w i):ℝ)*(baseInv b)^(n a)

lemma scalarDot_sub {D:ℕ}(v x y:Param D):
    scalarDot v (x-y)=scalarDot v x-scalarDot v y:=by
  unfold scalarDot
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma actual_corner_gap {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(a:ℕ)(v:Param D)(hv:unitL1 v):
    scalarDot v (childCenter b n ω a (cornerMax v))-
    scalarDot v (childCenter b n ω a (cornerMin v))=((b:ℝ)-3)*(baseInv b)^(n a):=by
  rw [←scalarDot_sub]
  unfold scalarDot
  have hDigits:((b-2:ℕ):ℝ)=(b:ℝ)-2:=Nat.cast_sub (show 2≤b by omega)
  have H:∀i:Fin D,v i*((childCenter b n ω a (cornerMax v)-childCenter b n ω a (cornerMin v)) i)
      = |v i| *(((b:ℝ)-3)*(baseInv b)^(n a)):=by
    intro i
    change v i * (childCenter b n ω a (cornerMax v) i-childCenter b n ω a (cornerMin v) i)=_
    by_cases h:0≤v i
    · simp [childCenter,cornerMin,cornerMax,h,digitNat,hDigits,abs_of_nonneg h]
      ring_nf <;> simp
    · simp [childCenter,cornerMin,cornerMax,h,digitNat,hDigits,abs_of_neg (lt_of_not_ge h)]
      ring
  rw [Finset.sum_congr rfl (fun i _=>H i),←Finset.sum_mul,hv,one_mul]

lemma dot_error_lt {D:ℕ}(v x y:Param D)(hv:unitL1 v){e:ℝ}
    (he:0<e)(h:∀i,|x i-y i|<e):
    |scalarDot v x-scalarDot v y|<e:=by
  rw [←scalarDot_sub]
  unfold scalarDot
  calc
    _ ≤ ∑i, |v i*((x-y) i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑i, |v i| *|x i-y i| := by simp [abs_mul]
    _ < ∑i, |v i| *e := by
      apply Finset.sum_lt_sum
      · intro i _
        exact mul_le_mul_of_nonneg_left (h i).le (abs_nonneg _)
      · have hex:∃i:Fin D,0 < |v i| := by
          by_contra! ht
          have hzero:∑i,|v i|=0:=Finset.sum_eq_zero (fun i _=>le_antisymm (ht i) (abs_nonneg _))
          unfold unitL1 at hv
          linarith
        obtain ⟨i,hi⟩:=hex
        exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩
    _ = e := by rw [←Finset.sum_mul,hv,one_mul]

lemma childCenter_error {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    (a:ℕ)(w:Word D)(hξ:ξ∈prefixCylinder a ω)(hw:ξ a=w)(i:Fin D):
    |digitPoint b n ξ i-childCenter b n ω a w i|<(baseInv b)^(n a):=by
  rw [digitPoint_split hb n hn ξ i (a+1),digitPrefix_succ,childCenter,
    digitPrefix_eq_of_prefix n ξ ω i a (fun j hj=>congrFun (hξ j hj) i) (b:=b)]
  simp only [digitTerm,hw,add_sub_cancel_left,abs_of_pos (digitTail_pos hb n hn ξ i (a+1))]
  exact digitTail_lt_depth hb n hn ξ i (hn (Nat.lt_succ_self a))

/-- Actual geometric missing-child step, measured against an arbitrary
subset of the genuine compact digit support, using every affine normal
and not merely a preassigned combinatorial branching premise. -/
theorem actual_missing_child {D b:ℕ}(hb:8≤b)(n:ℕ→ℕ)(hn:StrictMono n)(Θ:Set (Param D))
    (ω:Paths D){a h:ℕ}{r β:ℝ}(hh:h<n a)(hr:(baseInv b)^h<r/(D+1))
    (hβ:β*r≤((baseInv b)^(n a))) (hs:actualSingular Θ (digitPoint b n ω) r β):
    ∃w:Word D, ∀ξ∈prefixCylinder a ω, ξ a=w→digitPoint b n ξ∉Θ:=by
  have hb4:4≤b:=by omega
  obtain ⟨v,u,hv,hSing⟩:=hs
  let x:=childCenter b n ω a (cornerMax v)
  let y:=childCenter b n ω a (cornerMin v)
  let e:ℝ:=(baseInv b)^(n a)
  have he:0<e:=pow_pos (baseInv_pos hb4) _
  have hbR:8≤(b:ℝ):=by exact_mod_cast hb
  have hGap:scalarDot v x-scalarDot v y=((b:ℝ)-3)*e:=actual_corner_gap hb4 n ω a v hv
  have hExist: ∃w:Word D, 2*e≤|scalarDot v (childCenter b n ω a w)-u|:=by
    by_cases hx:2*e≤|scalarDot v x-u|
    · exact ⟨cornerMax v,hx⟩
    · have hx': |scalarDot v x-u|<2*e:=lt_of_not_ge hx
      refine ⟨cornerMin v,?_⟩
      change 2*e≤|scalarDot v y-u|
      by_contra! hy
      have hX:=abs_lt.mp hx'
      have hY:=abs_lt.mp hy
      nlinarith [mul_nonneg (show 0≤(b:ℝ)-8 by linarith) he.le]
  obtain ⟨w,hw⟩:=hExist
  refine ⟨w,?_⟩
  intro ξ hξ hξw hmem
  have hball:dist (digitPoint b n ξ) (digitPoint b n ω)<r/(D+1):=
    (digitPoint_dist_prefix hb4 n hn ω ξ hh hξ).trans_lt hr
  have hErr:|scalarDot v (digitPoint b n ξ)-scalarDot v (childCenter b n ω a w)|<e:=
    dot_error_lt v _ _ hv he (childCenter_error hb4 n hn ω ξ a w hξ hξw)
  have hstrip:=hSing (digitPoint b n ξ) hmem hball
  have hAbs:|scalarDot v (childCenter b n ω a w)-u|≤
    |scalarDot v (digitPoint b n ξ)-u|+|scalarDot v (digitPoint b n ξ)-scalarDot v (childCenter b n ω a w)|:=by
    have H:=abs_add_le (scalarDot v (digitPoint b n ξ)-u)
      (scalarDot v (childCenter b n ω a w)-scalarDot v (digitPoint b n ξ))
    convert H using 1
    · ring_nf
    · rw [abs_sub_comm (scalarDot v (childCenter b n ω a w)) _]
  linarith
end
end R339.Actual
