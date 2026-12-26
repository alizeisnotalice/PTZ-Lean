import Directional.AnnularFirstOrder
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
lemma first_order_region_II {A B c d t e:ℝ} (ht:0<t) (hd:d≠0)
    (hr:2*|c| ≤ |d| * t)
    (he:|e| * max |c| (|d| * t) ≤ |c*B-d*A| * t/4):
    let W:=c*B-d*A
    let u:=(A+B*t+e)/(c+d*t)
    (1/2)*(|W| /|d|^2)*t⁻¹ ≤ |u-B/d| ∧ |u-B/d| ≤ (5/2)*(|W| /|d|^2)*t⁻¹:=by
  dsimp
  let W:=c*B-d*A
  have hd':0 < |d|:=abs_pos.mpr hd
  have hdt:|c| ≤ |d*t| /2:=by rw [abs_mul,abs_of_pos ht];linarith
  have hden:=abs_add_bounds (show 0 < |d*t| by rw [abs_mul];positivity) rfl hdt
  rw [add_comm] at hden
  have hn:0 < |c+d*t|:=(half_pos (abs_pos.mpr (mul_ne_zero hd ht.ne'))).trans_le hden.1
  have hne:c+d*t≠0:=abs_pos.mp hn
  have hmain:|-W/d|=|W| /|d|:=by rw [abs_div,abs_neg]
  have he':|e| ≤ |-W/d| /4:=by
    rw [hmain,div_div]
    have H:|e| * (|d| * t) ≤ |W| * t/4:=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)).trans he
    apply (le_div_iff₀ (by positivity:0 < |d| * 4)).mpr
    have H':|e| * |d| ≤ |W| /4:=(mul_le_mul_right ht).mp (by linarith)
    linarith
  have hnum:=numerator_quarter_bounds he'
  have hformula:(A+B*t+e)/(c+d*t)-B/d=(-W/d+e)/(c+d*t):=by
    dsimp [W];field_simp [hd,hne];ring
  rw [hformula,abs_div]
  rw [hmain] at hnum
  rw [abs_mul,abs_of_pos ht] at hden
  have hscale:0 ≤ |W| /|d|:=by positivity
  constructor
  · have H:(3*(|W| /|d|)/4)/(3*(|d| * t)/2) ≤ |-W/d+e| /|c+d*t|:=
      (div_le_div_of_nonneg_left (by positivity) hn hden.2).trans
        (div_le_div_of_nonneg_right hnum.1 hn.le)
    have heq:(1/2)*(|W| /|d|^2)*t⁻¹=(3*(|W| /|d|)/4)/(3*(|d| * t)/2):=by
      field_simp [hd'.ne',ht.ne'];ring_nf;rw [sq_abs];ring
    exact heq.le.trans H
  · have H:|-W/d+e| /|c+d*t| ≤ (5*(|W| /|d|)/4)/(|d| * t/2):=
      (div_le_div_of_nonneg_right hnum.2 hn.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden.1)
    have heq:(5*(|W| /|d|)/4)/(|d| * t/2)=(5/2)*(|W| /|d|^2)*t⁻¹:=by
      field_simp [hd'.ne',ht.ne'];ring_nf;rw [sq_abs];ring
    exact H.trans heq.le

def regionI {I:Type*} (T:I→ℝ) (c d:ℝ):Set I:={i|2*|d| * T i ≤ |c|}
def regionII {I:Type*} (T:I→ℝ) (c d:ℝ):Set I:={i|2*|c| ≤ |d| * T i}
def regionIII {I:Type*} (T:I→ℝ) (c d:ℝ):Set I:=(regionI T c d∪regionII T c d)ᶜ

lemma regionIII_subsingleton {I:Type*} {T:I→ℝ} (ht:∀ i,0<T i) (hs:separated T) (c d:ℝ):
    (regionIII T c d).Subsingleton:=by
  intro i hi j hj
  by_contra! hne
  have hi1:|c|<2*|d| *T i:=lt_of_not_ge (fun h=>hi (Or.inl h))
  have hi2:|d| * T i<2*|c|:=lt_of_not_ge (fun h=>hi (Or.inr h))
  have hj1:|c|<2*|d| *T j:=lt_of_not_ge (fun h=>hj (Or.inl h))
  have hj2:|d| * T j<2*|c|:=lt_of_not_ge (fun h=>hj (Or.inr h))
  have hd:0 < |d|:=by
    by_contra! h
    have hzero:|d|=0:=le_antisymm h (abs_nonneg _)
    rw [hzero, mul_zero,zero_mul] at hi1
    exact (not_lt_of_ge (abs_nonneg _)) hi1
  rcases hs i j hne with H|H
  · have H':1000000*(|d| *T i) ≤ |d| *T j:=by
      have hh:=mul_le_mul_of_nonneg_left H hd.le
      nlinarith
    nlinarith [mul_pos hd (ht i)]
  · have H':1000000*(|d| *T j) ≤ |d| *T i:=by
      have hh:=mul_le_mul_of_nonneg_left H hd.le
      nlinarith
    nlinarith [mul_pos hd (ht j)]

lemma regionI_c_ne {I:Type*} {T:I→ℝ} (ht:∀ i,0<T i) {c d:ℝ}
    (hcd:c≠0∨d≠0) {i:I} (hi:i∈regionI T c d):c≠0:=by
  intro hc
  obtain hd|hd:=hcd
  · exact hd hc
  · have H:2*|d| * T i ≤ |c|:=hi
    rw [hc,abs_zero] at H
    exact (not_lt_of_ge H) (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hd)) (ht i))

lemma regionII_d_ne {I:Type*} {T:I→ℝ} (ht:∀ i,0<T i) {c d:ℝ}
    (hcd:c≠0∨d≠0) {i:I} (hi:i∈regionII T c d):d≠0:=by
  intro hd
  obtain hc|hc:=hcd
  · have H:2*|c| ≤ |d| * T i:=hi
    rw [hd,abs_zero,zero_mul] at H
    exact (not_lt_of_ge H) (mul_pos (by norm_num) (abs_pos.mpr hc))
  · exact hc hd

/-- Literal first-order estimate: two principal one-point-per-annulus
pieces and at most one exceptional observation, uniformly across
degenerate but nonzero denominators. -/
theorem actual_first_order_cover {I:Type*} (T e:I→ℝ)
    (ht:∀ i,0<T i) (hs:separated T) (A B c d:ℝ)
    (hW:c*B-d*A≠0)
    (he:∀ i,|e i| * max |c| (|d| * T i) ≤ |c*B-d*A| * T i/4):
    SimpleCover 3 (range (fun i=>(A+B*T i+e i)/(c+d*T i))):=by
  let f:=fun i=>(A+B*T i+e i)/(c+d*T i)
  have hcd:c≠0∨d≠0:=by
    by_contra! H;apply hW;rw [H.1,H.2,zero_mul,zero_mul,sub_self]
  have hI:SimplePart (f '' regionI T c d):=by
    by_cases h:(regionI T c d).Nonempty
    · obtain ⟨i,hi⟩:=h
      have hc:=regionI_c_ne ht hcd hi
      let U:=regionI T c d
      have hL:0 < |c*B-d*A| /|c|^2:=div_pos (abs_pos.mpr hW) (pow_pos (abs_pos.mpr hc) _)
      have H:=simple_from_distances (fun i:U=>T i.val) (fun i:U=>f i.val) (A/c)
        (|c*B-d*A| /|c|^2) hL (fun i=>ht i.val) (separated_subtype hs U)
        (fun i=>first_order_region_I (ht i.val) hc i.property (he i.val))
      have hEq:range (fun i:U=>f i.val)=f '' U:=by
        ext x;constructor
        · rintro ⟨i,rfl⟩;exact ⟨i.val,i.property,rfl⟩
        · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
      rw [hEq] at H
      exact H
    · exact simplePart_subsingleton (by rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty];exact subsingleton_empty)
  have hII:SimplePart (f '' regionII T c d):=by
    by_cases h:(regionII T c d).Nonempty
    · obtain ⟨i,hi⟩:=h
      have hd:=regionII_d_ne ht hcd hi
      let U:=regionII T c d
      have hL:0 < |c*B-d*A| /|d|^2:=div_pos (abs_pos.mpr hW) (pow_pos (abs_pos.mpr hd) _)
      have H:=simple_from_distances (fun i:U=>(T i.val)⁻¹) (fun i:U=>f i.val) (B/d)
        (|c*B-d*A| /|d|^2) hL (fun i=>inv_pos.mpr (ht i.val))
        (separated_inv (fun i=>ht i.val) (separated_subtype hs U))
        (fun i=>first_order_region_II (ht i.val) hd i.property (he i.val))
      have hEq:range (fun i:U=>f i.val)=f '' U:=by
        ext x;constructor
        · rintro ⟨i,rfl⟩;exact ⟨i.val,i.property,rfl⟩
        · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
      rw [hEq] at H
      exact H
    · exact simplePart_subsingleton (by rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty];exact subsingleton_empty)
  have hIII:SimplePart (f '' regionIII T c d):=
    simplePart_subsingleton ((regionIII_subsingleton ht hs c d).image f)
  apply simpleCover_mono (simpleCover_union (simpleCover_union (simpleCover_one hI) (simpleCover_one hII)) (simpleCover_one hIII))
  rintro x ⟨i,rfl⟩
  by_cases h:i∈regionI T c d
  · exact Or.inl (Or.inl ⟨i,h,rfl⟩)
  by_cases h':i∈regionII T c d
  · exact Or.inl (Or.inr ⟨i,h',rfl⟩)
  exact Or.inr ⟨i,fun H=>H.elim h h',rfl⟩
end
end Directional
