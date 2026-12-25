import R493.ChainReceiver
import R493.SharpGeometry
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def capCenter {d : ℕ} (y e : DVec d) (r : ℝ) : DVec d := y+(r/2)•e
def capOuter {d : ℕ} (y e : DVec d) (r delta : ℝ) : Set (DVec d) :=
  Metric.ball (capCenter y e r) ((1/2+2*delta)*r) \ Metric.ball y r
def capInner {d : ℕ} (y e : DVec d) (r delta : ℝ) : Set (DVec d) :=
  Metric.ball (capCenter y e r) ((1/2+delta)*r) \ Metric.ball y r

lemma capOuter_measurable {d : ℕ} (y e : DVec d) (r delta : ℝ) : MeasurableSet (capOuter y e r delta) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
lemma capInner_measurable {d : ℕ} (y e : DVec d) (r delta : ℝ) : MeasurableSet (capInner y e r delta) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

lemma capInner_subset_outer {d : ℕ} (y e : DVec d) {r delta : ℝ} (hr : 0 < r) (hd : 0 < delta) :
    capInner y e r delta ⊆ capOuter y e r delta := by
  intro x hx
  exact ⟨Metric.ball_subset_ball (by nlinarith) hx.1,hx.2⟩

/-- Actual outer caps lie in a physical slab centered at y+r e,
of half-width 3δr. This slightly relaxed constant is uniform. -/
theorem capOuter_slab {d : ℕ} (y e : DVec d) (he : ‖e‖=1) {r delta : ℝ}
    (hr : 0 < r) (hd : 0 < delta) (hd' : delta < 1/16) {x : DVec d}
    (hx : x ∈ capOuter y e r delta) :
    |inner ℝ (x-(y+r•e)) e|≤3*delta*r := by
  let X := x-y
  let I := inner ℝ X e
  have hcap : ‖X-(r/2)•e‖ < (1/2+2*delta)*r := by
    have hh := hx.1
    rw [Metric.mem_ball,dist_eq_norm,capCenter] at hh
    have heq : X-(r/2)•e=x-(y+(r/2)•e) := by dsimp [X]; abel
    rwa [heq]
  have hout : r ≤ ‖X‖ := by
    have hh := hx.2
    rw [Metric.mem_ball,dist_eq_norm] at hh
    exact le_of_not_gt hh
  have hsq := norm_sub_sq_real X ((r/2)•e)
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/2),he,mul_one] at hsq
  have hsq1 : ‖X-(r/2)•e‖^2<((1/2+2*delta)*r)^2 := by
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).2 hcap
  have hsq2 : r^2≤‖X‖^2 := (sq_le_sq₀ hr.le (norm_nonneg _)).2 hout
  have hlow : (1-2*delta-4*delta^2)*r<I := by
    apply (mul_lt_mul_left hr).mp
    change r*((1-2*delta-4*delta^2)*r) < r*inner ℝ X e
    nlinarith only [hsq,hsq1,hsq2]
  have hhigh : I < (1+2*delta)*r := by
    have hh := real_inner_le_norm (X-(r/2)•e) e
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one] at hh
    rw [mul_one] at hh
    change I-r/2≤‖X-(r/2)•e‖ at hh
    nlinarith only [hh,hcap]
  have hdelta : 4*delta^2≤delta := by nlinarith
  have hlow' : (1-3*delta)*r<I := (by nlinarith [mul_nonneg (sub_nonneg.mpr hdelta) hr.le] :
    (1-3*delta)*r ≤ (1-2*delta-4*delta^2)*r).trans_lt hlow
  have heq : x-(y+r•e)=X-r•e := by dsimp [X]; abel
  rw [heq,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  change |I-r|≤3*delta*r
  rw [abs_le]
  constructor <;> nlinarith [hlow',hhigh,mul_nonneg hd.le hr.le]

/-- Finite directional net depends only on d and delta, never on r or y. -/
theorem cap_direction_net (d : ℕ) (delta : ℝ) (hd : 0 < delta) :
    ∃ T : Finset (DVec d),(∀ e ∈ T,‖e‖=1) ∧
      ∀ e : DVec d,‖e‖=1 → ∃ e' ∈ T,dist e e' < delta/2 := by
  let S := Metric.sphere (0:DVec d) 1
  have hS : IsCompact S :=
    (isCompact_closedBall (0:DVec d) 1).of_isClosed_subset Metric.isClosed_sphere Metric.sphere_subset_closedBall
  obtain ⟨U,hU,hUfin,hsub⟩ := hS.finite_cover_balls (show 0 < delta/2 by positivity)
  refine ⟨hUfin.toFinset,?_,?_⟩
  · intro e he
    have hh := hU ((hUfin.mem_toFinset).mp he)
    simpa [S,Metric.mem_sphere] using hh
  · intro e he
    have hh : e ∈ S := by simpa [S,Metric.mem_sphere] using he
    obtain ⟨e',he',hmem⟩ := Set.mem_iUnion₂.mp (hsub hh)
    exact ⟨e',(hUfin.mem_toFinset).mpr he',hmem⟩

/-- Every point in the enlarged annulus is in one of the finitely many
true inner caps. Note the same direction net for all r,y. -/
theorem capInner_cover {d : ℕ} (delta : ℝ) (hd : 0 < delta) (T : Finset (DVec d))
    (hunit : ∀ e ∈ T,‖e‖=1)
    (hnet : ∀ e : DVec d,‖e‖=1 → ∃ e' ∈ T,dist e e' < delta/2)
    (r : ℝ) (hr : 0 < r) (y : DVec d) :
    Metric.ball y ((1+delta/2)*r) \ Metric.ball y r ⊆ ⋃ e ∈ T,capInner y e r delta := by
  intro x hx
  let X := x-y
  let s := ‖X‖
  have hs0 : r ≤ s := by exact le_of_not_gt hx.2
  have hs : 0 < s := hr.trans_le hs0
  have hs1 : s < (1+delta/2)*r := hx.1
  let v := s⁻¹•X
  have hv : ‖v‖=1 := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact inv_mul_cancel₀ hs.ne'
  have hvX : s•v=X := by dsimp [v]; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  obtain ⟨e,he,hde⟩ := hnet v hv
  refine Set.mem_iUnion₂.mpr ⟨e,he,?_,hx.2⟩
  rw [Metric.mem_ball,dist_eq_norm,capCenter]
  have heq : x-(y+(r/2)•e)=(s-r/2)•v+(r/2)•(v-e) := by
    rw [sub_smul,smul_sub]
    rw [hvX]
    dsimp [X]
    abel
  rw [heq]
  have hh := norm_add_le ((s-r/2)•v) ((r/2)•(v-e))
  have h1 : ‖(s-r/2)•v‖=s-r/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),hv,mul_one]
  have h2 : ‖(r/2)•(v-e)‖=(r/2)*‖v-e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [h1,h2] at hh
  rw [dist_eq_norm] at hde
  exact hh.trans_lt (by nlinarith [mul_lt_mul_of_pos_left hde (by positivity : 0 < r/2)])

def capSamplingSet {d : ℕ} (S : Set (DVec d)) (ν R : ℝ) : Set (DVec d) :=
  (bufferedSet S (ν*R/2))ᶜ

lemma capSamplingSet_measurable {d : ℕ} (S : Set (DVec d)) (ν R : ℝ) :
    MeasurableSet (capSamplingSet S ν R) := by
  unfold capSamplingSet bufferedSet
  apply MeasurableSet.compl
  by_cases hn : S.Nonempty
  · simpa [hn] using measurableSet_le (Metric.continuous_infDist_pt S).measurable measurable_const
  · simp [hn]

/-- BF thinning yields a real interval of sufficient length in the
complement on every prescribed unit-speed line and every R interval. -/
theorem sampling_line_thick {d : ℕ} (S : Set (DVec d)) (ν R : ℝ)
    (hν : 0 < ν) (hν' : ν<1/4) (hR : 0 < R)
    (hPor : LinePorous S ν R) (x e : DVec d) (he : ‖e‖=1) (a : ℝ) :
    let W : Set ℝ := {τ|x+τ•e ∈ capSamplingSet S ν R}
    ENNReal.ofReal (ν/4*R) ≤ volume (W ∩ Set.Ico a (a+R)) := by
  dsimp only
  let mid := a+R/2
  obtain ⟨s,hs,_,hdis⟩ := hPor (x+mid•e) e he
  let b := mid+s
  have hb0 : a ≤ b := by dsimp [b,mid]; have hh := (abs_le.mp hs).1; linarith
  have hb1 : b ≤ a+R := by dsimp [b,mid]; have hh := (abs_le.mp hs).2; linarith
  let l := ν/4*R
  have hl : 0 < l := by dsimp [l]; positivity
  have hlR : l < R/2 := by dsimp [l]; nlinarith
  have hpoint : ∀ τ, |τ-b|<l → x+τ•e ∈ capSamplingSet S ν R := by
    intro τ hτ
    change ¬(S.Nonempty ∧ Metric.infDist (x+τ•e) S≤ν*R/2)
    intro hn
    have hcenter : (x+mid•e)+s•e=x+b•e := by change (x+mid•e)+s•e=x+(mid+s)•e; rw [add_assoc x,←add_smul]
    have hd : dist (x+τ•e) ((x+mid•e)+s•e)=|τ-b| := by
      rw [hcenter,dist_eq_norm]
      have heq : x+τ•e-(x+b•e)=(τ-b)•e := by rw [sub_smul]; abel
      rw [heq,norm_smul,Real.norm_eq_abs,he,mul_one]
    have hfar : (3*ν*R/4) ≤ Metric.infDist (x+τ•e) S := by
      apply (Metric.le_infDist hn.1).2
      intro w hw
      have hno : w ∉ Metric.ball ((x+mid•e)+s•e) (ν*R) :=
        fun hh=>Set.disjoint_left.mp hdis hh hw
      rw [Metric.mem_ball] at hno
      have hh := dist_triangle w (x+τ•e) ((x+mid•e)+s•e)
      rw [dist_comm w (x+τ•e),hd] at hh
      dsimp [l] at hτ
      linarith [not_lt.mp hno]
    nlinarith [mul_pos hν hR,hn.2]
  by_cases hbmid : b ≤ mid
  · have hsub : Set.Ioo b (b+l) ⊆ {τ|x+τ•e ∈ capSamplingSet S ν R}∩Set.Ico a (a+R) := by
      intro τ hτ
      have hh := hτ
      refine ⟨hpoint τ ?_,?_⟩
      · rw [abs_lt]; constructor <;> linarith [hh.1,hh.2]
      · exact ⟨by linarith [hh.1],by
          have hhmid : b≤a+R/2 := hbmid
          calc
            τ < b+l := hh.2
            _ < (a+R/2)+R/2 := add_lt_add_of_le_of_lt hhmid hlR
            _ = a+R := by ring⟩
    have hm := measure_mono (μ:=(volume:Measure ℝ)) hsub
    rw [Real.volume_Ioo,show b+l-b=l by ring] at hm
    exact hm
  · have hsub : Set.Ioo (b-l) b ⊆ {τ|x+τ•e ∈ capSamplingSet S ν R}∩Set.Ico a (a+R) := by
      intro τ hτ
      have hh := hτ
      refine ⟨hpoint τ ?_,?_⟩
      · rw [abs_lt]; constructor <;> linarith [hh.1,hh.2]
      · exact ⟨by
          have hhmid : a+R/2<b := lt_of_not_ge hbmid
          exact le_of_lt (calc
            a=(a+R/2)-R/2 := by ring
            _ < b-l := sub_lt_sub hhmid hlR
            _ ≤ τ := hh.1.le),by linarith [hh.2]⟩
    have hm := measure_mono (μ:=(volume:Measure ℝ)) hsub
    rw [Real.volume_Ioo,show b-(b-l)=l by ring] at hm
    exact hm

end
end R493
