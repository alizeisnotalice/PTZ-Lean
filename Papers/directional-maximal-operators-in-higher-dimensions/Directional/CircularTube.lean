import Directional.PhysicalSegments
import Mathlib.Topology.MetricSpace.Thickening
namespace Directional
open MeasureTheory Set Metric Bornology
open scoped InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def axialParam (v x:V):ℝ := ⟪v,x⟫_ℝ/‖v‖^2
def transversePart (v x:V):V := x-axialParam v x•v

lemma axialParam_continuous (v:V):Continuous (axialParam v):=by
  unfold axialParam
  fun_prop
lemma transversePart_continuous (v:V):Continuous (transversePart v):=
  continuous_id.sub ((axialParam_continuous v).smul continuous_const)

lemma axialParam_smul_self {v:V} (hv:v≠0) (t:ℝ):
    axialParam v (t•v)=t:=by
  have hn:‖v‖^2≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  unfold axialParam
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ hn]

lemma transversePart_smul_self {v:V} (hv:v≠0) (t:ℝ):
    transversePart v (t•v)=0:=by
  rw [transversePart,axialParam_smul_self hv,sub_self]

/-- Actual circular cylinder with original displacement v, length ‖v‖,
radius r, and length-only dilation A. -/
def circularTube (c v:V) (r A:ℝ):Set V :=
  {x | |axialParam v (x-c)|≤A/2 ∧ ‖transversePart v (x-c)‖≤r}

def strictTube (c v:V) (r A:ℝ):Set V :=
  {x | |axialParam v (x-c)|<A/2 ∧ ‖transversePart v (x-c)‖<r}

lemma circularTube_closed (c v:V) (r A:ℝ):IsClosed (circularTube c v r A):=
  (isClosed_le ((axialParam_continuous v).comp (continuous_id.sub continuous_const)).abs continuous_const).inter
    (isClosed_le ((transversePart_continuous v).comp (continuous_id.sub continuous_const)).norm continuous_const)

lemma strictTube_open (c v:V) (r A:ℝ):IsOpen (strictTube c v r A):=
  (isOpen_lt ((axialParam_continuous v).comp (continuous_id.sub continuous_const)).abs continuous_const).inter
    (isOpen_lt ((transversePart_continuous v).comp (continuous_id.sub continuous_const)).norm continuous_const)

lemma strictTube_subset (c v:V) (r A:ℝ):strictTube c v r A⊆circularTube c v r A:=
  fun _ hx=>⟨hx.1.le,hx.2.le⟩

lemma centeredSegment_compact (c v:V):IsCompact (centeredSegment c v):=
  isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

lemma circularTube_subset_cthickening (c v:V) (r:ℝ):
    circularTube c v r 1⊆cthickening r (centeredSegment c v):=by
  intro x hx
  let t:=axialParam v (x-c)
  have hs:c+t•v∈centeredSegment c v:=⟨t,by simpa only [neg_div] using (abs_le.mp hx.1),rfl⟩
  apply mem_cthickening_of_dist_le x (c+t•v) r _ hs
  rw [dist_eq_norm,show x-(c+t•v)=transversePart v (x-c) by unfold transversePart t;abel]
  exact hx.2

lemma extended_segment_strict {c v:V} (hv:v≠0) {r A t:ℝ} (hr:0<r) (ht:|t|<A/2):
    c+t•v∈strictTube c v r A:=by
  change |axialParam v (c+t•v-c)|<A/2 ∧ ‖transversePart v (c+t•v-c)‖<r
  rw [add_sub_cancel_left,axialParam_smul_self hv,transversePart_smul_self hv,norm_zero]
  exact ⟨ht,hr⟩

lemma circularTube_bounded (c v:V) (r A:ℝ):IsBounded (circularTube c v r A):=by
  apply (show IsBounded (closedBall c (A/2*‖v‖+r)) from isBounded_closedBall).subset
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  let t:=axialParam v (x-c)
  have he:x-c=t•v+transversePart v (x-c):=by unfold transversePart t;abel
  have hn:=norm_add_le (t•v) (transversePart v (x-c))
  rw [norm_smul,Real.norm_eq_abs] at hn
  rw [he]
  exact hn.trans (add_le_add (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)) hx.2)

def tubeUnitAxis (v:V):V:=‖v‖⁻¹•v
lemma tubeUnitAxis_norm {v:V} (hv:v≠0):‖tubeUnitAxis v‖=1:=by
  simp [tubeUnitAxis,norm_smul,Real.norm_eq_abs,abs_inv,norm_nonneg,abs_of_nonneg,
    norm_ne_zero_iff.mpr hv]

/-- This cylinder is exactly the Euclidean circular cylinder using its
true unit normal, not a box or an eccentric ellipsoid. -/
theorem circularTube_unit_equiv {c v:V} (hv:v≠0) (r A:ℝ):
    circularTube c v r A=
      {x | |⟪tubeUnitAxis v,x-c⟫_ℝ|≤A*‖v‖/2 ∧
        ‖x-c-⟪tubeUnitAxis v,x-c⟫_ℝ•tubeUnitAxis v‖≤r}:=by
  have hn:0<‖v‖:=norm_pos_iff.mpr hv
  ext x
  change (|axialParam v (x-c)|≤A/2 ∧ ‖transversePart v (x-c)‖≤r) ↔
    (|⟪tubeUnitAxis v,x-c⟫_ℝ|≤A*‖v‖/2 ∧ ‖x-c-⟪tubeUnitAxis v,x-c⟫_ℝ•tubeUnitAxis v‖≤r)
  have hinner:⟪tubeUnitAxis v,x-c⟫_ℝ=‖v‖*axialParam v (x-c):=by
    unfold tubeUnitAxis axialParam
    rw [real_inner_smul_left]
    field_simp [hn.ne'] <;> ring
  have hproj:⟪tubeUnitAxis v,x-c⟫_ℝ•tubeUnitAxis v=axialParam v (x-c)•v:=by
    rw [hinner,tubeUnitAxis,smul_smul,mul_comm ‖v‖,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]
  rw [hproj,←transversePart,hinner,abs_mul,abs_of_pos hn,
    show A*‖v‖/2=‖v‖*(A/2) by ring,mul_le_mul_left hn]

structure ActualTube (V:Type*) where
  center : V
  displacement : V
  radius : ℝ

def ActualTube.set (P:ActualTube V) (A:ℝ):Set V :=
  circularTube P.center P.displacement P.radius A

def ActualTube.admissible (P:ActualTube V) (δ:ℝ) : Prop :=
  1≤‖P.displacement‖ ∧ 0<P.radius ∧ P.radius≤δ ∧ P.radius≤‖P.displacement‖

lemma tube_exists_thickening {E:Set V} (hE:IsOpen E) {c v:V}
    (hseg:centeredSegment c v⊆E) (hv:1≤‖v‖) {δ:ℝ} (hδ:0<δ) :
    ∃ P:ActualTube V,P.center=c ∧ P.displacement=v ∧ P.admissible δ ∧ P.set 1⊆E:=by
  obtain ⟨ε,hε,he⟩:=(centeredSegment_compact c v).exists_cthickening_subset_open hE hseg
  let r:=min ε (min δ 1)/2
  have hr:0<r:=div_pos (lt_min hε (lt_min hδ one_pos)) (by norm_num)
  have hmin : 0 ≤ min ε (min δ 1):=by positivity
  have hle:r ≤ min ε (min δ 1):=by dsimp [r];linarith
  have hrε:r ≤ ε:=hle.trans (min_le_left _ _)
  have hrδ:r ≤ δ:=hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1:r ≤ 1:=hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨c,v,r⟩,rfl,rfl,⟨hv,hr,hrδ,hr1.trans hv⟩,?_⟩
  exact (circularTube_subset_cthickening c v r).trans ((cthickening_mono hrε _).trans he)

end
end Directional
