import Directional.ActualAxisRescale
namespace Directional
open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]
  [MeasurableSpace V][BorelSpace V][FiniteDimensional ℝ V]

/-- Every axis represented by S is represented by T, independently of
the nonzero speed or orientation of its representative. -/
def AxisCover (S T:Set V):Prop:=∀u∈S,∃ v∈T,∃ a:ℝ,a≠0∧u=a•v
lemma axisCover_tree {S T:Set V}(hST:AxisCover S T)(h:Form V)(η:ℝ){n:ℕ}
    (hTree:HasTree h η n S):HasTree h η n T:=by
  induction n generalizing S T with
  |zero=>
    obtain ⟨u,hu,hun⟩:=hTree
    obtain ⟨v,hv,a,ha,he⟩:=hST u hu
    refine ⟨v,hv,?_⟩
    rw [he,map_smul,smul_eq_mul] at hun
    exact (mul_ne_zero_iff.mp hun).2
  |succ n ih=>
    obtain ⟨l,h0,h1⟩:=hTree
    have hCov:∀ i:ℝ,AxisCover (band h l η i S) (band h l η i T):=by
      intro i u hu
      obtain ⟨v,hv,a,ha,he⟩:=hST u hu.1
      have hn:h v≠0:=by
        have H:=hu.2.1
        rw [he,map_smul,smul_eq_mul] at H
        exact (mul_ne_zero_iff.mp H).2
      have hRatio:l u/h u=l v/h v:=by rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ ha]
      exact ⟨v,⟨hv,hn,by simpa only [hRatio] using hu.2.2⟩,a,ha,he⟩
    exact ⟨l,ih (hCov 0) h0,ih (hCov 1) h1⟩
lemma axisCover_rank_le {S T:Set V}(hST:AxisCover S T){η:ℝ}{R:ℕ}
    (hR:adaptiveWeight η T≤(R:ℕ∞)):adaptiveWeight η S≤(R:ℕ∞):=
  adaptiveWeight_le_iff.mpr (fun h hh=>(adaptiveWeight_le_iff.mp hR h) (axisCover_tree hST h η hh))
lemma axisCover_line_le {S T:Set V}(hST:AxisCover S T)(f:V→ℝ≥0∞)(x:V):
    lineMax S f x≤lineMax T f x:=by
  rw [lineMax_as_singletons]
  refine iSup_le (fun u=>?_ )
  obtain ⟨v,hv,a,ha,he⟩:=hST u.val u.property
  rw [he,actual_lineMax_rescale _ _ _ ha]
  exact lineMax_mono (singleton_subset_iff.mpr hv) f x
lemma axisCover_allowed {S T:Set V}(hST:AxisCover S T){v:V}(h:axisAllowed S v):axisAllowed T v:=by
  obtain ⟨u,hu,b,hb,he⟩:=h
  obtain ⟨w,hw,a,ha,he'⟩:=hST u hu
  exact ⟨w,hw,b*a,mul_ne_zero hb ha,by rw [he,he',smul_smul]⟩
lemma axisCover_tube_le (μ:Measure V){S T:Set V}(hST:AxisCover S T)(f:V→ℝ≥0∞)(x:V):
    tubeMax μ S f x≤tubeMax μ T f x:=by
  unfold tubeMax
  refine iSup_le (fun P=>?_ )
  let Q:{P:ActualTube V // tubeProper P ∧ axisAllowed T P.displacement ∧ x∈P.set 1}:=
    ⟨P.val,P.property.1,axisCover_allowed hST P.property.2.1,P.property.2.2⟩
  exact le_iSup (fun P:{P:ActualTube V // tubeProper P ∧ axisAllowed T P.displacement ∧ x∈P.set 1}=>tubeAverage μ f P.val) Q
lemma axisCover_line_eq {S T:Set V}(hST:AxisCover S T)(hTS:AxisCover T S):
    lineMax S=lineMax T:=by
  funext f x
  exact le_antisymm (axisCover_line_le hST f x) (axisCover_line_le hTS f x)
lemma axisCover_tube_eq (μ:Measure V){S T:Set V}(hST:AxisCover S T)(hTS:AxisCover T S):
    tubeMax μ S=tubeMax μ T:=by
  funext f x
  exact le_antisymm (axisCover_tube_le μ hST f x) (axisCover_tube_le μ hTS f x)

def unitAxes (S:Set V):Set V:=(fun u:V=>‖u‖⁻¹•u) '' S
lemma unitAxes_norm {S:Set V}(hS:∀u∈S,u≠0):∀u∈unitAxes S,‖u‖=1:=by
  rintro u ⟨v,hv,rfl⟩
  have hn:0<‖v‖:=norm_pos_iff.mpr (hS _ hv)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
lemma axisCover_unitAxes {S:Set V}(hS:∀u∈S,u≠0):AxisCover S (unitAxes S)∧AxisCover (unitAxes S) S:=by
  constructor
  · intro u hu
    have hn:0<‖u‖:=norm_pos_iff.mpr (hS _ hu)
    exact ⟨‖u‖⁻¹•u,⟨u,hu,rfl⟩,‖u‖,hn.ne',by rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]⟩
  · rintro u ⟨v,hv,rfl⟩
    exact ⟨v,hv,‖v‖⁻¹,inv_ne_zero (norm_ne_zero_iff.mpr (hS _ hv)),rfl⟩
end
end Directional
