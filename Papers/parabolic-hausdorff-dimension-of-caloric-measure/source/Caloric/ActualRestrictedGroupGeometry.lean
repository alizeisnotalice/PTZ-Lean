import Caloric.ActualCantorLabel
import Caloric.ActualSpatialCoverBridge

/-! Actual selected compact groups. This construction retains the
physical hitting carrier, not merely a postselection of outputs on the
full Cantor set. It includes arbitrary representatives and isolated
sibling pairs with no inactive ghost labels or injected mass. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Real Function Finset

structure ActualRestrictedGroups (k:ℕ) (ρ:ℝ) (E:Type*) where
  label:E↪(Fin k→Bool)
  group:E→Set (Spatial 1)
  compact:∀e,IsCompact (group e)
  nonempty:∀e,(group e).Nonempty
  subset:∀e,group e⊆actualSpatialGroup ρ (label e)

namespace ActualRestrictedGroups
variable {k:ℕ}{ρ:ℝ}{E:Type*}

def carrier (G:ActualRestrictedGroups k ρ E):Set (Spatial 1):=⋃e:E,G.group e

lemma group_subset_carrier (G:ActualRestrictedGroups k ρ E)(e:E):G.group e⊆G.carrier:=subset_iUnion G.group e

lemma carrier_subset (G:ActualRestrictedGroups k ρ E):G.carrier⊆actualRescaledCantor ρ k:=by
  intro x hx
  obtain ⟨e,he⟩:=mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨G.label e,G.subset e he⟩

lemma carrier_compact [Finite E](G:ActualRestrictedGroups k ρ E):IsCompact G.carrier:=
  isCompact_iUnion G.compact

lemma carrier_nonempty [Nonempty E](G:ActualRestrictedGroups k ρ E):G.carrier.Nonempty:=by
  let e:E:=Classical.choice inferInstance
  exact (G.nonempty e).mono (G.group_subset_carrier e)

lemma carrier_null (G:ActualRestrictedGroups k ρ E)(hk:0<k)(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8):
    (volume:Measure (Spatial 1)) G.carrier=0:=
  le_antisymm (by have h : (volume:Measure (Spatial 1)) G.carrier≤volume (actualRescaledCantor ρ k) := measure_mono G.carrier_subset;rw [actualRescaledCantor_null hk hρ hSmall] at h;exact h) zero_le

lemma group_disjoint (G:ActualRestrictedGroups k ρ E)(hρ:0<ρ)(hρ3:ρ≤1/3):
    Pairwise (Disjoint on G.group):=by
  intro e f hef
  change Disjoint (G.group e) (G.group f)
  exact (actualSpatialGroup_pairwise_disjoint hρ hρ3 (G.label.injective.ne hef)).mono (G.subset e) (G.subset f)

def outputLabel [Nonempty E](G:ActualRestrictedGroups k ρ E)(x:Spatial 1):E:= by
  classical
  exact if h:x∈G.carrier then Classical.choose (mem_iUnion.mp h) else Classical.choice inferInstance

lemma outputLabel_mem [Nonempty E](G:ActualRestrictedGroups k ρ E){x:Spatial 1}(hx:x∈G.carrier):
    x∈G.group (G.outputLabel x):=by
  unfold outputLabel
  rw [dif_pos hx]
  exact Classical.choose_spec (mem_iUnion.mp hx)

lemma outputLabel_eq [Nonempty E](G:ActualRestrictedGroups k ρ E)(hρ:0<ρ)(hρ3:ρ≤1/3)
    {x:Spatial 1}{e:E}(hx:x∈G.group e):G.outputLabel x=e:=by
  by_contra he
  exact Set.disjoint_left.mp (G.group_disjoint hρ hρ3 he)
    (G.outputLabel_mem (G.group_subset_carrier e hx)) hx

lemma outputLabel_measurable [Fintype E][Nonempty E][MeasurableSpace E][DiscreteMeasurableSpace E]
    (G:ActualRestrictedGroups k ρ E)(hρ:0<ρ)(hρ3:ρ≤1/3):Measurable G.outputLabel:=by
  classical
  apply measurable_to_countable'
  intro e
  let e0:E:=Classical.choice inferInstance
  have he:{x:Spatial 1|G.outputLabel x=e}=G.group e∪(if e=e0 then G.carrierᶜ else ∅):=by
    ext x
    by_cases hx:x∈G.carrier
    · constructor
      · intro h
        left
        have hm:=G.outputLabel_mem hx
        change G.outputLabel x=e at h
        rwa [h] at hm
      · rintro (h|h)
        · exact G.outputLabel_eq hρ hρ3 h
        · split_ifs at h <;> simp_all
    · change G.outputLabel x=e ↔ x∈_
      unfold outputLabel
      rw [dif_neg hx]
      have hU:x∉G.group e:=fun he=>hx (G.group_subset_carrier e he)
      by_cases he:e=e0 <;> simp [he,hU,hx,e0,eq_comm]
  change MeasurableSet {x:Spatial 1|G.outputLabel x=e}
  rw [he]
  exact (G.compact e).isClosed.measurableSet.union
    (by split_ifs <;> simp [G.carrier_compact.isClosed.measurableSet.compl])

/-- Exact finite selected-label count follows by extending chosen
points to the unused original labels and discarding nonnegative terms.
The extension is only a counting proof, not an incoming transport. -/
theorem selected_parent_sum_bound [Fintype E](G:ActualRestrictedGroups k ρ E)
    (F:Spatial 1→ℝ)(hF0:∀x,0≤F x){B:ℝ}
    (hB:∀x:(Fin k→Bool)→Spatial 1,(∀e,x e∈actualSpatialGroup ρ e)→(∑e,F (x e))≤B)
    (x:E→Spatial 1)(hx:∀e,x e∈actualSpatialGroup ρ (G.label e)):(∑e,F (x e))≤B:=by
  classical
  let y (l:Fin k→Bool):Spatial 1:=
    if h:∃e:E,G.label e=l then x (Classical.choose h)
    else Classical.choose (actualSpatialGroup_nonempty ρ l)
  have hy(l:Fin k→Bool):y l∈actualSpatialGroup ρ l:=by
    unfold y
    split_ifs with h
    · have hmem:=hx (Classical.choose h)
      rw [Classical.choose_spec h] at hmem
      exact hmem
    · exact Classical.choose_spec (actualSpatialGroup_nonempty ρ l)
  have he(e:E):y (G.label e)=x e:=by
    unfold y
    let h:∃j:E,G.label j=G.label e:=⟨e,rfl⟩
    rw [dif_pos h,G.label.injective (Classical.choose_spec h)]
  calc
    _=∑l∈Finset.univ.map G.label,F (y l):=by
      rw [Finset.sum_map]
      exact (sum_congr rfl (fun e _=>congrArg F (he e))).symm
    _≤∑l,F (y l):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>hF0 _)
    _≤B:=hB y hy

theorem selected_sum_bound [Fintype E](G:ActualRestrictedGroups k ρ E)
    (F:Spatial 1→ℝ)(hF0:∀x,0≤F x){B:ℝ}
    (hB:∀x:(Fin k→Bool)→Spatial 1,(∀e,x e∈actualSpatialGroup ρ e)→(∑e,F (x e))≤B)
    (x:E→Spatial 1)(hx:∀e,x e∈G.group e):(∑e,F (x e))≤B:=
  G.selected_parent_sum_bound F hF0 hB x (fun e=>G.subset e (hx e))

/-- The full original group cover also covers every selected compact
subgroup. Centers remain in its original parent group for exact
cross-label Gaussian summation. -/
theorem selected_sqrt_cover (G:ActualRestrictedGroups k ρ E)(hk:0<k)(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)
    {r:ℝ}(hr:0<r)(hr1:r≤1)(e:E):
    ∃S:Finset (Spatial 1),↑S⊆actualSpatialGroup ρ (G.label e)∧S.Nonempty∧
      (S.card:ℝ)≤4*r^(-1/16:ℝ)∧∀x∈G.group e,∃c∈S,dist x c≤√r:=by
  obtain ⟨S,hS,hSn,hSc,hCov⟩:=actual_spatial_group_sqrt_cover hk hρ hSmall hr hr1 (G.label e)
  exact ⟨S,hS,hSn,hSc,fun x hx=>hCov x (G.subset e hx)⟩

/-- Arbitrary finite selection of full groups. -/
def selectedFull (hρ:0<ρ)(hρ1:ρ<1)(i:E↪(Fin k→Bool)):ActualRestrictedGroups k ρ E where
  label:=i
  group e:=actualSpatialGroup ρ (i e)
  compact e:=actualSpatialGroup_compact hρ hρ1 _
  nonempty e:=actualSpatialGroup_nonempty ρ _
  subset _:=Subset.rfl

/-- True contact set of chosen representatives, without the rest of
any group. -/
def representatives (i:E↪(Fin k→Bool))(x:E→Spatial 1)
    (hx:∀e,x e∈actualSpatialGroup ρ (i e)):ActualRestrictedGroups k ρ E where
  label:=i
  group e:={x e}
  compact _:=isCompact_singleton
  nonempty e:=⟨x e,rfl⟩
  subset e:=by intro y hy;rw [mem_singleton_iff.mp hy];exact hx e

/-- Sibling groups share the same prefix, differing only at the last
binary digit. No mixed-label identification. -/
def siblingEmbedding (parent:Fin k→Bool):Bool↪(Fin (k+1)→Bool) where
  toFun b:=Fin.lastCases b parent
  inj' b c h:=by
    have he:=congrFun h (Fin.last k)
    simpa using he

/-- Receiver for a genuinely finite contact of this selected carrier.
Each trajectory has exactly one output label. -/
lemma hitTest_sum_labels [Fintype E][Nonempty E](G:ActualRestrictedGroups k ρ E)(hρ:0<ρ)(hρ3:ρ≤1/3)
    (Ω:Set (SpaceTime 1))(s:ℝ)(x:Spatial 1)(g:ℝ→ℝ≥0∞)(p:SpatialPath 1):
    fullGroupHitTest Ω G.carrier s x g p=∑e:E,fullGroupHitTest Ω (G.group e) s x g p:=by
  classical
  let τ:=exitTime .forward Ω (x,timeMake s) p
  let y:=(exitPoint .forward Ω (x,timeMake s) p).1
  unfold fullGroupHitTest
  change (if τ≠⊤∧y∈G.carrier then g (s+τ.toReal) else 0)=
    ∑e:E,if τ≠⊤∧y∈G.group e then g (s+τ.toReal) else 0
  by_cases hf:τ≠⊤
  · by_cases hy:y∈G.carrier
    · let e:=G.outputLabel y
      have he:y∈G.group e:=G.outputLabel_mem hy
      rw [if_pos ⟨hf,hy⟩,sum_eq_single e]
      · rw [if_pos ⟨hf,he⟩]
      · intro f hfU hfe
        rw [if_neg (fun h=>Set.disjoint_left.mp (G.group_disjoint hρ hρ3 hfe) h.2 he)]
      · simp
    · rw [if_neg (fun h=>hy h.2)]
      exact (sum_eq_zero fun e _=>if_neg (fun h=>hy (G.group_subset_carrier e h.2))).symm
  · simp [hf]

end ActualRestrictedGroups
end Caloric.Actual
