import R324.ActualRadialGrid
namespace R324
open MeasureTheory Set Filter Finset Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]
attribute [local irreducible] radialGridN radialGrid

abbrev PositiveSample (N:ℕ):Type:={r:Time N→ℝ // Monotone r∧∀i,0<r i}

def allPositiveVariationSq (a:ℝ→E)(q:ℝ):ℝ≥0∞:=
  ⨆N:ℕ,⨆r:PositiveSample N,(finiteVariationPower (fun i=>a (r.val i)) q)^(2/q)
def allPositiveJumpCount (a:ℝ→E)(lam:ℝ):ℝ≥0∞:=
  ⨆N:ℕ,⨆r:PositiveSample N,(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)
def allPositiveMaxSq (a:ℝ→E):ℝ≥0∞:=
  ⨆u:{u:ℝ // 0<u},⨆v:{v:ℝ // 0<v},ENNReal.ofReal (‖a u-a v‖^2)

def gridVariationSq (a:ℝ→E)(q:ℝ)(m:ℕ):ℝ≥0∞:=
  (finiteVariationPower (fun i=>a (radialGrid m i)) q)^(2/q)
def gridJumpCount (a:ℝ→E)(lam:ℝ)(m:ℕ):ℝ≥0∞:=
  (finiteJumpCount (fun i=>a (radialGrid m i)) lam:ℝ≥0∞)
def pathDiameterSq (a:Time N→E):ℝ≥0∞:=
  Finset.univ.sup (fun p:Interval N=>ENNReal.ofReal (‖a p.1-a p.2‖^2))
lemma pathDiameterSq_ge (a:Time N→E)(i j:Time N):
    ENNReal.ofReal (‖a i-a j‖^2)≤pathDiameterSq a:=
  Finset.le_sup (f:=fun p:Interval N=>ENNReal.ofReal (‖a p.1-a p.2‖^2)) (Finset.mem_univ (i,j))
def gridMaxSq (a:ℝ→E)(m:ℕ):ℝ≥0∞:=pathDiameterSq (fun i:Time (radialGridN m)=>a (radialGrid m i))
lemma gridMaxSq_ge (a:ℝ→E)(m:ℕ)(i j:Time (radialGridN m)):
    ENNReal.ofReal (‖a (radialGrid m i)-a (radialGrid m j)‖^2)≤gridMaxSq a m:=
  pathDiameterSq_ge (N:=radialGridN m) (fun i=>a (radialGrid m i)) i j

lemma gridVariationSq_mono (a:ℝ→E){q:ℝ}(hq:0<q):Monotone (gridVariationSq a q):=by
  apply monotone_nat_of_le_succ
  intro m
  unfold gridVariationSq
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have he:∀i:Time (radialGridN m),a (radialGrid m i)=a (radialGrid (m+1) (radialGridEmbed m i)):=fun i=>by rw [radialGridEmbed_eq]
  simp_rw [he]
  exact finiteVariationPower_subsequence (fun i=>a (radialGrid (m+1) i)) (radialGridEmbed m) (radialGridEmbed_strictMono m) q
lemma gridJumpCount_mono (a:ℝ→E)(lam:ℝ):Monotone (gridJumpCount a lam):=by
  apply monotone_nat_of_le_succ
  intro m
  unfold gridJumpCount
  have he:∀i:Time (radialGridN m),a (radialGrid m i)=a (radialGrid (m+1) (radialGridEmbed m i)):=fun i=>by rw [radialGridEmbed_eq]
  simp_rw [he]
  exact_mod_cast finiteJumpCount_subsequence (fun i=>a (radialGrid (m+1) i)) (radialGridEmbed m) (radialGridEmbed_strictMono m) lam
lemma gridMaxSq_mono (a:ℝ→E):Monotone (gridMaxSq a):=by
  apply monotone_nat_of_le_succ
  intro m
  unfold gridMaxSq pathDiameterSq
  apply Finset.sup_le
  intro p hp
  have h:=gridMaxSq_ge a (m+1) (radialGridEmbed m p.1) (radialGridEmbed m p.2)
  simp_rw [radialGridEmbed_eq] at h
  exact h

lemma actual_radialGrid_continuous_tendsto (a:ℝ→E)(ha:ContinuousOn a (Set.Ioi 0)){r:ℝ}(hr:0<r):
    Tendsto (fun m=>a (radialGrid m (radialGridApprox m r))) atTop (𝓝 (a r)):=by
  apply (ha r hr).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨radialGridApprox_tendsto hr,Eventually.of_forall fun m=>radialGrid_pos m _⟩

lemma finiteVariationSquared_le_of_path_limit (a:Time N→E)(b:ℕ→Time N→E){q:ℝ}(hq:0<q)
    (h:∀i,Tendsto (fun m=>b m i) atTop (𝓝 (a i)))(B:ℝ≥0∞)
    (hB:∀m,(finiteVariationPower (b m) q)^(2/q)≤B):(finiteVariationPower a q)^(2/q)≤B:=by
  unfold finiteVariationPower
  have hn:((allFamilies N).filter DisjointFamily).Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn (fun S=>∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^q))
  rw [←Finset.sup'_eq_sup hn,he]
  have ht:Tendsto (fun m=>(∑p∈S,ENNReal.ofReal (‖b m p.2-b m p.1‖^q))^(2/q)) atTop
      (𝓝 ((∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^q))^(2/q))):=by
    apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
    exact tendsto_finset_sum _ (fun p hp=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp ((h p.2).sub (h p.1)).norm))
  exact le_of_tendsto ht (Eventually.of_forall fun m=>(ENNReal.rpow_le_rpow
    (finiteVariationPower_ge (a:=b m) (r:=q) (Finset.mem_filter.mp hS).2) (by positivity)).trans (hB m))

/-- All real positive sample lists, not merely dyadic, are exactly
received by the nested finite grids for any continuous radial path. -/
theorem allPositiveVariationSq_eq_grid (a:ℝ→E)(ha:ContinuousOn a (Set.Ioi 0)){q:ℝ}(hq:0<q):
    allPositiveVariationSq a q=⨆m,gridVariationSq a q m:=by
  apply le_antisymm
  · unfold allPositiveVariationSq
    apply iSup_le
    intro N
    apply iSup_le
    intro r
    let b:ℕ→Time N→E:=fun m i=>a (radialGrid m (radialGridApprox m (r.val i)))
    apply finiteVariationSquared_le_of_path_limit _ b hq (fun i=>actual_radialGrid_continuous_tendsto a ha (r.prop.2 i))
    intro m
    refine (ENNReal.rpow_le_rpow (finiteVariationPower_monotone_reindex (fun i=>a (radialGrid m i))
      (fun i=>radialGridApprox m (r.val i)) ((radialGridApprox_mono m).comp r.prop.1) hq) (by positivity)).trans ?_
    exact le_iSup (gridVariationSq a q) m
  · apply iSup_le
    intro m
    unfold allPositiveVariationSq gridVariationSq
    let r:PositiveSample (radialGridN m):=⟨radialGrid m,(radialGrid_strictMono m).monotone,radialGrid_pos m⟩
    exact le_iSup_of_le (radialGridN m) (le_iSup (fun r:PositiveSample (radialGridN m)=>(finiteVariationPower (fun i=>a (r.val i)) q)^(2/q)) r)

theorem allPositiveJumpCount_eq_grid (a:ℝ→E)(ha:ContinuousOn a (Set.Ioi 0)){lam:ℝ}(hlam:0<lam):
    allPositiveJumpCount a lam=⨆m,gridJumpCount a lam m:=by
  apply le_antisymm
  · unfold allPositiveJumpCount
    apply iSup_le
    intro N
    apply iSup_le
    intro r
    let b:ℕ→Time N→E:=fun m i=>a (radialGrid m (radialGridApprox m (r.val i)))
    have h:=finiteJumpCount_eventually_le_of_tendsto b (fun i=>a (r.val i))
      (fun i=>actual_radialGrid_continuous_tendsto a ha (r.prop.2 i)) lam
    have hM:∀m,(finiteJumpCount (b m) lam:ℝ≥0∞)≤⨆m,gridJumpCount a lam m:=by
      intro m
      have hm:=finiteJumpCount_monotone_subsequence (fun i=>a (radialGrid m i))
        (fun i=>radialGridApprox m (r.val i)) ((radialGridApprox_mono m).comp r.prop.1) hlam
      have hh:(finiteJumpCount (b m) lam:ℝ≥0∞)≤gridJumpCount a lam m:=by
        unfold gridJumpCount b
        exact_mod_cast hm
      exact hh.trans (le_iSup _ m)
    obtain ⟨m,hm⟩:=h.exists
    exact (show (finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)≤(finiteJumpCount (b m) lam:ℝ≥0∞) by exact_mod_cast hm).trans (hM m)
  · apply iSup_le
    intro m
    unfold allPositiveJumpCount gridJumpCount
    let r:PositiveSample (radialGridN m):=⟨radialGrid m,(radialGrid_strictMono m).monotone,radialGrid_pos m⟩
    exact le_iSup_of_le (radialGridN m) (le_iSup (fun r:PositiveSample (radialGridN m)=>(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)) r)

theorem allPositiveMaxSq_eq_grid (a:ℝ→E)(ha:ContinuousOn a (Set.Ioi 0)):
    allPositiveMaxSq a=⨆m,gridMaxSq a m:=by
  apply le_antisymm
  · unfold allPositiveMaxSq
    apply iSup_le
    intro u
    apply iSup_le
    intro v
    have hu:=actual_radialGrid_continuous_tendsto a ha u.prop
    have hv:=actual_radialGrid_continuous_tendsto a ha v.prop
    have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hu.sub hv).norm.pow 2)
    exact le_of_tendsto ht (Eventually.of_forall fun m=>(gridMaxSq_ge a m (radialGridApprox m u) (radialGridApprox m v)).trans (le_iSup (gridMaxSq a) m))
  · apply iSup_le
    intro m
    unfold gridMaxSq pathDiameterSq
    apply Finset.sup_le
    intro p hp
    exact le_iSup_of_le ⟨radialGrid m p.1,radialGrid_pos m p.1⟩
      (le_iSup (fun v:{v:ℝ // 0<v}=>ENNReal.ofReal (‖a (radialGrid m p.1)-a v‖^2)) ⟨radialGrid m p.2,radialGrid_pos m p.2⟩)

end
end R324
