import R339.CSWZWeightedSpreadZoom
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def clusterFiber {I J:Type*}(F:Finset I)(f:I→J)(v:J):Finset I:=F.filter fun i=> f i=v

def clusterMass {I J:Type*}(F:Finset I)(f:I→J)(w:I→ℝ)(v:J):ℝ:=∑i∈clusterFiber F f v,w i

def RestrictedSpreadAt {I J:Type*}{k m:ℕ}(j n:ℕ)(cells:I→Set (Param (k*m)))(F:Finset I)(label:I→J)
    (w:I→ℝ)(v:J)(γ C:ℝ):Prop:=
  ∀T⊆clusterFiber F label v,∀l:ℕ,
    (∀x∈indexedCellUnion cells T,l ≤ ((literalSingularScales (indexedCellUnion cells T) x j γ).filter fun i=> n ≤ i).card)→
      (∑i∈T,w i) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*clusterMass F label w v

lemma literal_zoom_count_ge_filtered {k m j n:ℕ}(S:Set (Param (k*m)))(c x:Param (k*m))(γ:ℝ)(hn:n ≤ j):
    (literalSingularScales (affineGridMap (dyScale n)⁻¹ c '' S) (affineGridMap (dyScale n)⁻¹ c x) (j-n) γ).card ≤ 
      ((literalSingularScales S x j γ).filter fun i=> n ≤ i).card:=by
  let f:=affineGridMap (dyScale n)⁻¹ c
  let U:=literalSingularScales (f '' S) (f x) (j-n) γ
  have hInj:Function.Injective (fun i:ℕ=> n+i):=fun _ _ h=> Nat.add_left_cancel h
  have hSub:U.image (fun i=> n+i)⊆(literalSingularScales S x j γ).filter (fun i=> n ≤ i):=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),?_⟩,by omega⟩
    have hR:(dyScale n)⁻¹*dyScale (n+i)=dyScale i:=by
      rw [dyScale_mul]
      field_simp [(dyScale_pos n).ne']
    rw [←hR] at hS
    exact literal_affine_pullback (inv_pos.mpr (dyScale_pos n)) S c x (dyScale (n+i)) γ (dyScale_pos _) hS
  exact (Finset.card_image_of_injective U hInj).symm.le.trans (Finset.card_le_card hSub)

theorem restrictedSpread_zoom {I J:Type*}{k m j n:ℕ}(cells:I→Set (Param (k*m)))(F:Finset I)(label:I→J)
    (w:I→ℝ)(v:J)(γ C:ℝ)(c:Param (k*m))(hn:n ≤ j)(hM:0 < clusterMass F label w v)
    (H:RestrictedSpreadAt j n cells F label w v γ C):
    WeightedIndexedLiteralSpread (j-n) (fun i=> affineGridMap (dyScale n)⁻¹ c '' cells i) (clusterFiber F label v)
      (fun i=> w i/clusterMass F label w v) γ C:=by
  intro U hU l hS
  rw [←Finset.sum_div]
  apply (div_le_iff₀ hM).mpr
  apply H U hU l
  intro x hx
  have H1:=hS (affineGridMap (dyScale n)⁻¹ c x) (by rw [indexedCellUnion_image];exact ⟨x,hx,rfl⟩)
  rw [indexedCellUnion_image] at H1
  exact H1.trans (literal_zoom_count_ge_filtered _ c x γ hn)

lemma indexedCellUnion_mono {I:Type*}{d:ℕ}{cells:I→Set (Param d)}{U T:Finset I}(h:U⊆T):
    indexedCellUnion cells U⊆indexedCellUnion cells T:=by
  intro x hx
  obtain ⟨i,hx⟩:=Set.mem_iUnion.mp hx
  obtain ⟨hi,hx⟩:=Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨h hi,hx⟩⟩

lemma literal_singular_locality {k m:ℕ}{S T:Set (Param (k*m))}{x:Param (k*m)}{r γ:ℝ}
    (h:∀y∈T,euclideanDist y x < r→y∈S)(hS:LiteralSingular S x r γ):LiteralSingular T x r γ:=by
  obtain ⟨a,b,u,ha,hb,H⟩:=hS
  exact ⟨a,b,u,ha,hb,fun y hy hyR=> H y (h y hy hyR) hyR⟩

lemma clusters_disjoint {I J:Type*}(F:Finset I)(label:I→J){v v':J}(h:v≠v'):
    Disjoint (clusterFiber F label v) (clusterFiber F label v'):=by
  rw [Finset.disjoint_left]
  intro i hi hi'
  exact h (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hi').2)

lemma cluster_mass_nonneg {I J:Type*}(F:Finset I)(label:I→J)(w:I→ℝ)(hw:∀i∈F,0 ≤ w i)(v:J):
    0 ≤ clusterMass F label w v:=Finset.sum_nonneg fun i hi=> hw i (Finset.mem_filter.mp hi).1

/-- Exact bad-cluster mass bound for each fixed singular-scale count
and mutually separated coarse-label family. Finite source measure and
the actual local-to-union singular witnesses are retained. -/
theorem bad_cluster_fixed_count {I J:Type*}{k m j n l:ℕ}
    (cells:I→Set (Param (k*m)))(F:Finset I)(label:I→J)(w:I→ℝ)(V:Finset J)(σ:J→Finset I)(γ C C':ℝ)
    (hC':0 < C')(hV:∀v∈V,σ v⊆clusterFiber F label v)
    (hSep:∀v∈V,∀v'∈V,v≠v'→∀i∈σ v,∀i'∈σ v',∀x∈cells i,∀y∈cells i',dyScale n ≤ dist x y)
    (hSing:∀v∈V,∀x∈indexedCellUnion cells (σ v),l ≤ ((literalSingularScales (indexedCellUnion cells (σ v)) x j γ).filter fun i=> n ≤ i).card)
    (hBig:∀v∈V,C'*(2:ℝ)^(-γ*(l:ℝ))*clusterMass F label w v ≤ ∑i∈σ v,w i)
    (hSpread:WeightedIndexedLiteralSpread j cells F w γ C):
    ∑v∈V,clusterMass F label w v ≤ C/C':=by
  let U:=V.biUnion σ
  have hU:U⊆F:=by
    intro i hi
    obtain ⟨v,hv,hi⟩:=Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp (hV v hv hi)).1
  have hSingU:∀x∈indexedCellUnion cells U,l ≤ (literalSingularScales (indexedCellUnion cells U) x j γ).card:=by
    intro x hx
    obtain ⟨i,hx⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hi,hxi⟩:=Set.mem_iUnion.mp hx
    obtain ⟨v,hv,hiv⟩:=Finset.mem_biUnion.mp hi
    have hxv:x∈indexedCellUnion cells (σ v):=Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hiv,hxi⟩⟩
    refine (hSing v hv x hxv).trans (Finset.card_le_card ?_)
    intro r hr
    obtain ⟨hr,hnr⟩:=Finset.mem_filter.mp hr
    obtain ⟨hR,hS⟩:=Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hR,literal_singular_locality ?_ hS⟩
    intro y hy hyR
    obtain ⟨p,hy⟩:=Set.mem_iUnion.mp hy
    obtain ⟨hp,hyp⟩:=Set.mem_iUnion.mp hy
    obtain ⟨v',hv',hpv⟩:=Finset.mem_biUnion.mp hp
    have he:v=v':=by
      by_contra! hne
      have hFar:dyScale n ≤ euclideanDist y x:=(hSep v hv v' hv' hne i hiv p hpv x hxi y hyp).trans (by rw [dist_comm];exact dist_le_euclideanDist _ _)
      exact (hyR.trans_le (dyScale_le _ _ hnr)).not_le hFar
    subst v'
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hpv,hyp⟩⟩
  have hDisj:∀v∈V,∀v'∈V,v≠v'→Disjoint (σ v) (σ v'):=fun v hv v' hv' hne=> 
    (clusters_disjoint F label hne).mono (hV v hv) (hV v' hv')
  have hSum:∑i∈U,w i=∑v∈V,∑i∈σ v,w i:=Finset.sum_biUnion (by intro a ha b hb hne;exact hDisj a ha b hb hne)
  have hBound:=hSpread U hU l hSingU
  rw [hSum] at hBound
  have hL:(C'*(2:ℝ)^(-γ*(l:ℝ)))*(∑v∈V,clusterMass F label w v) ≤ C*(2:ℝ)^(-γ*(l:ℝ)):=by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hBig).trans hBound
  apply (le_div_iff₀ hC').mpr
  apply (mul_le_mul_right (Real.rpow_pos_of_pos (by norm_num:0 < (2:ℝ)) _)).mp
  calc
    _=(C'*(2:ℝ)^(-γ*(l:ℝ)))*(∑v∈V,clusterMass F label w v):=by ring
    _ ≤ _:=hL

end
end R339.CSWZ
