import R157.CenteredResidues
import Mathlib.MeasureTheory.Group.MeasurableEquiv
namespace R157
open Set Filter Real Finset MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}

lemma translate_measurableEmbedding (v:X d):MeasurableEmbedding (fun x:X d=>x+v):=
  (MeasurableEquiv.addRight v).measurableEmbedding
lemma translate_image_measure (v:X d){S:Set (X d)}(hS:MeasurableSet S):
    volume ((fun x:X d=>x+v) '' S)=volume S:=by
  have hM:MeasurableSet ((fun x:X d=>x+v) '' S):=(translate_measurableEmbedding v).measurableSet_image.mpr hS
  have hp:= (measurePreserving_add_right (volume:Measure (X d)) v).measure_preimage hM.nullMeasurableSet
  rw [Set.preimage_image_eq _ (show Function.Injective (fun x:X d=>x+v) from fun x y h=>add_right_cancel h)] at hp
  exact hp.symm

/-- A countable translation-by-pieces map preserves the volume of
every measurable subset on which it is injective. -/
theorem piecewise_translation_image {I:Type*}[Countable I][MeasurableSpace I][MeasurableSingletonClass I]
    (v:I→X d)(k:X d→I)(hk:Measurable k)(S:Set (X d))(hS:MeasurableSet S)
    (hInj:Set.InjOn (fun x=>x+v (k x)) S):
    MeasurableSet ((fun x=>x+v (k x)) '' S)∧volume ((fun x=>x+v (k x)) '' S)=volume S:=by
  let S₀:=fun i:I=>S ∩ k⁻¹' {i}
  let T:=fun i:I=>(fun x:X d=>x+v i) '' S₀ i
  have hmS:∀i,MeasurableSet (S₀ i):=fun i=>hS.inter (hk (measurableSet_singleton _))
  have hmT:∀i,MeasurableSet (T i):=fun i=>(translate_measurableEmbedding (v i)).measurableSet_image.mpr (hmS i)
  have hS_dis:Pairwise (fun i j=>Disjoint (S₀ i) (S₀ j)):=by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.2.symm.trans hy.2)
  have hT_dis:Pairwise (fun i j=>Disjoint (T i) (T j)):=by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,hxy⟩ ⟨z,hz,hzy⟩
    have h1:k x=i:=hx.2
    have h2:k z=j:=hz.2
    have H:x=z:=hInj hx.1 hz.1 (by simpa [h1,h2] using hxy.trans hzy.symm)
    exact hij (h1.symm.trans (congrArg k H |>.trans h2))
  have hs:S=⋃i,S₀ i:=by
    ext x
    constructor
    · exact fun hx=>Set.mem_iUnion.mpr ⟨k x,hx,rfl⟩
    · rintro h
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp h
      exact hi.1
  have ht:((fun x=>x+v (k x)) '' S)=⋃i,T i:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Set.mem_iUnion.mpr ⟨k x,x,⟨hx,rfl⟩,rfl⟩
    · rintro hy
      obtain ⟨i,x,hx,hxy⟩:=Set.mem_iUnion.mp hy
      have H:k x=i:=hx.2
      exact ⟨x,hx.1,by simpa [H] using hxy⟩
  rw [ht]
  refine ⟨MeasurableSet.iUnion hmT,?_⟩
  rw [measure_iUnion hT_dis hmT,hs,measure_iUnion hS_dis hmS]
  exact tsum_congr (fun i=>translate_image_measure (v i) (hmS i))

lemma residue_measurable_image_measure {S:Set (X d)}(hS:MeasurableSet S)(hI:Set.InjOn residue S):
    MeasurableSet (residue '' S)∧volume (residue '' S)=volume S:=by
  have he:residue=(fun x:X d=>x+(-latticeVec (residueIndex x))):=by funext x;rw [residue,sub_eq_add_neg]
  rw [he] at hI ⊢
  exact piecewise_translation_image (fun k:ZVec d=>-latticeVec k) residueIndex residueIndex_measurable S hS hI
end
end R157
