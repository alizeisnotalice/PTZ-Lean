import R411.ChanGeometryBridge
import R411.ArrangementActual
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2900000

lemma chanVertexWeight_subtype {d:ℕ} {H:Type} [Fintype H] (S:Finset H)
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w:H→ℝ) (hw:∀ h,0   ≤   w h) :
    chanVertexWeight (a ∘ (Subtype.val : ↥S→H)) (c ∘ Subtype.val) C (w ∘ Subtype.val)  ≤  
    chanVertexWeight a c C w := by
  classical
  unfold chanVertexWeight
  let E:(Fin d→↥S) ↪ (Fin d→H) := ⟨fun g=>Subtype.val ∘ g,by
    intro x y h
    funext j
    exact Subtype.ext (congrFun h j)⟩
  let f (g:Fin d→H):ℝ := if ∃ x∈interior C,chanVertexPoint a c g=some x then ∏ j,w (g j) else 0
  have H : (∑ g∈(Finset.univ.map E),f g) ≤ ∑ g:Fin d→H,f g :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _=>by
      dsimp[f]; split_ifs
      · exact Finset.prod_nonneg (fun j _=>hw _)
      · exact le_rfl)
  rw [Finset.sum_map] at H
  exact H

/-- Actual strict chart crossings of a child subset of a closed simplex
are among the strict-sign vertex crossings. -/
lemma chanCrossMask_memSignCross {d k:ℕ} {H:Type} [Fintype H]
    (a:H→DVec d) (c:H→ℝ) (p:Fin k→DVec d) (C:Set (DVec d))
    (hC:C⊆convexHull ℝ (range p)) (h:H)
    (hc:actualChartFrequency (c h) (a h)∈actualCrossMask C) :
    h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) (fun j=>actualChartDirection (p j)) := by
  have H := chanCrossMask_simplex_subset p hC hc
  apply Finset.mem_filter.mpr
  simpa only [Finset.mem_univ,true_and,←actualChartEval_eq_inner] using H

def chanArrangementConstant (d F:ℕ) : ℝ :=
    (2:ℝ)^d*(1+(d:ℝ)*F*(max 1 (F:ℝ))^(d-1))

lemma chanArrangementCount_simple {d N F:ℕ} (X:ℝ) (hX:0  ≤  X) :
    (2:ℝ)^d*(X+(d:ℝ)*F*((N:ℝ)+F)^(d-1))  ≤  
      chanArrangementConstant d F*(X+((N:ℝ)+1)^(d-1)) := by
  let T:ℝ := max 1 (F:ℝ)
  have hT1:1  ≤  T:=le_max_left _ _
  have hTF:(F:ℝ)  ≤  T:=le_max_right _ _
  have hN : (N:ℝ)+F  ≤  T*((N:ℝ)+1) := by
    have H:=mul_le_mul_of_nonneg_right hT1 (Nat.cast_nonneg (α:=ℝ) N)
    nlinarith
  have HP:=pow_le_pow_left₀ (show 0  ≤  (N:ℝ)+F by positivity) hN (d-1)
  rw [mul_pow] at HP
  let D:ℝ:=(d:ℝ)*F*T^(d-1)
  have hD:0  ≤  D:=by dsimp[D];positivity
  unfold chanArrangementConstant
  change (2:ℝ)^d*(X+(d:ℝ)*F*((N:ℝ)+F)^(d-1))  ≤  (2:ℝ)^d*(1+D)*(X+((N:ℝ)+1)^(d-1))
  have H:=mul_le_mul_of_nonneg_left HP (show 0  ≤  (d:ℝ)*F by positivity)
  have HH : X+(d:ℝ)*F*((N:ℝ)+F)^(d-1)  ≤  (1+D)*(X+((N:ℝ)+1)^(d-1)) := by
    have H1 : (d:ℝ)*F*((N:ℝ)+F)^(d-1) ≤ D*((N:ℝ)+1)^(d-1) := by
      convert H using 1 <;> dsimp[D] <;> ring
    nlinarith only [H1,mul_nonneg hD hX,pow_nonneg (show 0  ≤  (N:ℝ)+1 by positivity) (d-1)]
  exact (mul_le_mul_of_nonneg_left HH (by positivity : 0  ≤  (2:ℝ)^d)).trans_eq (by ring)

/-- Relabeling a sample does not change its actual ordered sampled-vertex
moment. -/
lemma chanSampleVertexWeight_relabel {d N:ℕ} {H:Type} (a:H→DVec d) (c:H→ℝ)
    (C:Set (DVec d)) (x:Fin N→H) :
    chanSampleVertexWeight (a ∘ x) (c ∘ x) C (id:Fin N→Fin N)=chanSampleVertexWeight a c C x := by
  unfold chanSampleVertexWeight chanVertexIndicator chanVertexPoint
  rfl

/-- Complete X-sensitive net/arrangement on a bounded full-dimensional
parent. Each actual simplex has bounded total weight of *all* strict
crossing hyperplanes. The parent crossing mass, not global total mass,
occurs in the lower-dimensional term. -/
theorem chanLocalCut_exists {r F b m:ℕ} {H:Type} [Fintype H]
    (hd:2  ≤  r+1) (hb:0 < b) (hm:r+1  ≤  m)
    (hGrowth:∀ N  ≤  b,8*chanPatternCap (r+2) (r+2) N  ≤  2^m)
    (hKb:chanArrangementConstant (r+1) F  ≤  (b:ℝ)/4)
    (a:H→DVec (r+1)) (c:H→ℝ) (w:H→ℝ) (hw:∀ h,0 < w h)
    (P:Fin F→DVec (r+1)) (e:Fin F→ℝ)
    (hP:∀ j,P j≠0) (hInt:(interior (geometryPolytope P e)).Nonempty)
    (R:ℝ) (hBound:∀ x∈geometryPolytope P e,‖x‖  ≤  R) :
    ∃ (M:ℕ) (η:Fin M→Fin (r+2)→DVec (r+1)),
      (M:ℝ)  ≤  (b:ℝ)/4 ∧
      (∀ i,AffineIndependent ℝ (η i)) ∧
      (∀ i,convexHull ℝ (range (η i))⊆geometryPolytope P e) ∧
      ((⋃ i,convexHull ℝ (range (η i)))=geometryPolytope P e) ∧
      (∀ i j,i≠j→Disjoint (interior (convexHull ℝ (range (η i)))) (interior (convexHull ℝ (range (η j))))) ∧
      (∀ i,(∑ h∈Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask (convexHull ℝ (range (η i)))),w h)  ≤  
        16*(m:ℝ)*(chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F)*
          (chanVertexWeight a c (geometryPolytope P e) w)^(((r+1:ℕ):ℝ)⁻¹)+
        chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)*
          (∑ h∈Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask (geometryPolytope P e)),w h))) := by
  classical
  let C:=geometryPolytope P e
  let S:=Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask C)
  let K:=chanArrangementConstant (r+1) F
  let A:↥S→DVec (r+1):=a ∘ Subtype.val
  let c':↥S→ℝ:=c ∘ Subtype.val
  let w':↥S→ℝ:=w ∘ Subtype.val
  let X:=chanVertexWeight a c C w
  let V:=chanVertexCoeff (r+1) b K*X^(((r+1:ℕ):ℝ)⁻¹)+
        chanBoundaryCoeff (r+1) b K*(∑ h∈S,w h)
  have hK:0 < K:=by dsimp[K,chanArrangementConstant];positivity
  have hX:0  ≤  X:=chanVertexWeight_nonneg _ _ _ _ (fun h=>(hw h).le)
  have hW : 0  ≤  ∑ h∈S,w h := Finset.sum_nonneg (fun h _=>(hw h).le)
  have hV:0  ≤  V:=by dsimp[V,chanBoundaryCoeff,chanVertexCoeff]; positivity
  by_cases hS:S.Nonempty
  · letI:Nonempty ↥S:=⟨⟨hS.choose,hS.choose_spec⟩⟩
    obtain ⟨N,x,hCost,hNet⟩:=chanLocalWeightedNet (k:=r+2) hd hb hm hGrowth K hK hKb A c' C w' (fun h=>hw h.val)
    obtain ⟨M,η,hM,hAI,hSub,hCover,hDisj,hNo⟩:=
      Arrangement.actualArrangement_counted (A ∘ x) (c' ∘ x) P e hP hInt R hBound
    have hM' : (M:ℝ)  ≤  (b:ℝ)/4 := by
      rw [chanSampleVertexWeight_relabel] at hM
      exact hM.trans ((chanArrangementCount_simple _ (chanSampleVertexWeight_nonneg A c' C x)).trans hCost)
    refine ⟨M,η,hM',hAI,hSub,hCover,hDisj,?_⟩
    intro i
    let z (j:Fin (r+2)):=actualChartDirection (η i j)
    have hNo' : ∀ j,x j∉chanSimplexSignCross (fun h=>actualChartFrequency (c' h) (A h)) z := by
      intro j hj
      obtain ⟨⟨l,hl⟩,⟨t,ht⟩⟩:=(Finset.mem_filter.mp hj).2
      change 0 < inner ℝ (actualChartFrequency (c' (x j)) (A (x j))) (actualChartDirection (η i l)) at hl
      change inner ℝ (actualChartFrequency (c' (x j)) (A (x j))) (actualChartDirection (η i t)) < 0 at ht
      rw [←actualChartEval_eq_inner,actualChartEval_frequency] at hl ht
      exact hNo i j ⟨η i l,subset_convexHull ℝ _ (mem_range_self l),η i t,subset_convexHull ℝ _ (mem_range_self t),hl,ht⟩
    let L:=chanSimplexSignCross (fun h=>actualChartFrequency (c' h) (A h)) z
    let G := Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask (convexHull ℝ (range (η i))))
    have hG : G⊆S := by
      intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,chanCrossMask_mono (hSub i) (Finset.mem_filter.mp hh).2⟩
    have hSum : (∑ h∈G,w h)  ≤  ∑ h∈L,w' h := by
      rw [←Finset.sum_coe_sort G w]
      let E:↥G ↪ ↥S := ⟨fun h=>⟨h.val,hG h.property⟩,by
        intro h g he;exact Subtype.ext (congrArg (fun x:↥S=>x.val) he)⟩
      have hsub : Finset.univ.map E⊆L := by
        intro h hh
        obtain ⟨g,hg,rfl⟩:=Finset.mem_map.mp hh
        exact chanCrossMask_memSignCross A c' (η i) _ (Subset.refl _) (E g) (Finset.mem_filter.mp g.property).2
      have H := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=w') (fun h _ _=>(hw h.val).le)
      rw [Finset.sum_map] at H
      exact H
    have hV' : chanVertexWeight A c' C w'  ≤  X := chanVertexWeight_subtype S a c C w (fun h=>(hw h).le)
    have hSW : (∑ h:↥S,w' h)=∑ h∈S,w h := by exact Finset.sum_coe_sort S w
    refine hSum.trans ((hNet z hNo').trans ?_)
    rw [hSW]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (chanVertexWeight_nonneg A c' C w' (fun h=>(hw h.val).le)) hV' (by positivity))
      (by unfold chanVertexCoeff;positivity)) _) (by positivity)
  · let A0 : Fin 0→DVec (r+1):=Fin.elim0
    let c0 : Fin 0→ℝ:=Fin.elim0
    obtain ⟨M,η,hM,hAI,hSub,hCover,hDisj,hNo⟩:=
      Arrangement.actualArrangement_counted A0 c0 P e hP hInt R hBound
    have hZ:chanSampleVertexWeight A0 c0 C (id:Fin 0→Fin 0)=0 := by
      unfold chanSampleVertexWeight
      letI:IsEmpty (Fin (r+1) ↪ Fin 0):=⟨fun f=>Fin.elim0 (f 0)⟩
      simp
    have hM' : (M:ℝ)  ≤  (b:ℝ)/4 := by
      refine hM.trans ((chanArrangementCount_simple _ (chanSampleVertexWeight_nonneg A0 c0 C id)).trans ?_)
      simpa [hZ,K] using hKb
    refine ⟨M,η,hM',hAI,hSub,hCover,hDisj,?_⟩
    intro i
    have hE : (Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask (convexHull ℝ (range (η i)))):Finset H)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro h hh
      apply hS
      exact ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,chanCrossMask_mono (hSub i) (Finset.mem_filter.mp hh).2⟩⟩
    rw [hE,Finset.sum_empty]
    exact mul_nonneg (by positivity) hV

end
end R411
