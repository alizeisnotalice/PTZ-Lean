import R366.ActualLattice
import R366.SupercriticalTheta
namespace R366
open Set Complex MeasureTheory
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 300000

lemma uniqueness_reindex {H J J':Type*}[AddCommGroup H][Module ℂ H]
    (T:H→J→ℂ)(e:J'≃J):uniquenessSet (fun f k=>T f (e k))=uniquenessSet T:=by
  ext f
  change (∀ h,(∀ k,‖T h (e k)‖=‖T f (e k)‖)→PhaseEquiv f h)↔_
  constructor
  · intro H h hh
    exact H h (fun k=>hh (e k))
  · intro H h hh
    exact H h (fun k=>by obtain ⟨i,rfl⟩:=e.surjective k;exact hh i)

lemma dominant_reindex {J J':Type*}(c:J→ℂ)(e:J'≃J)(j:J'):
    DominantAt (fun k=>c (e k)) j↔DominantAt c (e j):=by
  let E:{k:J' // k≠j}≃{k:J // k≠e j}:=
   { toFun:=fun k=>⟨e k,fun h=>k.property (e.injective h)⟩
     invFun:=fun k=>⟨e.symm k,fun h=>k.property (by simpa using congrArg e h)⟩
     left_inv:=fun k=>by ext; simp
     right_inv:=fun k=>by ext; simp }
  unfold DominantAt
  constructor
  · rintro ⟨h,h'⟩
    have hs:Summable (fun k:{k:J // k≠e j}=>‖c k‖):=E.summable_iff.mp h
    exact ⟨hs,h'.trans (E.tsum_eq (fun k:{k:J // k≠e j}=>‖c (k:J)‖))⟩
  · rintro ⟨h,h'⟩
    exact ⟨E.summable_iff.mpr h,h'.trans (E.tsum_eq (fun k:{k:J // k≠e j}=>‖c (k:J)‖)).symm⟩

def negFirstIndex : Z2≃Z2 where
  toFun:=fun k=>(k.1,-k.2)
  invFun:=fun k=>(k.1,-k.2)
  left_inv:=by intro k; simp
  right_inv:=by intro k; simp

lemma latticeSamples_neg_col (C:ℂ){γ:ℂ}(hg:0<γ.re)(a b c d:ℝ):
    latticeSamples C hg (planeMatrix (-a) b (-c) d)=
      fun f k=>latticeSamples C hg (planeMatrix a b c d) f (negFirstIndex k) :=by
  funext f k
  unfold latticeSamples latticeIndex planeMatrix negFirstIndex
  simp

/-- The critical classification for both orientations of every planar
full-rank lattice of covolume one. Indexing gives each lattice point exactly once. -/
theorem critical_actual_lattice_abs {a b c d:ℝ}(hdet:|a*d-b*c|=1)
    {C γ:ℂ}(hC:C≠0)(hg:0<γ.re):
    let S:=latticeSamples C hg (planeMatrix a b c d)
    IsClosed (uniquenessSet S) ∧ IsNowhereDense (uniquenessSet S) ∧
      (0:SignalL2)∈uniquenessSet S ∧ (∃ f:SignalL2,f≠0 ∧ f∈uniquenessSet S) ∧
      ∀ f, f∈uniquenessSet S↔∃ j,DominantAt (S f) j :=by
  by_cases hp:0≤a*d-b*c
  · exact critical_actual_lattice (by rwa [abs_of_nonneg hp] at hdet) hC hg
  · have hn:a*d-b*c<0:=lt_of_not_ge hp
    have he:(-a)*d-b*(-c)=1:=by rw [abs_of_neg hn] at hdet;linarith
    obtain ⟨hc,hnd,h0,hnz,hD⟩:=critical_actual_lattice he hC hg
    let T:=latticeSamples C hg (planeMatrix a b c d)
    have h:=latticeSamples_neg_col C hg a b c d
    change IsClosed (uniquenessSet T) ∧ IsNowhereDense (uniquenessSet T) ∧
      (0:SignalL2)∈uniquenessSet T ∧ (∃ f:SignalL2,f≠0 ∧ f∈uniquenessSet T) ∧
      ∀ f, f∈uniquenessSet T↔∃ j,DominantAt (T f) j
    rw [h,uniqueness_reindex] at hc hnd h0 hnz
    refine ⟨hc,hnd,h0,hnz,fun f=>?_⟩
    rw [h,uniqueness_reindex] at hD
    rw [hD]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨negFirstIndex j,(dominant_reindex (T f) negFirstIndex j).mp hj⟩
    · rintro ⟨j,hj⟩
      obtain ⟨j,rfl⟩:=negFirstIndex.surjective j
      exact ⟨j,(dominant_reindex (T f) negFirstIndex j).mpr hj⟩

def latticeSampleLinear (C:ℂ){γ:ℂ}(hg:0<γ.re)(A:Plane→Plane):SignalL2→ₗ[ℂ] (Z2→ℂ) :=
  LinearMap.pi (fun k=> (innerSL ℂ (realGaborAtom C hg (A (latticeIndex k)).1 (A (latticeIndex k)).2)).toLinearMap)

lemma sampleLinear_apply (C:ℂ){γ:ℂ}(hg:0<γ.re)(A:Plane→Plane)(f:SignalL2)(k:Z2):
    latticeSampleLinear C hg A f k=latticeSamples C hg A f k:=rfl

/-- The supercritical conclusion for every full-rank real lattice basis,
proved by a genuine nonzero L² signal with all actual Gabor samples zero. -/
theorem supercritical_actual_lattice {a b c d:ℝ}(hdet:1<a*d-b*c)
    {C γ:ℂ}(hC:C≠0)(hg:0<γ.re):
    uniquenessSet (latticeSamples C hg (planeMatrix a b c d))=∅:=by
  let s:=Real.sqrt (a*d-b*c)
  have hs:1<s:=by dsimp[s];exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using hdet)
  have hss:a*d-b*c=s^2:=(Real.sq_sqrt (by linarith)).symm
  obtain ⟨C',γ',hC',hg',U,H⟩:=lattice_to_square (show 0<s by linarith) hss hC hg
  obtain ⟨u,hu,hZero⟩:=actual_supercritical_square_null hC' hg' hs
  let v:=U.symm u
  have hv:v≠0:=by intro h;apply hu;simpa [v] using congrArg U h
  have hvZ:∀ k,latticeSamples C hg (planeMatrix a b c d) v k=0:=by
    intro k
    apply norm_eq_zero.mp
    rw [H]
    simp only [v,U.apply_symm_apply]
    unfold latticeSamples scalePlane latticeIndex
    rw [hZero (-k.2) k.1,norm_zero]
  exact supercritical_uniquenessSet_empty (latticeSampleLinear C hg (planeMatrix a b c d)) ⟨v,hv,hvZ⟩

theorem supercritical_actual_lattice_abs {a b c d:ℝ}(hdet:1 < |a*d-b*c|)
    {C γ:ℂ}(hC:C≠0)(hg:0<γ.re):
    uniquenessSet (latticeSamples C hg (planeMatrix a b c d))=∅:=by
  by_cases hp:0≤a*d-b*c
  · exact supercritical_actual_lattice (by rwa [abs_of_nonneg hp] at hdet) hC hg
  · have hn:a*d-b*c<0:=lt_of_not_ge hp
    have he:1<(-a)*d-b*(-c):=by rw [abs_of_neg hn] at hdet;linarith
    have H:=supercritical_actual_lattice he hC hg
    rw [latticeSamples_neg_col,uniqueness_reindex] at H
    exact H

end
end R366
