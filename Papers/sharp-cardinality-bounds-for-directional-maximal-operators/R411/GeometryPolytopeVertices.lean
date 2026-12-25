import R411.GeometryPolyhedronReceiver
import Mathlib.Analysis.Convex.Caratheodory
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

def geometryActive {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) (x : DVec d) : Finset (Fin F) :=
  Finset.univ.filter (fun i=>c i+inner ℝ (a i) x=0)

def geometryActiveSpan {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) (x : DVec d) : Submodule ℝ (DVec d) :=
  Submodule.span ℝ (a '' (geometryActive a c x : Set (Fin F)))

def geometryVertices {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) : Set (DVec d) :=
  {x | x∈geometryPolytope a c ∧ geometryActiveSpan a c x=⊤}

lemma geometryActive_mem {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) (x : DVec d) (i : Fin F) :
    i∈geometryActive a c x↔c i+inner ℝ (a i) x=0 := by simp [geometryActive]

lemma geometryActive_annihilator {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (x : DVec d) (h : geometryActiveSpan a c x≠⊤) :
    ∃ v : DVec d,v≠0 ∧ ∀ i∈geometryActive a c x,inner ℝ (a i) v=0 := by
  let U := geometryActiveSpan a c x
  have hU : Uᗮ ≠ ⊥ := fun hh=>h (U.orthogonal_eq_bot_iff.mp hh)
  obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff _).mp hU
  exact ⟨v,hv0,fun i hi=>U.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_image_of_mem a hi)) hv⟩

lemma geometryPolytope_negative_slope {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (R : ℝ) (hR : ∀ x∈geometryPolytope a c,‖x‖≤R)
    (x v : DVec d) (hx : x∈geometryPolytope a c) (hv : v≠0) :
    ∃ i : Fin F,inner ℝ (a i) v<0 := by
  by_contra! H
  have hN : 0<‖v‖ := norm_pos_iff.mpr hv
  have hR0 : 0≤R := (norm_nonneg _).trans (hR x hx)
  let t := (R+‖x‖+1)/‖v‖
  have ht : 0≤t := by dsimp [t]; positivity
  have hy : x+t•v∈geometryPolytope a c := by
    intro i
    rw [inner_add_right,real_inner_smul_right,← add_assoc]
    exact add_nonneg (hx i) (mul_nonneg ht (H i))
  have Hnorm := norm_sub_le (x+t•v) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at Hnorm
  have hT : t*‖v‖=R+‖x‖+1 := div_mul_cancel₀ _ hN.ne'
  linarith [hR _ hy]

lemma geometryPolytope_step {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (R : ℝ) (hR : ∀ x∈geometryPolytope a c,‖x‖≤R)
    (x v : DVec d) (hx : x∈geometryPolytope a c) (hv : v≠0)
    (hA : ∀ i∈geometryActive a c x,inner ℝ (a i) v=0) :
    ∃ t : ℝ,0<t ∧ x+t•v∈geometryPolytope a c ∧
      geometryActive a c x ⊂ geometryActive a c (x+t•v) := by
  let I : Finset (Fin F) := Finset.univ.filter (fun i=>inner ℝ (a i) v<0)
  obtain ⟨i,hi⟩ := geometryPolytope_negative_slope a c R hR x v hx hv
  have hI : I.Nonempty := ⟨i,by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let f (i : Fin F) := (c i + inner ℝ (a i) x)/(-inner ℝ (a i) v)
  obtain ⟨l,hl,hmin⟩ := I.exists_min_image f hI
  have hneg : inner ℝ (a l) v<0 := (Finset.mem_filter.mp hl).2
  have hmargin : 0<c l+inner ℝ (a l) x := by
    apply lt_of_le_of_ne (hx l)
    intro h
    have HH := hA l ((geometryActive_mem a c x l).mpr h.symm)
    linarith
  have ht : 0<f l := div_pos hmargin (neg_pos.mpr hneg)
  refine ⟨f l,ht,?_,?_⟩
  · intro j
    rw [inner_add_right,real_inner_smul_right,← add_assoc]
    by_cases h : inner ℝ (a j) v<0
    · have H := (le_div_iff₀ (neg_pos.mpr h)).mp (hmin j (by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      linarith
    · exact add_nonneg (hx j) (mul_nonneg ht.le (le_of_not_gt h))
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_,?_⟩
    · intro j hj
      rw [geometryActive_mem,inner_add_right,real_inner_smul_right,hA j hj,mul_zero,add_zero]
      exact (geometryActive_mem a c x j).mp hj
    · intro H
      have H1 : l∈geometryActive a c (x+f l•v) := by
        rw [geometryActive_mem,inner_add_right,real_inner_smul_right]
        have E : f l*(-inner ℝ (a l) v)=c l+inner ℝ (a l) x :=
          div_mul_cancel₀ _ (neg_ne_zero.mpr hneg.ne)
        rw [mul_neg] at E
        linarith
      rw [← H] at H1
      exact hneg.ne (hA l H1)

/-- A bounded finite half-space polytope equals the convex hull of the
points whose active normals span. This is a full proof (not a call to a
polyhedral representation theorem): each nonvertex splits on the
opposite sides of a null-active direction, increasing active count. -/
theorem geometryPolytope_eq_convexHull_vertices {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (R : ℝ) (hR : ∀ x∈geometryPolytope a c,‖x‖≤R) :
    geometryPolytope a c=convexHull ℝ (geometryVertices a c) := by
  apply Subset.antisymm
  · have H (m : ℕ) : ∀ x∈geometryPolytope a c,
          F-(geometryActive a c x).card=m→x∈convexHull ℝ (geometryVertices a c) := by
      induction m using Nat.strong_induction_on with
      | h m IH =>
        intro x hx hm
        by_cases hz : geometryActiveSpan a c x=⊤
        · exact subset_convexHull ℝ _ ⟨hx,hz⟩
        · obtain ⟨v,hv,hA⟩ := geometryActive_annihilator a c x hz
          obtain ⟨s,hs,hx₁,hS₁⟩ := geometryPolytope_step a c R hR x v hx hv hA
          obtain ⟨t,ht,hx₂,hS₂⟩ := geometryPolytope_step a c R hR x (-v) hx
            (neg_ne_zero.mpr hv) (fun i hi=>by rw [inner_neg_right,hA i hi,neg_zero])
          have hcard (z : DVec d) : (geometryActive a c z).card≤F :=
            (Finset.card_le_univ _).trans (by simp)
          have hlt₁ : F-(geometryActive a c (x+s•v)).card < m := by
            have hh := Finset.card_lt_card hS₁
            have h1 := hcard (x+s•v)
            omega
          have hlt₂ : F-(geometryActive a c (x+t•(-v))).card < m := by
            have hh := Finset.card_lt_card hS₂
            have h2 := hcard (x+t•(-v))
            omega
          have h1 := IH _ hlt₁ _ hx₁ rfl
          have h2 := IH _ hlt₂ _ hx₂ rfl
          let p := t/(s+t)
          let q := s/(s+t)
          have hp : 0≤p := div_nonneg ht.le (by positivity)
          have hq : 0≤q := div_nonneg hs.le (by positivity)
          have hpq : p+q=1 := by dsimp [p,q]; field_simp; ring
          have hpqs : p*s=q*t := by dsimp [p,q]; ring
          have H := (convex_convexHull ℝ (geometryVertices a c)) h1 h2 hp hq hpq
          have E : p•(x+s•v)+q•(x+t•(-v))=x := by
            rw [smul_add,smul_add,smul_smul,smul_smul,smul_neg,hpqs]
            calc
              _=(p+q)•x := by rw [add_smul]; abel
              _=x := by rw [hpq,one_smul]
          simpa only [E] using H
    exact fun x hx=>H _ x hx rfl
  · exact convexHull_min (fun x hx=>hx.1) (geometryPolytope_convex _ _)

/-- Distinct vertices have different active-index sets. Thus a polytope
with F half spaces has at most 2^F vertices, even if many constraints
are redundant, tangent or coincident. -/
theorem geometryVertices_active_injective {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) :
    Function.Injective (fun x : geometryVertices a c=>geometryActive a c x.val) := by
  intro x y hxy
  apply Subtype.ext
  have hs : geometryActiveSpan a c x.val=⊤ := x.property.2
  have H : x.val-y.val∈(geometryActiveSpan a c x.val)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,hi,rfl⟩ := hw
      have Hx := (geometryActive_mem a c x.val i).mp hi
      have hi' : i∈geometryActive a c y.val := by
        rw [← show geometryActive a c x.val=geometryActive a c y.val from hxy]
        exact hi
      have Hy := (geometryActive_mem a c y.val i).mp hi'
      rw [inner_sub_right]
      linarith
    | zero => simp
    | add w z hw hz hw' hz' => rw [inner_add_left,hw',hz',add_zero]
    | smul r w hw hw' => rw [real_inner_smul_left,hw',mul_zero]
  rw [hs,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at H
  exact sub_eq_zero.mp H

theorem geometryVertices_finite {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) :
    (geometryVertices a c).Finite :=
by
  letI : Finite (geometryVertices a c) := Finite.of_injective _ (geometryVertices_active_injective a c)
  exact Set.toFinite _

end
end R411
