import R163.ActualTuckerBarycenter

/-! Real l¹ sphere and actual flat octahedral hemisphere subdivisions.
All refined points stay on the sphere, and every simplex has vanishing
mesh as the number of refinements tends to infinity. -/
namespace R163.Actual.Tucker
open Set
open scoped BigOperators
noncomputable section

abbrev Space (d:ℕ) := Fin d→ℝ

def L1Sphere (d:ℕ) : Set (Space d) := {x|∑ i,|x i|=1}

def axisPoint (d j:ℕ) : Space d := fun i=>if i.val=j then 1 else 0

def Signed (d:ℕ) (σ:Space d) : Prop := ∀ i,σ i=1 ∨ σ i= -1

def FaceRegion {d:ℕ} (σ:Space d) : Set (Space d) :=
  {x|(∀ i,0≤σ i*x i) ∧ ∑ i,σ i*x i=1}

theorem faceRegion_convex {d:ℕ} (σ:Space d) : Convex ℝ (FaceRegion σ) := by
  intro x hx y hy a b ha hb hab
  change (∀ i,0≤σ i*x i) ∧ ∑ i,σ i*x i=1 at hx
  change (∀ i,0≤σ i*y i) ∧ ∑ i,σ i*y i=1 at hy
  change (∀ i,0≤σ i*(a*x i+b*y i)) ∧ ∑ i,σ i*(a*x i+b*y i)=1
  constructor
  · intro i
    nlinarith [mul_nonneg ha (hx.1 i),mul_nonneg hb (hy.1 i)]
  · have he : ∑ i,σ i*(a*x i+b*y i)=a*(∑ i,σ i*x i)+b*(∑ i,σ i*y i) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi; ring
    rw [he,hx.2,hy.2,mul_one,mul_one,hab]

theorem signed_face_abs {d:ℕ} {σ x:Space d} (hs:Signed d σ) (hx:x∈FaceRegion σ) :
    ∀ i,|x i|=σ i*x i := by
  intro i
  have h:=hx.1 i
  rcases hs i with h1|h1
  · rw [h1,one_mul] at h ⊢
    exact abs_of_nonneg h
  · rw [h1,neg_one_mul] at h ⊢
    exact abs_of_nonpos (by linarith)

theorem face_region_sphere {d:ℕ} {σ:Space d} (hs:Signed d σ) :
    FaceRegion σ⊆L1Sphere d := by
  intro x hx
  exact (Finset.sum_congr rfl (fun i _=>signed_face_abs hs hx i)).trans hx.2

theorem faceRegion_neg {d:ℕ} {σ x:Space d} (hx:x∈FaceRegion σ) : -x∈FaceRegion (-σ) := by
  change (∀ i,0≤ -σ i * -x i) ∧ ∑ i,(-σ i)*(-x i)=1
  simpa only [neg_mul_neg] using hx

theorem signed_neg {d:ℕ} {σ:Space d} (hs:Signed d σ) : Signed d (-σ) := by
  intro i
  rcases hs i with h|h <;> simp [Pi.neg_apply,h]

def modifySign {d:ℕ} (σ:Space d) (j:ℕ) : Space d := fun i=>if i.val=j then 1 else σ i

theorem signed_modify {d:ℕ} {σ:Space d} (hs:Signed d σ) (j:ℕ) :
    Signed d (modifySign σ j) := by
  intro i
  by_cases h:i.val=j <;> simp [modifySign,h,hs i]

theorem faceRegion_modify {d:ℕ} {σ x:Space d} (hx:x∈FaceRegion σ) (j:ℕ)
    (h:∀ i:Fin d,i.val=j→x i=0) : x∈FaceRegion (modifySign σ j) := by
  have he : ∀ i,(modifySign σ j i)*x i=σ i*x i := by
    intro i
    by_cases hi:i.val=j
    · simp [h i hi]
    · simp [modifySign,hi]
  exact ⟨fun i=>he i ▸ hx.1 i,(Finset.sum_congr rfl (fun i _=>he i)).trans hx.2⟩

theorem axis_face {d j:ℕ} (hj:j<d) (σ:Space d) :
    axisPoint d j∈FaceRegion (modifySign σ j) := by
  change (∀ i,0 ≤ modifySign σ j i*axisPoint d j i) ∧ ∑ i,modifySign σ j i*axisPoint d j i=1
  constructor
  · intro i; by_cases hi:i.val=j <;> simp [modifySign,axisPoint,hi]
  · rw [Finset.sum_eq_single (⟨j,hj⟩:Fin d)]
    · simp [modifySign,axisPoint]
    · intro i hi hne
      have hh : i.val≠j := fun hh=>hne (Fin.ext hh)
      simp [modifySign,axisPoint,hh]
    · simp

theorem hemisphere_coord_support {d:ℕ} (k:ℕ) {s:List (Space d)}
    (hs:s∈hemisphere Neg.neg (axisPoint d) k) :
    ∀ x∈s,∀ i:Fin d,k < i.val→x i=0 := by
  induction k generalizing s with
  | zero =>
    simp [hemisphere] at hs
    subst s
    intro x hx i hi
    simp only [List.mem_singleton] at hx
    subst x
    simp [axisPoint,show i.val≠0 by omega]
  | succ k ih =>
    rw [hemisphere,cone,List.mem_map] at hs
    obtain ⟨t,ht,rfl⟩:=hs
    intro x hx i hi
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [axisPoint,show i.val≠k+1 by omega]
    · rcases List.mem_append.mp ht with ht|ht
      · exact ih ht x hx i (by omega)
      · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
        obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
        simp [ih hu y hy i (by omega)]

theorem initial_hemisphere_face {d k:ℕ} (hk:k<d) {s:List (Space d)}
    (hs:s∈hemisphere Neg.neg (axisPoint d) k) :
    ∃ σ:Space d,Signed d σ ∧ ∀ x∈s,x∈FaceRegion σ := by
  induction k generalizing s with
  | zero =>
    simp [hemisphere] at hs
    subst s
    refine ⟨modifySign (fun _=>1) 0,signed_modify (fun _=>Or.inl rfl) _,?_⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact axis_face hk _
  | succ k ih =>
    rw [hemisphere,cone,List.mem_map] at hs
    obtain ⟨t,ht,rfl⟩:=hs
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨σ,hσ,hface⟩:=ih (by omega) ht
      refine ⟨modifySign σ (k+1),signed_modify hσ _,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact axis_face hk _
      · exact faceRegion_modify (hface x hx) _ (fun i hi=>hemisphere_coord_support k ht x hx i (by omega))
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      obtain ⟨σ,hσ,hface⟩:=ih (by omega) hu
      refine ⟨modifySign (-σ) (k+1),signed_modify (signed_neg hσ) _,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact axis_face hk _
      · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
        apply faceRegion_modify (faceRegion_neg (hface y hy))
        intro i hi
        simp [hemisphere_coord_support k hu y hy i (by omega)]

theorem sphere_norm_le_one {d:ℕ} {x:Space d} (hx:x∈L1Sphere d) : ‖x‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i
  rw [Real.norm_eq_abs,←show (∑ j,|x j|)=1 from hx]
  exact Finset.single_le_sum (fun j hj=>abs_nonneg (x j)) (Finset.mem_univ i)

theorem sphere_ne_zero {d:ℕ} {x:Space d} (hx:x∈L1Sphere d) : x≠0 := by
  rintro rfl
  simp [L1Sphere] at hx

theorem sphere_neg_mem {d:ℕ} {x:Space d} (hx:x∈L1Sphere d) : -x∈L1Sphere d := by
  change (∑ i,|(-x i)|)=1
  simpa only [abs_neg] using hx

theorem sphere_closed (d:ℕ) : IsClosed (L1Sphere d) := by
  exact isClosed_eq (continuous_finset_sum _ (fun i _=>(continuous_apply i).abs)) continuous_const

theorem sphere_compact (d:ℕ) : IsCompact (L1Sphere d) := by
  apply (Metric.isCompact_iff_isClosed_bounded).mpr
  refine ⟨sphere_closed d,(Metric.isBounded_closedBall (x:=(0:Space d)) (r:=1)).subset ?_⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact sphere_norm_le_one hx

theorem sphere_nonempty {d:ℕ} (hd:0<d) : (L1Sphere d).Nonempty := by
  refine ⟨axisPoint d 0,face_region_sphere (signed_modify (fun _=>Or.inl rfl) _) (axis_face hd (fun _=>1))⟩

theorem refined_sphere_face {d k:ℕ} (hk:k<d) (N:ℕ) {s:List (Space d)}
    (hs:s∈iterRefine bary N (hemisphere Neg.neg (axisPoint d) k)) :
    ∃ σ:Space d,Signed d σ ∧ ∀ x∈s,x∈FaceRegion σ := by
  induction N generalizing s with
  | zero => exact initial_hemisphere_face hk hs
  | succ N ih =>
    obtain ⟨t,ht,hst⟩:=List.mem_flatMap.mp hs
    obtain ⟨σ,hσ,hface⟩:=ih ht
    exact ⟨σ,hσ,subdivide_convex (faceRegion_convex σ) hface hst⟩

theorem refined_hemisphere_sphere {d k:ℕ} (hk:k<d) (N:ℕ) {s:List (Space d)}
    (hs:s∈iterRefine bary N (hemisphere Neg.neg (axisPoint d) k)) :
    ∀ x∈s,x∈L1Sphere d := by
  obtain ⟨σ,hσ,hface⟩:=refined_sphere_face hk N hs
  exact fun x hx=>face_region_sphere hσ (hface x hx)

theorem refined_hemisphere_mesh {d k:ℕ} (hk:k<d) (N:ℕ) {s:List (Space d)}
    (hs:s∈iterRefine bary N (hemisphere Neg.neg (axisPoint d) k)) :
    ∀ x∈s,∀ y∈s,‖x-y‖≤2*(((d:ℝ)-1)/(d:ℝ))^N := by
  have hpos:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hq:0≤((d:ℝ)-1)/(d:ℝ):=div_nonneg (sub_nonneg.mpr hd1) hpos.le
  induction N generalizing s with
  | zero =>
    intro x hx y hy
    simp only [pow_zero,mul_one]
    have hS:=refined_hemisphere_sphere hk 0 hs
    exact (norm_sub_le x y).trans (by linarith [sphere_norm_le_one (hS x hx),sphere_norm_le_one (hS y hy)])
  | succ N ih =>
    obtain ⟨t,ht,hst⟩:=List.mem_flatMap.mp hs
    have hlen:=iterRefine_length bary N (k+1) (hemisphere Neg.neg (axisPoint d) k)
      (fun u hu=>hemisphere_length Neg.neg (axisPoint d) hu) t ht
    have H:=subdivide_diameter d (by omega : t.length≤d) (2*(((d:ℝ)-1)/(d:ℝ))^N)
      (by positivity) (ih ht) hst
    intro x hx y hy
    apply (H x hx y hy).trans_eq
    rw [pow_succ]
    ring

end
end R163.Actual.Tucker
