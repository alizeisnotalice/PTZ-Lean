import R339.CSWZActualRegular
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma coverCount_compare_scale {d:ℕ}{a b:ℝ}(ha:0<a)(hab:a≤b)(P:Finset (Param d)):
    projectionCoverCount b P≤projectionCoverCount a P*5^d:=by
  let A:=P.image (gridIndex a)
  let V:=A.image (fun u=>gridIndex b (gridCenter a u))
  have hb:=ha.trans_le hab
  have hSub:P.image (gridIndex b)⊆gridExpand 2 V:=by
    intro v hv
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
    let u:=gridIndex a x
    have hu:u∈A:=Finset.mem_image_of_mem _ hx
    have H:dist x (gridCenter a u)≤(1:ℕ)*b:=by simpa using (grid_dist_center ha ((gridCell_iff ha _ _).mpr rfl)).trans hab
    refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨u,hu,rfl⟩,gridNeighbors_mem ?_⟩
    exact fun i=>by simpa using gridIndex_near hb _ _ 1 H i
  calc
    _≤(gridExpand 2 V).card:=Finset.card_le_card hSub
    _≤V.card*5^d:=(gridExpand_card (by norm_num:0≤(2:ℤ)) V).trans_eq (by rfl)
    _≤_:=Nat.mul_le_mul_right _ Finset.card_image_le
lemma unitCube_ball_mid {d:ℕ}:unitCube d⊆ball (fun _:Fin d=>1/2) 1:=by
  intro x hx
  apply (dist_pi_lt_iff (by norm_num:0<(1:ℝ))).mpr
  intro i
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
lemma baseScale_monotone {B i j:ℕ}(h:i≤j):baseScale B j≤baseScale B i:=dyScale_le _ _ (Nat.mul_le_mul_left _ h)
lemma baseScale_strict {B i j:ℕ}(hB:0<B)(h:i<j):baseScale B j<baseScale B i:=by
  rw [baseScale_eq_pow,baseScale_eq_pow]
  exact (pow_right_strictAnti₀ (dyScale_pos B) (baseScale_lt_one hB)) h
lemma choose_coarse_block {B n:ℕ}(hB:0<B){R:ℝ}(hR:baseScale B n≤R)(hR1:R≤1):
    ∃i≤n,R≤baseScale B i∧baseScale B i≤(2:ℝ)^B*R:=by
  have hR0:0<R:=(baseScale_pos B n).trans_le hR
  by_cases h1:R=1
  · refine ⟨0,Nat.zero_le _,?_,?_⟩
    · simp [h1,baseScale,dyScale]
    · simp [h1,baseScale,dyScale,one_le_pow₀ (show 1≤(2:ℝ) by norm_num)]
  · obtain ⟨i,hlo,hhi⟩:=exists_power_bracket (dyScale_pos B) (baseScale_lt_one hB) hR0 (lt_of_le_of_ne hR1 h1)
    rw [←baseScale_eq_pow B (i+1)] at hlo
    rw [←baseScale_eq_pow B i] at hhi
    have hi:i≤n:=by
      by_contra! H
      exact (baseScale_strict hB H).not_le (hR.trans hhi)
    refine ⟨i,hi,hhi,?_⟩
    rw [←baseScale_succ_mul B i]
    exact mul_le_mul_of_nonneg_left hlo.le (by positivity)
lemma choose_fine_block {B n:ℕ}(hB:0<B){r:ℝ}(hr:baseScale B n≤r)(hr1:r≤1):
    ∃j≤n,baseScale B j≤r∧r≤(2:ℝ)^B*baseScale B j:=by
  obtain ⟨i,hi,hri,hiR⟩:=choose_coarse_block hB hr hr1
  by_cases he:r=baseScale B i
  · refine ⟨i,hi,he.ge,?_⟩
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=B) (show 1≤(2:ℝ) by norm_num)) (baseScale_pos B i).le
  · have hlt:r<baseScale B i:=lt_of_le_of_ne hri he
    have hIn:i<n:=by
      apply lt_of_le_of_ne hi
      intro heq
      rw [heq] at hlt
      exact hlt.not_le hr
    refine ⟨i+1,by omega,?_,?_⟩
    · rw [←baseScale_succ_mul B i] at hiR
      exact le_of_mul_le_mul_left hiR (by positivity:(0:ℝ)<2^B)
    · rw [baseScale_succ_mul]
      exact hri

/-- Actual all-radii regularity for a cube-uniform near-linear
configuration, as required by the sticky Furstenberg hypothesis.
The grid comparison and scale interpolation costs are only explicit
dimensional/block constants. -/
theorem uniform_nearlinear_all_radii {d B n:ℕ}(hB:0<B){P:Finset (Param d)}
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(hCube:∀p∈P,p∈unitCube d)
    {t ξ:ℝ}(ht:0≤t)(hξ:0≤ξ)
    (hNear:∀i≤n,(baseScale B n)^ξ*(baseScale B i)^(-t)≤(cubeParent B i P).card∧
      (cubeParent B i P).card≤(baseScale B n)^(-ξ)*(baseScale B i)^(-t)):
    ∀x:Param d,∀r R:ℝ,baseScale B n ≤ r → r ≤ R →
      (projectionCoverCount r (P.filter fun p=>p∈ball x R):ℝ)≤
        (5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(baseScale B n)^(-2*ξ)*(R/r)^t:=by
  intro x r R hr hR
  let δ:=baseScale B n
  let L:ℝ:=(2:ℝ)^B
  have hδ:=baseScale_pos B n
  have hr0:=hδ.trans_le hr
  have hR0:=hr0.trans_le hR
  have hL:0<L:=by positivity
  have hL1:1≤L:=one_le_pow₀ (by norm_num)
  let r':ℝ:=min r 1
  let R':ℝ:=min R 1
  have hδ1:δ≤1:=by unfold δ baseScale dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
  have hr':δ≤r':=le_min hr hδ1
  have hR':δ≤R':=le_min (hr.trans hR) hδ1
  obtain ⟨i,hi,hRi,hiR⟩:=choose_coarse_block hB hR' (min_le_right _ _)
  obtain ⟨j,hj,hjr,hrj⟩:=choose_fine_block hB hr' (min_le_right _ _)
  have hij:i≤j:=by
    by_contra! H
    have H1:=baseScale_strict hB H
    exact H1.not_le (hjr.trans ((min_le_min_right 1 hR).trans hRi))
  let c:Param d:=if R≤1 then x else fun _=>1/2
  have hSub:P.filter (fun p=>p∈ball x R)⊆P.filter (fun p=>p∈ball c (baseScale B i)):=by
    intro y hy
    obtain ⟨hyP,hyB⟩:=Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hyP,?_⟩
    by_cases h:R≤1
    · have hRi':R≤baseScale B i:=by simpa [R',min_eq_left h] using hRi
      simpa [c,h,mem_ball] using (show dist y x<R from hyB).trans_le hRi'
    · have hRi':1≤baseScale B i:=by simpa [R',min_eq_right (le_of_lt (lt_of_not_ge h))] using hRi
      have H:=unitCube_ball_mid (hCube y hyP)
      simpa [c,h,mem_ball] using (show dist y (fun _:Fin d=>1/2)<1 from H).trans_le hRi'
  have hRr:R'/r'≤R/r:=by
    by_cases h1:r≤1
    · rw [show r'=r by simp [r',min_eq_left h1]]
      exact div_le_div_of_nonneg_right (min_le_left _ _) hr0.le
    · have h2:1≤r:=le_of_lt (lt_of_not_ge h1)
      have h3:1≤R:=h2.trans hR
      simp only [r',R',min_eq_right h2,min_eq_right h3,div_one]
      exact (le_div_iff₀ hr0).mpr (by simpa using hR)
  have hRatio:baseScale B i/baseScale B j≤L^2*(R/r):=by
    have hjPos:=baseScale_pos B j
    have hr'0:=hδ.trans_le hr'
    have h1:baseScale B i/baseScale B j≤L*R'/baseScale B j:=div_le_div_of_nonneg_right hiR hjPos.le
    have h2:L*R'/baseScale B j≤L^2*(R'/r'):=by
      rw [show L^2*(R'/r')=(L^2*R')/r' by ring,div_le_div_iff₀ hjPos hr'0]
      have H: R'≥0:= (hδ.trans_le hR').le
      have H' :0≤L*R':=mul_nonneg hL.le H
      have hS:r'≤L*baseScale B j:=hrj
      nlinarith [mul_le_mul_of_nonneg_right hS H']
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hRr (sq_nonneg L)))
  have hFine:baseScale B j≤r:=hjr.trans (min_le_left _ _)
  have hProj:projectionCoverCount r (P.filter fun p=>p∈ball x R)≤
      projectionCoverCount (baseScale B j) (P.filter fun p=>p∈ball c (baseScale B i))*5^d:=by
    exact (coverCount_compare_scale (baseScale_pos B j) hFine _).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.image_subset_image hSub)))
  have H:=uniform_nearlinear_block_regular hPg hU hξ hNear i j hij hj c
  calc
    _≤(projectionCoverCount (baseScale B j) (P.filter fun p=>p∈ball c (baseScale B i)):ℝ)*(5:ℝ)^d:=by exact_mod_cast hProj
    _≤((5:ℝ)^d*δ^(-2*ξ)*(baseScale B i/baseScale B j)^t)*(5:ℝ)^d:=mul_le_mul_of_nonneg_right H (by positivity)
    _≤((5:ℝ)^d*δ^(-2*ξ)*(L^2*(R/r))^t)*(5:ℝ)^d:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (baseScale_pos B i).le (baseScale_pos B j).le) hRatio ht) (mul_nonneg (by positivity) (Real.rpow_nonneg hδ.le _))) (by positivity)
    _=_:=by
      rw [Real.mul_rpow (sq_nonneg L) (div_nonneg hR0.le hr0.le)]
      have he:(L^2)^t=L^(2*t):=by rw [←Real.rpow_natCast,←Real.rpow_mul hL.le];norm_num
      rw [he,show (5:ℝ)^(2*d)=(5:ℝ)^d*(5:ℝ)^d by rw [Nat.mul_comm 2 d,pow_mul];ring]
      dsimp [δ,L];ring
end
end R339.CSWZ
