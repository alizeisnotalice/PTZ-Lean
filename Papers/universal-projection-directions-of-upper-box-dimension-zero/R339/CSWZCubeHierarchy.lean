import R339.CSWZCubeUniform
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma dyScale_ratio {i j:ℕ}(h:i≤j):dyScale i=(2:ℝ)^(j-i)*dyScale j:=by
  have H:j=i+(j-i):=Nat.add_sub_of_le h |>.symm
  have hEq:dyScale j=dyScale i*dyScale (j-i):=by conv_lhs=>rw [H];exact dyScale_mul _ _
  have he:dyScale (j-i)*(2:ℝ)^(j-i)=1:=by unfold dyScale;rw [inv_pow,inv_mul_cancel₀ (by positivity)]
  rw [hEq]
  calc
    _=dyScale i*1:=by ring
    _=dyScale i*(dyScale (j-i)*(2:ℝ)^(j-i)):=by rw [he]
    _=_:=by ring

lemma snap_nested {d i j:ℕ}(h:i≤j)(x:Param d):snap (dyScale i) (snap (dyScale j) x)=snap (dyScale i) x:=by
  let r:=dyScale i
  let δ:=dyScale j
  let u:=gridIndex r x
  let v:=gridIndex δ x
  let K:ℤ:=(2:ℤ)^(j-i)
  have hr:=dyScale_pos i
  have hδ:=dyScale_pos j
  have hR:r=(K:ℝ)*δ:=by dsimp [r,δ,K];push_cast;exact dyScale_ratio h
  have hxU:x∈gridCell r u:=(gridCell_iff hr _ _).mpr rfl
  have hxV:x∈gridCell δ v:=(gridCell_iff hδ _ _).mpr rfl
  have hCell:snap δ x∈gridCell r u:=by
    intro l
    have H1:(u l:ℝ)*r≤x l:=(hxU l).1
    have H2:x l<((u l:ℝ)+1)*r:=(hxU l).2
    have H3:(v l:ℝ)*δ≤x l:=(hxV l).1
    have H4:x l<((v l:ℝ)+1)*δ:=(hxV l).2
    have hLo:u l*K≤v l:=by
      by_contra! h
      have hZ:v l+1≤u l*K:=h
      have hZr:(v l:ℝ)+1≤(u l:ℝ)*(K:ℝ):=by exact_mod_cast hZ
      rw [hR] at H1
      nlinarith [mul_le_mul_of_nonneg_right hZr hδ.le]
    have hHi:v l<(u l+1)*K:=by
      by_contra! h
      have hZ:((u l:ℝ)+1)*(K:ℝ)≤(v l:ℝ):=by exact_mod_cast h
      rw [hR] at H2
      nlinarith [mul_le_mul_of_nonneg_right hZ hδ.le]
    have hLoR:(u l:ℝ)*(K:ℝ)≤(v l:ℝ):=by exact_mod_cast hLo
    have hHiR:(v l:ℝ)<((u l:ℝ)+1)*(K:ℝ):=by exact_mod_cast hHi
    change (u l:ℝ)*r≤(v l:ℝ)*δ∧(v l:ℝ)*δ<((u l:ℝ)+1)*r
    rw [hR]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hLoR hδ.le],by nlinarith [mul_lt_mul_of_pos_right hHiR hδ]⟩
  change gridCenter r (gridIndex r (snap δ x))=gridCenter r u
  rw [(gridCell_iff hr _ _).mp hCell]
lemma snap_base_nested {d B i j:ℕ}(h:i≤j)(x:Param d):snap (baseScale B i) (snap (baseScale B j) x)=snap (baseScale B i) x:=
  snap_nested (Nat.mul_le_mul_left B h) x
lemma cubeParent_nested {d B i j:ℕ}(h:i≤j)(P:Finset (Param d)):
    cubeParent B i (cubeParent B j P)=cubeParent B i P:=by
  unfold cubeParent
  rw [Finset.image_image]
  exact Finset.image_congr (fun x _=>snap_base_nested h x)
lemma snap_id_grid {d:ℕ}{r:ℝ}(hr:0<r)(x:Param d)(hx:∃u:Lattice d,x=gridCenter r u):snap r x=x:=by
  obtain ⟨u,rfl⟩:=hx
  unfold snap
  rw [R339.Frostman.gridIndex_center hr]
lemma cubeParent_id {d B n:ℕ}{P:Finset (Param d)}(hP:GridPoints (baseScale B n) P):
    cubeParent B n P=P:=by
  unfold cubeParent
  have H:∀x∈P,snap (baseScale B n) x=id x:=fun x hx=>snap_id_grid (baseScale_pos B n) x (hP x hx)
  rw [Finset.image_congr H,Finset.image_id]
lemma cubeParent_grid {d:ℕ}(B n:ℕ)(P:Finset (Param d)):GridPoints (baseScale B n) (cubeParent B n P):=snap_grid _ _
lemma cubeChildren_card_sum {d:ℕ}(B n:ℕ)(P:Finset (Param d)):
    P.card=∑v∈cubeParent B n P,(cubeChildren B n P v).card:=Finset.card_eq_sum_card_fiberwise fun w hw=>Finset.mem_image_of_mem _ hw
lemma cubeUniform_nonempty {d B n:ℕ}{P:Finset (Param d)}(hP:CubeUniform B n P):P.Nonempty:=by
  induction n generalizing P with
  |zero=>exact hP
  |succ n ih=>
    obtain ⟨b,hb,hPar,hFib⟩:=hP
    obtain ⟨v,hv⟩:=ih hPar
    obtain ⟨w,hw,_⟩:=Finset.mem_image.mp hv
    exact ⟨w,hw⟩

/-- Uniformity of every actual coarse level, and exact common
branching cardinal in the adjacent real b-adic grids. -/
theorem cubeUniform_levels {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hPU:CubeUniform B n P):
    (∀i≤n,CubeUniform B i (cubeParent B i P))∧
    (∀i<n,∃b:ℕ,0<b∧∀u∈cubeParent B i P,(cubeChildren B i (cubeParent B (i+1) P) u).card=b):=by
  induction n generalizing P with
  |zero=>
    refine ⟨fun i hi=>?_,?_⟩
    · have hi:i=0:=by omega
      subst i
      rwa [cubeParent_id hPg]
    · intro i hi;omega
  |succ n ih=>
    obtain ⟨b,hb,hPar,hFib⟩:=hPU
    obtain ⟨hLevels,hBranch⟩:=ih (cubeParent_grid B n P) hPar
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases hn:i=n+1
      · subst i
        rw [cubeParent_id hPg]
        exact ⟨b,hb,hPar,hFib⟩
      · have hi':i≤n:=by omega
        have H:=hLevels i hi'
        rwa [cubeParent_nested hi'] at H
    · intro i hi
      by_cases hn:i=n
      · subst i
        refine ⟨b,hb,?_⟩
        rw [cubeParent_id hPg]
        exact hFib
      · have hi':i<n:=by omega
        obtain ⟨b',hb',hF'⟩:=hBranch i hi'
        refine ⟨b',hb',?_⟩
        rw [cubeParent_nested (by omega:i≤n),cubeParent_nested (by omega:i+1≤n)] at hF'
        exact hF'
end
end R339.CSWZ
