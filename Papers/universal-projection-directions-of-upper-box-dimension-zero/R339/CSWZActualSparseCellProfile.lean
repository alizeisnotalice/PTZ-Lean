import R339.CSWZSparseCriticalScale
import R339.CSWZTreeBranching
import R339.CSWZKatzTaoThinning
import R339.CSWZBSGAsymptotic
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- All positive levels are actual dyadic cells of physical points;
the level-zero symbol is the full base fiber. -/
def sparseCellTree {I A:Type*}{d:ℕ}(n J:ℕ)(Y:I→A)(x:I→Param d)(i:ℕ)(z:I):A×Lattice d:=
  (Y z,if i=0 then 0 else gridIndex (dyScale (sparseScale n J i)) (x z))

def sparseGridPoints {I A:Type*}{d:ℕ}(T:Finset I)(n J a:ℕ)(Y:I→A)(x:I→Param d)(y:A):Finset (Param d):=
  (fiberSet T Y y).image (fun z=>snap (dyScale (sparseScale n J a)) (x z))

lemma sparseCellTree_nested {I A:Type*}{d:ℕ}(n J:ℕ)(Y:I→A)(x:I→Param d):
    NestedMaps (sparseCellTree n J Y x):=by
  intro h a ha z z' he
  have hF:Y z=Y z' := congrArg (fun p : A×Lattice d=>p.1) he
  apply Prod.ext hF
  by_cases hh:h=0
  · simp [sparseCellTree,hh]
  · have ha0:a≠0:=by omega
    have hd:=congrArg Prod.snd he
    change (if a=0 then 0 else gridIndex (dyScale (sparseScale n J a)) (x z))=
      (if a=0 then 0 else gridIndex (dyScale (sparseScale n J a)) (x z')) at hd
    simp only [if_neg ha0] at hd
    change (if h=0 then 0 else gridIndex (dyScale (sparseScale n J h)) (x z))=
      (if h=0 then 0 else gridIndex (dyScale (sparseScale n J h)) (x z'))
    simp only [if_neg hh]
    apply gridCenter_injective (dyScale_pos _)
    change snap (dyScale (sparseScale n J h)) (x z)=snap (dyScale (sparseScale n J h)) (x z')
    rw [←snap_nested (sparseScale_mono n J ha) (x z),←snap_nested (sparseScale_mono n J ha) (x z')]
    have HH:snap (dyScale (sparseScale n J a)) (x z)=snap (dyScale (sparseScale n J a)) (x z'):=congrArg (gridCenter _) hd
    rw [HH]

lemma sparseGridPoints_grid {I A:Type*}{d:ℕ}(T:Finset I)(n J a:ℕ)(Y:I→A)(x:I→Param d)(y:A):
    GridPoints (dyScale (sparseScale n J a)) (sparseGridPoints T n J a Y x y):=by
  intro p hp
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
  exact ⟨gridIndex _ (x z),rfl⟩

/-- At a positive sparse target level, the true number of occupied
physical point cells inside an original tree fiber is exactly the
number of its descendant labels. -/
lemma sparseCell_desc_card {I A:Type*}{d:ℕ}(T:Finset I)(n J h a:ℕ)(ha:0 < a)
    (Y:I→A)(x:I→Param d)(w:A×Lattice d):
    ((fiberSet T (sparseCellTree n J Y x h) w).image (fun z=>snap (dyScale (sparseScale n J a)) (x z))).card=
      (descSet T (sparseCellTree n J Y x) h a w).card:=by
  letI : DecidableEq (A×Lattice d) := fun a b=>Classical.propDecidable (a=b)
  let Z:=sparseCellTree n J Y x
  let R:=fiberSet T (Z h) w
  let C:=descSet T Z h a w
  let e:=fun v:A×Lattice d=>gridCenter (dyScale (sparseScale n J a)) v.2
  have hA:∀z,e (Z a z)=snap (dyScale (sparseScale n J a)) (x z):=by
    intro z
    unfold e Z sparseCellTree
    simp only [if_neg (Nat.ne_of_gt ha)]
    rfl
  have HE:C.image e=R.image (fun z=>snap (dyScale (sparseScale n J a)) (x z)):=by
    unfold C descSet R
    rw [Finset.image_image]
    exact Finset.image_congr (fun z _=>hA z)
  have hInj:Set.InjOn e (C:Set (A×Lattice d)):=by
    intro v hv v' hv' he
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨z',hz',rfl⟩:=Finset.mem_image.mp hv'
    apply Prod.ext
    · exact (congrArg Prod.fst (Finset.mem_filter.mp hz).2).trans (congrArg Prod.fst (Finset.mem_filter.mp hz').2).symm
    · exact gridCenter_injective (dyScale_pos _) he
  rw [←HE,Finset.card_image_of_injOn hInj]

lemma sparseGridPoints_root_card {I A:Type*}{d:ℕ}(T:Finset I)(n J a:ℕ)(ha:0 < a)(Y:I→A)(x:I→Param d)(y:A):
    (sparseGridPoints T n J a Y x y).card=
      (descSet T (sparseCellTree n J Y x) 0 a (y,0)).card:=by
  have H:fiberSet T (sparseCellTree n J Y x 0) (y,0)=fiberSet T Y y:=by
    ext z;simp [fiberSet,sparseCellTree]
  rw [←sparseCell_desc_card T n J 0 a ha Y x (y,0),H]
  rfl

/-- All intermediate real geometric dyadic cells are controlled by
a preceding sampled tree fiber. No assumed uniformity at unsampled
levels is needed. -/
theorem sparseGridPoints_cell_domination {I A:Type*}{d:ℕ}(T:Finset I)(n J h a i:ℕ)
    (ha:0 < a)(hhi:sparseScale n J h ≤ i)(hia:i ≤ sparseScale n J a)
    (Y:I→A)(x:I→Param d)(y:A)(v:Lattice d)
    (hW:((sparseGridPoints T n J a Y x y).filter fun p=>p∈gridCell (dyScale i) v).Nonempty):
    ∃w∈T.image (sparseCellTree n J Y x h),
      ((sparseGridPoints T n J a Y x y).filter fun p=>p∈gridCell (dyScale i) v).card≤
      (descSet T (sparseCellTree n J Y x) h a w).card:=by
  letI : DecidableEq (A×Lattice d) := fun a b=>Classical.propDecidable (a=b)
  let r:=dyScale (sparseScale n J a)
  let Z:=sparseCellTree n J Y x
  let P:=sparseGridPoints T n J a Y x y
  let W:=P.filter fun p=>p∈gridCell (dyScale i) v
  obtain ⟨p,hp⟩:=hW
  obtain ⟨hpP,hpC⟩:=Finset.mem_filter.mp hp
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hpP
  have hzT: z∈T:=(Finset.mem_filter.mp hz).1
  let w:=Z h z
  refine ⟨w,?_,?_⟩
  · have hDE:(fun a b:A×Lattice d=>instDecidableEqProd a b)=(fun a b:A×Lattice d=>Classical.propDecidable (a=b)):=Subsingleton.elim _ _
    rw [hDE]
    exact Finset.mem_image_of_mem _ hzT
  rw [←sparseCell_desc_card T n J h a ha Y x w]
  apply Finset.card_le_card
  intro p' hp'
  obtain ⟨hp'P,hp'C⟩:=Finset.mem_filter.mp hp'
  obtain ⟨z',hz',rfl⟩:=Finset.mem_image.mp hp'P
  refine Finset.mem_image.mpr ⟨z',Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1,?_⟩,rfl⟩
  apply Prod.ext
  · exact (Finset.mem_filter.mp hz').2.trans (Finset.mem_filter.mp hz).2.symm
  · change (if h=0 then 0 else gridIndex (dyScale (sparseScale n J h)) (x z'))=
      (if h=0 then 0 else gridIndex (dyScale (sparseScale n J h)) (x z))
    by_cases hh:h=0
    · simp [hh]
    · simp only [if_neg hh]
      apply gridCenter_injective (dyScale_pos _)
      change snap (dyScale (sparseScale n J h)) (x z')=snap (dyScale (sparseScale n J h)) (x z)
      have hpE:snap (dyScale i) (snap r (x z))=gridCenter (dyScale i) v:=congrArg _ ((gridCell_iff (dyScale_pos i) _ _).mp hpC)
      have hp'E:snap (dyScale i) (snap r (x z'))=gridCenter (dyScale i) v:=congrArg _ ((gridCell_iff (dyScale_pos i) _ _).mp hp'C)
      have HE:snap (dyScale i) (x z')=snap (dyScale i) (x z):=by
        rw [←snap_nested hia (x z'),←snap_nested hia (x z),hp'E,hpE]
      rw [←snap_nested hhi (x z'),←snap_nested hhi (x z),HE]

lemma sparseProfile_card_upper {c:ℕ}{u E:ℝ}(hc:0 < c)
    (H:|Real.log (c:ℝ)/Real.log 2-u| ≤ E):
    (c:ℝ) ≤ (2:ℝ)^(u+E):=by
  have hC:0 < (c:ℝ):=by exact_mod_cast hc
  have hLog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have H1:Real.log (c:ℝ)/Real.log 2 ≤ u+E:=by linarith only [(abs_le.mp H).2]
  have H2:Real.log (c:ℝ) ≤ (u+E)*Real.log 2:=(div_le_iff₀ hLog).mp H1
  have HE:=Real.exp_le_exp.mpr H2
  rw [Real.exp_log hC] at HE
  rw [Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
  simpa [mul_comm] using HE

lemma sparseProfile_card_lower {c:ℕ}{u E:ℝ}(hc:0 < c)
    (H:|Real.log (c:ℝ)/Real.log 2-u| ≤ E):
    (2:ℝ)^(u-E) ≤ (c:ℝ):=by
  have hC:0 < (c:ℝ):=by exact_mod_cast hc
  have hLog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have H1:u-E ≤ Real.log (c:ℝ)/Real.log 2:=by linarith only [(abs_le.mp H).1]
  have H2:(u-E)*Real.log 2 ≤ Real.log (c:ℝ):=(le_div_iff₀ hLog).mp H1
  have HE:=Real.exp_le_exp.mpr H2
  rw [Real.exp_log hC] at HE
  rw [Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
  simpa [mul_comm] using HE

/-- Actual cardinal upper estimate at every positive sampled level. -/
theorem sparseGridPoints_card_upper {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a:ℕ)(ha:0 < a)(haJ:a ≤ J)(Y:I→A)(x:I→Param d)(g:ℕ→ℝ)(hg0:g 0=0)
    (E:ℝ)(H:∀h a:ℕ,h ≤ a→a ≤ J→∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    {y:A}(hy:y∈T.image Y):
    (sparseGridPoints T n J a Y x y).card ≤ (2:ℝ)^(g a+E):=by
  have hy0:(y,0)∈T.image (sparseCellTree n J Y x 0):=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨z,hz,by simp [sparseCellTree]⟩
  have HH:=H 0 a (Nat.zero_le _) haJ (y,0) hy0
  rw [hg0,sub_zero,←sparseGridPoints_root_card T n J a ha Y x y] at HH
  have hP:(sparseGridPoints T n J a Y x y).Nonempty:=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,rfl⟩)⟩
  exact sparseProfile_card_upper hP.card_pos HH

/-- Actual cardinal lower estimate, complementary to the upper estimate. -/
theorem sparseGridPoints_card_lower {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a:ℕ)(ha:0 < a)(haJ:a ≤ J)(Y:I→A)(x:I→Param d)(g:ℕ→ℝ)(hg0:g 0=0)
    (E:ℝ)(H:∀h a:ℕ,h ≤ a → a ≤ J → ∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    {y:A}(hy:y∈T.image Y):
    (2:ℝ)^(g a-E) ≤ (sparseGridPoints T n J a Y x y).card:=by
  have hy0:(y,0)∈T.image (sparseCellTree n J Y x 0):=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨z,hz,by simp [sparseCellTree]⟩
  have HH:=H 0 a (Nat.zero_le _) haJ (y,0) hy0
  rw [hg0,sub_zero,←sparseGridPoints_root_card T n J a ha Y x y] at HH
  have hP:(sparseGridPoints T n J a Y x y).Nonempty:=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,rfl⟩)⟩
  exact sparseProfile_card_lower hP.card_pos HH

/-- Intermediate physical cell cardinality via the actual preceding
sampled scale. Works on arbitrary grids, not only the unit cube. -/
theorem sparseGridPoints_count {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a i:ℕ)(hJ:0 < J)(ha:0 < a)(haJ:a ≤ J)
    (hi:i ≤ sparseScale n J a)(Y:I→A)(x:I→Param d)(g:ℕ→ℝ)(E:ℝ)
    (H:∀h a:ℕ,h ≤ a → a ≤ J → ∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    (y:A)(v:Lattice d):
    ∃h ≤ a,sparseScale n J h ≤ i ∧ i ≤ sparseScale n J h+n/J+1 ∧
      ((sparseGridPoints T n J a Y x y).filter fun p=>p∈gridCell (dyScale i) v).card ≤
        (2:ℝ)^(g a-g h+E):=by
  obtain ⟨h,hha,hhi,hGap⟩:=sparseScale_previous hJ haJ hi
  refine ⟨h,hha,hhi,hGap,?_⟩
  let W:=(sparseGridPoints T n J a Y x y).filter fun p=>p∈gridCell (dyScale i) v
  change (W.card:ℝ) ≤ _
  by_cases hh:W.Nonempty
  · obtain ⟨w,hw,hCard⟩:=sparseGridPoints_cell_domination T n J h a i ha hhi hi Y x y v hh
    have hpos:0 < (descSet T (sparseCellTree n J Y x) h a w).card:=hh.card_pos.trans_le hCard
    exact (show (W.card:ℝ) ≤ (descSet T (sparseCellTree n J Y x) h a w).card by exact_mod_cast hCard).trans (sparseProfile_card_upper hpos (H h a hha haJ w hw))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.card_empty,Nat.cast_zero]
    positivity

lemma sparseDyScale_rpow (i:ℕ)(t:ℝ):
    (dyScale i)^t=(2:ℝ)^(-t*(i:ℝ)):=by
  rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
  congr 1
  ring

/-- Small critical-drop case: exact Katz–Tao/Frostman cells at every
physical scale, with explicit loss caused ONLY by the sparse scale
gap and the actual descendant regularity factor. -/
theorem sparseGridPoints_frostman {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a:ℕ)(hJ:0 < J)(ha:0 < a)(haJ:a ≤ J)(Y:I→A)(x:I→Param d)
    (g:ℕ→ℝ)(hg0:g 0=0)(E:ℝ)
    (H:∀h a:ℕ,h ≤ a → a ≤ J → ∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    {k D:ℝ}(hk:0 ≤ k)(hDrop:∀h ≤ J,k*(sparseScale n J h:ℝ)-D ≤ g h)
    {y:A}(hy:y∈T.image Y):
    LiteralGridFrostman (dyScale (sparseScale n J a)) k
      ((2:ℝ)^(D+2*E+k*((n/J+1:ℕ):ℝ))) (sparseScale n J a)
      (sparseGridPoints T n J a Y x y):=by
  let P:=sparseGridPoints T n J a Y x y
  let δ:=dyScale (sparseScale n J a)
  have hPg:GridPoints δ P:=sparseGridPoints_grid T n J a Y x y
  have hCard:=sparseGridPoints_card_lower T n J a ha haJ Y x g hg0 E H hy
  intro i hi v
  rw [gridPoint_card (dyScale_pos _) (gridPoint_subset hPg (Finset.filter_subset _ _)),
      gridPoint_card (dyScale_pos _) hPg,sparseDyScale_rpow]
  obtain ⟨h,hha,hhi,hGap,hCount⟩:=sparseGridPoints_count T n J a i hJ ha haJ hi Y x g E H y v
  have hG:(i:ℝ) ≤ (sparseScale n J h:ℝ)+((n/J+1:ℕ):ℝ):=by exact_mod_cast (show i ≤ sparseScale n J h+(n/J+1) by omega)
  have hE:g a-g h+E ≤ D+2*E+k*((n/J+1:ℕ):ℝ)-k*(i:ℝ)+(g a-E):=by
    have H1:=hDrop h (hha.trans haJ)
    have H2:=mul_le_mul_of_nonneg_left hG hk
    linarith
  calc
    _ ≤ (2:ℝ)^(g a-g h+E):=hCount
    _ ≤ (2:ℝ)^(D+2*E+k*((n/J+1:ℕ):ℝ)-k*(i:ℝ)+(g a-E)):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
    _ = ((2:ℝ)^(D+2*E+k*((n/J+1:ℕ):ℝ)))*((2:ℝ)^(-k*(i:ℝ)))*((2:ℝ)^(g a-E)):=by rw [←Real.rpow_add (by norm_num:0 < (2:ℝ)),←Real.rpow_add (by norm_num:0 < (2:ℝ))];congr 1;ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hCard (by positivity)

/-- Maximum critical-drop scale: genuine literal KT bound over all
physical cells of the actual occupied slablet points. -/
theorem sparseGridPoints_KT {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a:ℕ)(hJ:0 < J)(ha:0 < a)(haJ:a ≤ J)(Y:I→A)(x:I→Param d)
    (g:ℕ→ℝ)(E:ℝ)
    (H:∀h a:ℕ,h ≤ a → a ≤ J → ∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    {k:ℝ}(hk:0 ≤ k)(hCrit:∀h ≤ a,g a-g h ≤ k*((sparseScale n J a:ℝ)-(sparseScale n J h:ℝ)))
    (y:A):
    LiteralGridKatzTao (dyScale (sparseScale n J a)) k
      ((2:ℝ)^(E+k*((n/J+1:ℕ):ℝ))) (sparseScale n J a)
      (sparseGridPoints T n J a Y x y):=by
  let P:=sparseGridPoints T n J a Y x y
  let δ:=dyScale (sparseScale n J a)
  have hPg:GridPoints δ P:=sparseGridPoints_grid T n J a Y x y
  intro i hi v
  rw [gridPoint_card (dyScale_pos _) (gridPoint_subset hPg (Finset.filter_subset _ _)),
    Real.div_rpow (dyScale_pos _).le (dyScale_pos _).le,sparseDyScale_rpow,sparseDyScale_rpow,
    ←Real.rpow_sub (by norm_num:0 < (2:ℝ)),←Real.rpow_add (by norm_num:0 < (2:ℝ))]
  obtain ⟨h,hha,hhi,hGap,hCount⟩:=sparseGridPoints_count T n J a i hJ ha haJ hi Y x g E H y v
  have hG:(i:ℝ) ≤ (sparseScale n J h:ℝ)+((n/J+1:ℕ):ℝ):=by exact_mod_cast (show i ≤ sparseScale n J h+(n/J+1) by omega)
  refine hCount.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have H1:=hCrit h hha
  have H2:=mul_le_mul_of_nonneg_left hG hk
  linarith
end
end R339.CSWZ
