import R339.CSWZNonstickyPrep
import R339.CSWZProtectedSlabletUnion
import R339.CSWZPhysicalBucketSum
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

def largeObservationNatType (k m i:ℕ):Type:=
  match i with
  | 0 => Param (k+m)
  | 1 => Lattice (k*m)
  | 2 => AffineGridCode k m×Param (k+m)
  | 3 => Lattice (k*m)
  | _ => AffineGridCode k m

def largeObservationNat (k m j n h:ℕ)(i:ℕ):
    ActualIncidence k m→largeObservationNatType k m i:=
  match i with
  | 0 => Prod.fst
  | 1 => fun z=>directionParent j (j-h) z.2
  | 2 => slabletPointLabel j n h
  | 3 => slabletMidDirection j n h
  | i+4 => slabletMidAffine j n h

abbrev largeObservationType (k m:ℕ)(i:Fin 5):Type:=largeObservationNatType k m i.val

abbrev largeObservation (k m j n h:ℕ)(i:Fin 5):ActualIncidence k m→largeObservationType k m i:=
  largeObservationNat k m j n h i.val

/-- Finite-fiber counts are independent of the implementation of
decidable equality; the underlying finite set is unchanged. -/
lemma actualFiberImage_compare_of_instances {I A B:Type*}
    {dA dA':DecidableEq A}{dB dB':DecidableEq B}
    {T:Finset I}{X:I→A}{Y:I→B}{a b:A}{L:ℝ}
    (H:((@actualFiberImage I A B dA dB T X Y a).card:ℝ)≤L*(@actualFiberImage I A B dA dB T X Y b).card):
    ((@actualFiberImage I A B dA' dB' T X Y a).card:ℝ)≤L*(@actualFiberImage I A B dA' dB' T X Y b).card:=by
  have hA:dA=dA':=Subsingleton.elim _ _
  have hB:dB=dB':=Subsingleton.elim _ _
  subst dA'
  subst dB'
  exact H

/-- Genuine extra protected refinement at the large-critical-drop
scale. Five original geometric observation maps (and their actual
pairs) are regularized jointly; all comparisons below use the same
retained incidence family. -/
structure LargeRefined (k m j n h M:ℕ)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(I:Finset (ActualIncidence k m))(s C L K:ℝ) where
  T:Finset (ActualIncidence k m)
  nonempty:T.Nonempty
  sub:T⊆I
  density:(P.card:ℝ)≤L^2*K*(T.image Prod.fst).card
  mass:∀p∈T.image Prod.fst,(M:ℝ)≤L*K*(incidencePointDirections T p).card
  pointSpread:∀p∈T.image Prod.fst,directionGridSpread j (incidencePointDirections T p) s (K*(L*C))
  pointChildComparable:∀v∈T.image (fun z=>(z.1,directionParent j (j-h) z.2)),∀w∈T.image (fun z=>(z.1,directionParent j (j-h) z.2)),
    ((fiberSet T (fun z=>(z.1,directionParent j (j-h) z.2)) v).card:ℝ)≤2*K*(fiberSet T (fun z=>(z.1,directionParent j (j-h) z.2)) w).card
  pointCoarseComparable:∀p∈T.image Prod.fst,∀q∈T.image Prod.fst,
    ((actualFiberImage T Prod.fst (fun z=>directionParent j (j-h) z.2) p).card:ℝ)≤(2*K)^2*(actualFiberImage T Prod.fst (fun z=>directionParent j (j-h) z.2) q).card
  unionSpread:∀v∈T.image (slabletPointLabel j n h),directionGridSpread h (slabletUnionDirections j n h T v.1 v.2) s ((L*C)*(2*K)*K)
  unionComparable:∀v∈T.image (slabletPointLabel j n h),∀w∈T.image (slabletPointLabel j n h),
    ((slabletUnionDirections j n h T v.1 v.2).card:ℝ)≤(2*K)^2*(slabletUnionDirections j n h T w.1 w.2).card
  affineSlabletComparable:∀F∈T.image (coarseAffineForPair j n),
    let V:=fiberSet T (coarseAffineForPair j n) F
    let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
    ∀b∈V.image (slabletMidAffine j n h),∀c∈V.image (slabletMidAffine j n h),
      ((actualFiberImage V (slabletMidAffine j n h) X b).card:ℝ)≤(2*K)^2*(actualFiberImage V (slabletMidAffine j n h) X c).card

lemma actual_point_count_upper {k m:ℕ}{T:Finset (ActualIncidence k m)}{P:Finset (Param (k+m))}
    {S:Param (k+m)→Finset (Lattice (k*m))}{M:ℕ}
    (hT:T⊆actualIncidences P S)(hS:∀p∈P,(S p).card=M):
    T.card≤(T.image Prod.fst).card*M:=by
  rw [actualIncidence_point_sum]
  calc
    _≤∑_p∈T.image Prod.fst,M:=Finset.sum_le_sum fun p hp=>by
      obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
      have hpP:p∈P:=hzp ▸ (actualIncidences_mem.mp (hT hz)).1
      rw [←hS p hpP,←incidencePointDirections_initial P S p hpP]
      exact Finset.card_le_card (incidencePointDirections_mono hT p)
    _=_:=by simp

/-- For a fixed intermediate actual affine cell, its coarse parent is
already determined. Therefore global (affine,slablet) image counts
coincide with the restricted local counts, up to the trivial injective
pairing of the fixed coarse slab label. -/
lemma actual_mid_slablet_fiber_card {k m j n h:ℕ}(I:Finset (ActualIncidence k m))
    (F:AffineGridCode k m)(b:AffineGridCode k m)(hb:affineCodeParent (n+h) n b=F):
    let V:=fiberSet I (coarseAffineForPair j n) F
    let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
    (actualFiberImage V (slabletMidAffine j n h) X b).card=
      (actualFiberImage I (slabletMidAffine j n h) (slabletPointLabel j n h) b).card:=by
  let V:=fiberSet I (coarseAffineForPair j n) F
  let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
  let A:=actualFiberImage V (slabletMidAffine j n h) X b
  let B:=actualFiberImage I (slabletMidAffine j n h) (slabletPointLabel j n h) b
  have HE:A.image (fun x=>(F,x))=B:=by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,rfl⟩:=mem_image_actual.mp hw
      obtain ⟨z,hz,hb,hx⟩:=actualFiberImage_mem.mp hx
      exact actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,hb,Prod.ext (mem_fiberSet_actual.mp hz).2 hx⟩
    · intro hw
      obtain ⟨z,hz,hzb,rfl⟩:=actualFiberImage_mem.mp hw
      have hzF:coarseAffineForPair j n z=F:=by rw [←slabletMidAffine_parent (h:=h) z,hzb,hb]
      exact mem_image_actual.mpr ⟨X z,actualFiberImage_mem.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,hzF⟩,hzb,rfl⟩,Prod.ext hzF.symm rfl⟩
  change A.card=B.card
  rw [←HE,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)]

/-- Actual protected large refinement with arbitrarily small additional
power cost. The reciprocal protection factor is bounded by the fixed
polynomial determined by five observation maps and their pairs. -/
theorem actual_large_refinement {k m J:ℕ}{b:ℝ}(hb:0<b):
    ∃J0:ℕ,∀j≥J0,∀n h:ℕ,n≤j→h≤j-n→∀P:Finset (Param (k+m)),P.Nonempty→
      GridPoints (dyScale j) P→(∀p∈P,p∈unitCube (k+m))→
      ∀{M:ℕ},∀S:Param (k+m)→Finset (Lattice (k*m)),(∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→0<M→
      ∀s C L E:ℝ,0<C→1≤L→∀R:PreparedNonsticky k m j n J M P S s C L E,
      ∃K:ℝ,0<K∧K≤dyScale j^(-b)∧Nonempty (LargeRefined k m j n h M P S R.I s C L K):=by
  have hE:=protectedTreeLoss_subpower (k+m+k*m) 30 hb
  obtain ⟨J0,hJ⟩:=eventually_atTop.mp hE
  refine ⟨J0,?_⟩
  intro j hj n h hn hh P hP hPg hBox M S hS hDir hM s C L E hC hL R
  let I:=R.I
  let K:=protectedTreeLoss 30 I.card
  let κ:=1/K
  have hK:0<K:=by unfold K protectedTreeLoss;positivity
  have hκ:0<κ:=one_div_pos.mpr hK
  have hL0:0<L:=by linarith only [hL]
  have hIc:I.card≤2^((j+2)*(k+m+k*m)):=by
    refine (Finset.card_le_card R.sub).trans ?_
    have H:=(actual_grid_configuration_bound (j:=j) (J:=j) le_rfl P hP hPg hBox S M hS
      (fun p hp g hg=>strictGridDirection_unit (hDir p hp g hg))).1
    rw [actualIncidences_card]
    exact (show (∑p∈P,(S p).card)=P.card*M by
      calc
        _=∑_p∈P,M:=Finset.sum_congr rfl fun p hp=>hS p hp
        _=_:=by simp).trans_le H
  obtain ⟨T,hTI,hTN,hRet,hPro,hPair,hC0,hCpair,hCimg⟩:=actual_joint_pair_regularize (R:=5) (by norm_num) I R.nonempty (largeObservation k m j n h)
  have hKappa:1/(2*((5+5*5:ℕ):ℝ)*((Nat.log 2 I.card+1:ℕ):ℝ)^(5+5*5))=κ:=rfl
  rw [hKappa] at hPro hPair hC0 hCpair hCimg
  have hInv:κ⁻¹=K:=by unfold κ;rw [one_div,inv_inv]
  have hDiv:2/κ=2*K:=by rw [div_eq_mul_inv,hInv]
  rw [hDiv] at hC0 hCpair hCimg
  have hPointPro:Protected I T (Prod.fst:ActualIncidence k m→Param (k+m)) κ:=hPro 0
  have hXPro:Protected I T (slabletPointLabel j n h) κ:=hPro 2
  have hMass:∀p∈T.image Prod.fst,(M:ℝ)≤L*K*(incidencePointDirections T p).card:=by
    intro p hp
    have H:=hPointPro p (mem_image_actual.mpr (mem_image_actual.mp hp))
    rw [←incidencePointDirections_card,←incidencePointDirections_card] at H
    have hP0:p∈I.image Prod.fst:=by
      obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
      exact mem_image_actual.mpr ⟨z,hTI hz,hzp⟩
    have HP:((incidencePointDirections I p).card:ℝ)≤K*(incidencePointDirections T p).card:=by
      calc
        _≤((incidencePointDirections T p).card:ℝ)/κ:=(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using H)
        _=_:=by rw [div_eq_mul_inv,hInv,mul_comm]
    exact (R.mass p hP0).trans ((mul_le_mul_of_nonneg_left HP hL0.le).trans_eq (by ring))
  have hILower:(P.card:ℝ)*(M:ℝ)≤L^2*I.card:=by
    have H:((I.image Prod.fst).card:ℝ)*(M:ℝ)≤L*I.card:=by
      rw [actualIncidence_point_sum,Nat.cast_sum,Finset.mul_sum]
      have H1:=Finset.sum_le_sum (fun p hp=>R.mass p hp)
      simpa only [Finset.sum_const,nsmul_eq_mul] using H1
    calc
      _≤(L*((I.image Prod.fst).card:ℝ))*(M:ℝ):=mul_le_mul_of_nonneg_right R.density (Nat.cast_nonneg _)
      _=L*(((I.image Prod.fst).card:ℝ)*(M:ℝ)):=by ring
      _≤L*(L*(I.card:ℝ)):=mul_le_mul_of_nonneg_left H hL0.le
      _=_:=by ring
  have hRetK:(I.card:ℝ)≤K*T.card:=by
    have H:0<2*((Nat.log 2 I.card+1:ℕ):ℝ)^(5+5*5):=by positivity
    have H0:(I.card:ℝ)/(2*((Nat.log 2 I.card+1:ℕ):ℝ)^(5+5*5))≤T.card:=hRet
    have H1: (I.card:ℝ)≤(T.card:ℝ)*(2*((Nat.log 2 I.card+1:ℕ):ℝ)^(5+5*5)):=(div_le_iff₀ H).mp H0
    refine H1.trans ?_
    unfold K protectedTreeLoss
    calc
      _=2*((Nat.log 2 I.card+1:ℕ):ℝ)^30*(T.card:ℝ):=by norm_num <;> ring
      _≤_:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num: (2:ℝ)≤2*(30:ℕ)) (pow_nonneg (by positivity) 30))
        (Nat.cast_nonneg _)
  have hTUp:=actual_point_count_upper (hTI.trans R.sub) hS
  have hDensity:(P.card:ℝ)≤L^2*K*(T.image Prod.fst).card:=by
    apply (le_of_mul_le_mul_right ?_ (show 0<(M:ℝ) by exact_mod_cast hM))
    calc
      _≤L^2*I.card:=hILower
      _≤L^2*(K*T.card):=mul_le_mul_of_nonneg_left hRetK (sq_nonneg L)
      _≤L^2*(K*((T.image Prod.fst).card*M)):=by gcongr;exact_mod_cast hTUp
      _=_:=by ring
  have hSpread:=protected_pointDirections_spread hTI hκ (mul_nonneg hL0.le hC.le) hPointPro R.pointSpread
  rw [hInv] at hSpread
  have hXDC:∀v∈T.image (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)),
      ∀w∈T.image (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)),
      ((fiberSet T (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)) v).card:ℝ)≤2*K*(fiberSet T (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)) w).card:=by
    intro v hv w hw
    exact hCpair 2 3 v (mem_image_actual.mpr (mem_image_actual.mp hv)) w (mem_image_actual.mpr (mem_image_actual.mp hw))
  have hUnSp:=actual_protected_slablet_union hh hTI (mul_nonneg hL0.le hC.le) (show 0<2*K by positivity) hκ R.slabSpread hXPro hXDC
  have hUnSp':∀a∈T.image (slabletPointLabel j n h),directionGridSpread h (slabletUnionDirections j n h T a.1 a.2) s ((L*C)*(2*K)*K):=by
    intro a ha
    have H:=hUnSp a ha
    rw [div_eq_mul_inv,hInv] at H
    exact H
  refine ⟨K,hK,hJ j hj I.card hIc,⟨⟨T,hTN,hTI,hDensity,hMass,hSpread,?_,?_,hUnSp',?_,?_⟩⟩⟩
  · intro v hv w hw
    exact hCpair 0 1 v (mem_image_actual.mpr (mem_image_actual.mp hv)) w (mem_image_actual.mpr (mem_image_actual.mp hw))
  · intro p hp q hq
    exact actualFiberImage_compare_of_instances (hCimg 0 1 p (mem_image_actual.mpr (mem_image_actual.mp hp)) q (mem_image_actual.mpr (mem_image_actual.mp hq)))
  · intro v hv w hw
    have H:=hCimg 2 3 v (mem_image_actual.mpr (mem_image_actual.mp hv)) w (mem_image_actual.mpr (mem_image_actual.mp hw))
    exact actualFiberImage_compare_of_instances H
  · intro F hF V X b hb c hc
    obtain ⟨z,hz,hzb⟩:=mem_image_actual.mp hb
    obtain ⟨w,hw,hwc⟩:=mem_image_actual.mp hc
    have hbF:affineCodeParent (n+h) n b=F:=by rw [←hzb,slabletMidAffine_parent];exact (mem_fiberSet_actual.mp hz).2
    have hcF:affineCodeParent (n+h) n c=F:=by rw [←hwc,slabletMidAffine_parent];exact (mem_fiberSet_actual.mp hw).2
    rw [actual_mid_slablet_fiber_card T F b hbF,actual_mid_slablet_fiber_card T F c hcF]
    exact actualFiberImage_compare_of_instances (hCimg 4 2 b (mem_image_actual.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,hzb⟩) c (mem_image_actual.mpr ⟨w,(mem_fiberSet_actual.mp hw).1,hwc⟩))
end
end R339.CSWZ
