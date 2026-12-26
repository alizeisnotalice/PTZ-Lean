import R339.CSWZSlabletCoarseDirections
import R339.CSWZFurstPathState
import R339.CSWZTreeLossBudget
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

theorem actualIncidence_point_sum {k m:ℕ}(I:Finset (ActualIncidence k m)):
    I.card=∑p∈I.image Prod.fst,(incidencePointDirections I p).card:=by
  rw [actual_cluster_card_sum I Prod.fst (I.image Prod.fst) (fun z hz=>Finset.mem_image_of_mem _ hz)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [incidencePointDirections_card]
  rfl

/-- Full actual prepared non-sticky incidence configuration; all
point and affine labels retain their original finite geometry.
The loss power is arbitrary and independent of the non-sticky scale. -/
structure PreparedNonsticky (k m j n J M:ℕ)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(s C L E:ℝ) where
  I:Finset (ActualIncidence k m)
  nonempty:I.Nonempty
  sub:I⊆actualIncidences P S
  unique:UniqueSlabPerSlope j n I
  density:(P.card:ℝ)≤L*(I.image Prod.fst).card
  mass:∀p∈I.image Prod.fst,(M:ℝ)≤L*(incidencePointDirections I p).card
  pointSpread:∀p∈I.image Prod.fst,directionGridSpread j (incidencePointDirections I p) s (L*C)
  slabSpread:∀p F,(p,F)∈I.image (pointSlabLabel j n)→directionGridSpread (j-n) (localSlabDirections j n I p F) s (L*C)
  pointComparable:∀p∈I.image Prod.fst,∀q∈I.image Prod.fst,((incidencePointDirections I p).card:ℝ)≤L*(incidencePointDirections I q).card
  slabComparable:∀p F,(p,F)∈I.image (pointSlabLabel j n)→∀q G,(q,G)∈I.image (pointSlabLabel j n)→
    ((localSlabDirections j n I p F).card:ℝ)≤L*(localSlabDirections j n I q G).card
  gx:ℕ→ℝ
  gxMono:Monotone gx
  gx0:gx 0=0
  gxDesc:∀a b:ℕ,a≤b→b≤J→∀w∈I.image (slabPointTree j n J a),
    |Real.log ((descSet I (slabPointTree j n J) a b w).card:ℝ)/Real.log 2-(gx b-gx a)|≤E
  gy:ℕ→ℝ
  gyMono:Monotone gy
  gy0:gy 0=0
  gyDesc:∀a b:ℕ,a≤b→b≤J→∀w∈I.image (slabDirectionTree j n J a),
    |Real.log ((descSet I (slabDirectionTree j n J) a b w).card:ℝ)/Real.log 2-(gy b-gy a)|≤E

/-- Actual initial refinement and both sparse trees with arbitrary
subpower losses and uniform sublinear branching error. -/
theorem actual_nonsticky_prepare (k m J:ℕ){a:ℝ}(ha:0<a):
    ∃J0:ℕ,∀j≥J0,∀n≤j,∀P:Finset (Param (k+m)),P.Nonempty→
      GridPoints (dyScale j) P→(∀p∈P,p∈unitCube (k+m))→
      ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→
      ∀s C:ℝ,0<C→(∀p∈P,directionGridSpread j (S p) s C)→
      ∃E:ℝ,E≤a*(j:ℝ)∧Nonempty (PreparedNonsticky k m j n J M P S s C (dyScale j^(-a)) E):=by
  let R:=3*(J+1)
  let D:=k+m+k*m
  let K:ℝ:=((4*m+5:ℕ)^k:ℝ)
  have hK:0<K:=by unfold K;positivity
  have hK1:1≤K:=by unfold K;exact_mod_cast Nat.one_le_pow k (4*m+5) (by omega)
  have hR:0<R:=by unfold R;positivity
  let W:=fun j:ℕ=>4*K*(8:ℝ)^(k*m)*((j:ℝ)+2)
  have hPol:SubexpBudget W:=by
    unfold W
    apply subexpBudget_mul (subexpBudget_const (by positivity))
    exact subexpBudget_add subexpBudget_natCast (subexpBudget_const (by norm_num))
  let b:=a/4
  have hb:0<b:=by unfold b;positivity
  have hEvent:∀ᶠ j:ℕ in atTop,W j≤dyScale j^(-b)∧
      ∀N:ℕ,N≤2^((j+2)*D)→2*protectedTreeLoss R N≤dyScale j^(-b)∧
      2*Real.log (2*protectedTreeLoss R N)/Real.log 2≤(2*b)*(j:ℝ):=by
    filter_upwards [hPol.2 b hb,protectedTreeLog_sublinear D R hR hb] with j hW hLog
    exact ⟨hW,hLog⟩
  obtain ⟨J0,hJ⟩:=eventually_atTop.mp hEvent
  refine ⟨J0,?_⟩
  intro j hj n hn P hPn hPg hBox M hM S hS hDir s C hC hSp
  obtain ⟨T,hTS,hMass,hUnique,hTSsp,hTSslab⟩:=actual_initial_slablet_refine hn P hBox S s C hC hDir hSp
  let U:=actualIncidences P T
  let V:=actualIncidences P S
  have hTV:U⊆V:=fun z hz=>actualIncidences_mem.mpr ⟨(actualIncidences_mem.mp hz).1,
    hTS _ (actualIncidences_mem.mp hz).1 (actualIncidences_mem.mp hz).2⟩
  have hUn:U.Nonempty:=by
    obtain ⟨p,hp⟩:=hPn
    have H:=hMass p hp
    rw [hS p hp] at H
    have hTn:0<(T p).card:=by
      by_contra! h0
      rw [show (T p).card=0 by omega,Nat.cast_zero,mul_zero] at H
      exact (not_le_of_gt (show 0<(M:ℝ) by exact_mod_cast hM)) H
    obtain ⟨g,hg⟩:=Finset.card_pos.mp hTn
    exact ⟨(p,g),actualIncidences_mem.mpr ⟨hp,hg⟩⟩
  have hVcard:V.card=P.card*M:=by
    unfold V
    rw [actualIncidences_card]
    calc
      _=∑_p∈P,M:=Finset.sum_congr rfl fun p hp=>hS p hp
      _=_:=by simp
  have hUbound:U.card≤2^((j+2)*D):=by
    have H:=(actual_grid_configuration_bound (j:=j) (J:=j) le_rfl P hPn hPg hBox S M hS
      (fun p hp g hg=>strictGridDirection_unit (hDir p hp g hg))).1
    rw [←hVcard] at H
    exact (Finset.card_le_card hTV).trans H
  let Q:=protectedTreeLoss R U.card
  let κ:=1/Q
  let E:=2*Real.log (2*Q)/Real.log 2
  let L:=dyScale j^(-a)
  have hQ:0<Q:=by unfold Q protectedTreeLoss;positivity
  have hκ:0<κ:=one_div_pos.mpr hQ
  have hL:0<L:=Real.rpow_pos_of_pos (dyScale_pos j) _
  have hW:W j≤dyScale j^(-b):=(hJ j hj).1
  have hQ2:2*Q≤dyScale j^(-b):=((hJ j hj).2 U.card hUbound).1
  have hE:E≤(2*b)*(j:ℝ):=((hJ j hj).2 U.card hUbound).2
  have hQL:W j*Q≤L:=by
    have hQ1:Q≤dyScale j^(-b):=by nlinarith only [hQ2,hQ]
    calc
      _≤dyScale j^(-b)*dyScale j^(-b):=mul_le_mul hW hQ1 hQ.le (Real.rpow_nonneg (dyScale_pos j).le _)
      _=dyScale j^(-(2*b)):=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring
      _≤L:=Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one _) (by unfold b;linarith only [ha])
  have hWK:2*K≤W j:=by
    have H:1≤(8:ℝ)^(k*m):=one_le_pow₀ (by norm_num)
    unfold W
    calc
      _≤4*K:=by linarith only [hK]
      _=4*K*1*1:=by ring
      _≤_:=mul_le_mul (mul_le_mul_of_nonneg_left H (by positivity)) (by linarith only [Nat.cast_nonneg (α:=ℝ) j]:1≤(j:ℝ)+2) (by positivity) (by positivity)
  have hWF:K*(2*(8:ℝ)^(k*m)*((j:ℝ)+2))≤W j:=by
    unfold W
    have H:0≤K*(2*(8:ℝ)^(k*m)*((j:ℝ)+2)):=by positivity
    nlinarith only [H]
  have hW2:2≤W j:=(show 2≤2*K by linarith only [hK1]).trans hWK
  have hLmass:2*K*Q≤L:=(mul_le_mul_of_nonneg_right hWK hQ.le).trans hQL
  have hLfine:Q*(K*(2*(8:ℝ)^(k*m)*((j:ℝ)+2)))≤L:=by rw [mul_comm];exact (mul_le_mul_of_nonneg_right hWF hQ.le).trans hQL
  have hLcomp:2*Q≤L:=(mul_le_mul_of_nonneg_right hW2 hQ.le).trans hQL
  have hUPoint:∀p∈U.image Prod.fst,directionGridSpread j (incidencePointDirections U p) s (2*K*C):=by
    intro p hp
    obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
    have hpP:p∈P:=hzp ▸ (actualIncidences_mem.mp hz).1
    rw [incidencePointDirections_initial P T p hpP]
    exact hTSsp p hpP
  obtain ⟨I,hIU,hIn,hRet,hProt,hProtF,hPS,hFS,hPC,hFC,hX,hY⟩:=
    actual_slablet_joint_regularize U hUn J (by positivity:0≤2*K*C) (by positivity:0≤K*(2*(8:ℝ)^(k*m)*(j+2)*C)) hUPoint hTSslab
  -- Normalize the exact protection coefficient and logarithmic loss
  have hKappa:1/(2*((3*(J+1):ℕ):ℝ)*((Nat.log 2 U.card+1:ℕ):ℝ)^(3*(J+1)))=κ:=rfl
  rw [hKappa] at hProt hProtF hPS hFS hPC hFC hX hY
  have hInv:κ⁻¹=Q:=by unfold κ;rw [one_div,inv_inv]
  have hDiv:2/κ=2*Q:=by rw [div_eq_mul_inv,hInv]
  rw [hInv] at hPS hFS
  rw [hDiv] at hPC hFC
  have hMassI:∀p∈I.image Prod.fst,(M:ℝ)≤L*(incidencePointDirections I p).card:=by
    intro p hp
    obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
    have hpP:p∈P:=hzp ▸ (actualIncidences_mem.mp (hIU hz)).1
    have H:=hMass p hpP
    rw [hS p hpP] at H
    have HP:=hProt p (mem_image_actual.mpr (mem_image_actual.mp hp))
    rw [←incidencePointDirections_card,←incidencePointDirections_card] at HP
    rw [incidencePointDirections_initial P T p hpP] at HP
    have HT:((T p).card:ℝ)≤Q*(incidencePointDirections I p).card:=by
      calc
        _≤((incidencePointDirections I p).card:ℝ)/κ:=(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using HP)
        _=_:=by rw [div_eq_mul_inv,hInv,mul_comm]
    exact H.trans ((mul_le_mul_of_nonneg_left HT (by positivity)).trans_eq (by ring) |>.trans (mul_le_mul_of_nonneg_right hLmass (Nat.cast_nonneg _)))
  have hIUpper:I.card≤(I.image Prod.fst).card*M:=by
    rw [actualIncidence_point_sum]
    calc
      _≤∑_p∈I.image Prod.fst,M:=Finset.sum_le_sum fun p hp=>by
        obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
        have hpP:p∈P:=hzp ▸ (actualIncidences_mem.mp (hTV (hIU hz))).1
        rw [←hS p hpP,←incidencePointDirections_initial P S p hpP]
        exact Finset.card_le_card (incidencePointDirections_mono (hIU.trans hTV) p)
      _=_:=by simp
  have hULower:(P.card:ℝ)*(M:ℝ)≤2*K*U.card:=by
    rw [actualIncidences_card,Nat.cast_sum,Finset.mul_sum]
    have H:∑_p∈P,(M:ℝ)≤∑p∈P,2*K*(T p).card:=Finset.sum_le_sum fun p hp=>by rw [←hS p hp];exact hMass p hp
    simpa only [Finset.sum_const,nsmul_eq_mul] using H
  have hRetQ:(U.card:ℝ)≤Q*I.card:=by
    have H:0<2*((Nat.log 2 U.card+1:ℕ):ℝ)^R:=by positivity
    have H0:((U.card:ℝ)/(2*((Nat.log 2 U.card+1:ℕ):ℝ)^R))≤I.card:=hRet
    have H1: (U.card:ℝ)≤(I.card:ℝ)*(2*((Nat.log 2 U.card+1:ℕ):ℝ)^R):=(div_le_iff₀ H).mp H0
    unfold Q protectedTreeLoss
    have HR:1≤(R:ℝ):=by exact_mod_cast hR
    exact H1.trans (by nlinarith only [HR,mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) (pow_nonneg (by positivity:0≤((Nat.log 2 U.card+1:ℕ):ℝ)) R)])
  have hDensity:(P.card:ℝ)≤L*(I.image Prod.fst).card:=by
    apply (le_of_mul_le_mul_right ?_ (show 0<(M:ℝ) by exact_mod_cast hM))
    calc
      _≤2*K*U.card:=hULower
      _≤2*K*(Q*I.card):=mul_le_mul_of_nonneg_left hRetQ (by positivity)
      _≤2*K*(Q*((I.image Prod.fst).card*M)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hIUpper) hQ.le) (by positivity)
      _=(2*K*Q)*(I.image Prod.fst).card*M:=by ring
      _≤_:=by gcongr
  obtain ⟨gx,hgx,hgx0,hgxD⟩:=hX
  obtain ⟨gy,hgy,hgy0,hgyD⟩:=hY
  have hEE:E≤a*(j:ℝ):=hE.trans (by unfold b; nlinarith only [ha,Nat.cast_nonneg (α:=ℝ) j])
  refine ⟨E,hEE,⟨⟨I,hIn,hIU.trans hTV,?_,hDensity,hMassI,?_,?_,?_,?_,gx,hgx,hgx0,?_,gy,hgy,hgy0,?_⟩⟩⟩
  · intro z hz w hw hp he
    have hzU:=actualIncidences_mem.mp (hIU hz)
    have hwU:=actualIncidences_mem.mp (hIU hw)
    obtain ⟨p,g⟩:=z
    obtain ⟨q,v⟩:=w
    change p=q at hp
    subst q
    exact hUnique p hzU.1 g hzU.2 v hwU.2 he
  · intro p hp
    apply directionGridSpread_mono_constant _ (hPS p hp)
    calc
      _=(2*K*Q)*C:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hLmass hC.le
  · intro p F hp
    apply directionGridSpread_mono_constant _ (hFS p F hp)
    calc
      _=(Q*(K*(2*(8:ℝ)^(k*m)*((j:ℝ)+2))))*C:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hLfine hC.le
  · intro p hp q hq
    exact (hPC p hp q hq).trans (mul_le_mul_of_nonneg_right hLcomp (Nat.cast_nonneg _))
  · intro p F hp q G hq
    exact (hFC p F hp q G hq).trans (mul_le_mul_of_nonneg_right hLcomp (Nat.cast_nonneg _))
  · intro a b hab hb w hw
    have H:=hgxD a b hab hb w hw
    simpa only [E,hDiv] using H
  · intro a b hab hb w hw
    have H:=hgyD a b hab hb w hw
    simpa only [E,hDiv] using H
end
end R339.CSWZ
