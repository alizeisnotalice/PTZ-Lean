import R339.CSWZFurstRegularRefine
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def regularStepLoss (d N:ℕ)(t:ℝ):ℝ:=
  2*((N:ℝ)+1)*(furstQloss N+furstLocalLoss N)+(5:ℝ)^d*((2:ℝ)^t+1)+16*(furstLoss N:ℝ)*(N+1)+1

lemma regularStepLoss_bounds (d N:ℕ)(t:ℝ):
    let K:=regularStepLoss d N t
    1≤K∧2*((N:ℝ)+1)*furstQloss N≤K∧2*((N:ℝ)+1)*furstLocalLoss N≤K∧
      (5:ℝ)^d*2^t≤K∧(5:ℝ)^d≤K∧(furstLoss N:ℝ)≤K∧((16*furstLoss N*(N+1):ℕ):ℝ)≤K:=by
  unfold regularStepLoss
  have hQ:0≤(furstQloss N:ℝ):=by positivity
  have hW:0≤(furstLocalLoss N:ℝ):=by positivity
  have hA:0≤(furstLoss N:ℝ):=by positivity
  have hN:0≤(N:ℝ):=Nat.cast_nonneg _
  have hT:0≤(2:ℝ)^t:=Real.rpow_nonneg (by norm_num) _
  have hD:0≤(5:ℝ)^d:=by positivity
  push_cast
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hN hA,mul_nonneg hD hT]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hW,mul_nonneg hD hT,mul_nonneg hN hA]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hD hT,mul_nonneg hN hA]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hN hA]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hN hA,mul_nonneg hD hT]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hN hA,mul_nonneg hD hT]
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hD hT]

structure FurstRegularStep (k m j n a M N:ℕ)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(t γ C:ℝ) where
  P0:Finset (Param (k+m))
  P0_sub:P0⊆P
  split:FurstSplitData k m j n a M N P0 S γ C
  coarse_regular:RegularGridSupport n split.Q t (regularStepLoss (k+m) N t*C^2)
  zoom_regular:∀q∈split.Q,RegularGridSupport (j-n) (zoomPoints n q (split.W q)) t (regularStepLoss (k+m) N t*C^2)
  coarse_dir:∀q∈split.Q,∀g∈split.T q,gridCenter (dyScale n) g∈unitCube (k*m)
  zoom_dir:∀q∈split.Q,∀p∈split.W q,∀g∈split.Z q p,gridCenter (dyScale (j-n)) g∈unitCube (k*m)

theorem actual_furst_regular_step {k m j n a:ℕ}(hn:n≤j)(ha:a≤n)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(M N:ℕ)(hM:0<M)(hMN:M≤2^N)
    (hN:P.card*M≤2^N)(t γ C:ℝ)(ht:0≤t)(hC:1≤C)(hReg:RegularGridSupport j P t C)
    (hS:∀p∈P,(S p).card=M)(hDir:∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m))
    (hSp:∀p∈P,directionGridSpread j (S p) γ C):
    Nonempty (FurstRegularStep k m j n a M N P S t γ C):=by
  let d:=k+m
  let K:=regularStepLoss d N t
  let Δ:=dyScale n
  let δ:=dyScale j
  let s:=dyScale (j-n)
  have hΔ:=dyScale_pos n
  have hδ:=dyScale_pos j
  have hs:=dyScale_pos (j-n)
  have hδΔ:=dyScale_le n j hn
  have hδE:δ=Δ*s:=by unfold δ Δ s;rw [←dyScale_mul,Nat.add_sub_of_le hn]
  have hRatio:Δ/δ=s⁻¹:=by rw [hδE];field_simp [hΔ.ne',hs.ne']
  have hC0:0≤C:=by linarith
  have hCsq:C≤C^2:=by nlinarith only [hC,mul_nonneg hC0 (sub_nonneg.mpr hC)]
  obtain ⟨hK1,hKQ,hKW,hKC,hKZ,hKA,hKSp⟩:=regularStepLoss_bounds d N t
  have hKC':0≤K*C^2:=mul_nonneg (by linarith only [hK1]) (sq_nonneg C)
  have hNP:P.card≤2^N:=(Nat.le_mul_of_pos_right _ hM).trans hN
  obtain ⟨P0,hP0,H,hH,hRet,hFib⟩:=select_point_fiber_mass P hReg.1 n N hNP
  have hP0N:P0.Nonempty:=by
    apply Finset.card_pos.mp
    by_cases he:P0.card=0
    · rw [he,mul_zero] at hRet
      exact False.elim ((Nat.not_le_of_lt hReg.1.card_pos) hRet)
    · exact Nat.pos_of_ne_zero he
  have hP0Grid:=gridPoint_subset hReg.2.1 hP0
  obtain ⟨D⟩:=actual_furst_multiscale_split hn ha P0 (fun p hp=>hReg.2.2.1 p (hP0 hp)) S M N hM hMN
    (fun p hp=>hS p (hP0 hp))
    (fun p hp g hg v=>abs_le.mpr ⟨by linarith [(hDir p (hP0 hp) g hg v).1],(hDir p (hP0 hp) g hg v).2⟩)
    ((Nat.mul_le_mul_right _ (Finset.card_le_card hP0)).trans hN) γ C hC0 (fun p hp=>hSp p (hP0 hp))
  let B:=coarsePoints n P0
  have hB:B.Nonempty:=hP0N.image _
  have hBN:0<B.card:=hB.card_pos
  have hUpperB:(B.card:ℝ)≤C*Δ^(-t):=by
    have H':B.card=projectionCoverCount Δ P0:=by
      unfold B coarsePoints snap projectionCoverCount Δ
      calc
        _=((P0.image (gridIndex (dyScale n))).image (gridCenter (dyScale n))).card:=by rw [Finset.image_image];rfl
        _=_:=Finset.card_image_of_injective _ (gridCenter_injective hΔ)
    -- snap is gridCenter ∘ gridIndex, so cardinal is actual cover count.
    have H'':(projectionCoverCount Δ P0:ℝ)≤C*(1/Δ)^t:=by
      have H:=hReg.2.2.2.2 0 Δ 1 hδΔ (dyScale_le_one n)
      rw [unit_closedPart_eq hReg.2.2.1] at H
      exact (by exact_mod_cast coverCount_mono Δ hP0 : (projectionCoverCount Δ P0:ℝ)≤projectionCoverCount Δ P).trans H
    rw [H',Real.rpow_neg hΔ.le,←Real.inv_rpow hΔ.le]
    simpa only [one_div] using H''
  have hUpperH:(H:ℝ)≤C*s^(-t):=by
    obtain ⟨q,hq⟩:=hB
    have hHq: H≤(pointFiber n P0 q).card:=(hFib q hq).1
    have hSub:pointFiber n P0 q⊆closedPart P q Δ:=by
      intro p hp
      obtain ⟨hp',hh⟩:=Finset.mem_filter.mp hp
      refine closedPart_mem.mpr ⟨hP0 hp',?_⟩
      rw [←hh]
      exact snap_dist hΔ p
    have H': (projectionCoverCount δ (pointFiber n P0 q):ℝ)≤C*(Δ/δ)^t:=
      (by exact_mod_cast coverCount_mono δ hSub : (projectionCoverCount δ (pointFiber n P0 q):ℝ)≤projectionCoverCount δ (closedPart P q Δ)).trans (hReg.2.2.2.2 q δ Δ le_rfl hδΔ)
    have he:projectionCoverCount δ (pointFiber n P0 q)=(pointFiber n P0 q).card:=gridPoint_card hδ (gridPoint_subset hP0Grid (Finset.filter_subset _ _))
    rw [he,hRatio,Real.inv_rpow hs.le,←Real.rpow_neg hs.le] at H'
    exact (by exact_mod_cast hHq : (H:ℝ)≤(pointFiber n P0 q).card).trans H'
  have hLowerP:δ^(-t)≤C*((N:ℝ)+1)*P0.card:=
    hReg.2.2.2.1.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hRet : (P.card:ℝ)≤((N:ℝ)+1)*P0.card) hC0).trans_eq (by ring))
  have hP0Upper:(P0.card:ℝ)≤2*(H:ℝ)*B.card:=by
    have H':P0.card≤2*H*B.card:=by
      rw [←pointFiber_card_sum P0]
      calc
        _≤∑_q∈B,2*H:=Finset.sum_le_sum (fun q hq=>(hFib q hq).2.le)
        _=_:=by simp;ring
    exact_mod_cast H'
  have hDsplit:δ^(-t)=Δ^(-t)*s^(-t):=by rw [hδE,Real.mul_rpow hΔ.le hs.le]
  have hLowerB:Δ^(-t)≤(2*((N:ℝ)+1)*C^2)*B.card:=by
    apply (mul_le_mul_right (Real.rpow_pos_of_pos hs _)).mp
    rw [←hDsplit]
    exact hLowerP.trans ((mul_le_mul_of_nonneg_left hP0Upper (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUpperH (by norm_num:0≤(2:ℝ))) (Nat.cast_nonneg _)) (by positivity)).trans_eq (by ring)))
  have hLowerH:s^(-t)≤(2*((N:ℝ)+1)*C^2)*H:=by
    apply (mul_le_mul_left (Real.rpow_pos_of_pos hΔ _)).mp
    rw [←hDsplit]
    exact hLowerP.trans ((mul_le_mul_of_nonneg_left hP0Upper (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUpperB (by positivity:0≤2*(H:ℝ))) (by positivity)).trans_eq (by ring)))
  have hQlower:Δ^(-t)≤K*C^2*D.Q.card:=by
    refine hLowerB.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast D.Q_ret : (B.card:ℝ)≤(furstQloss N:ℝ)*D.Q.card) (by positivity)).trans ?_)
    calc
      _= (2*((N:ℝ)+1)*furstQloss N)*C^2*D.Q.card:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKQ (sq_nonneg C)) (Nat.cast_nonneg _)
  have hWlower:∀q∈D.Q,s^(-t)≤K*C^2*(D.W q).card:=by
    intro q hq
    have H':H≤furstLocalLoss N*(D.W q).card:=((hFib q (D.Q_sub hq)).1).trans (D.W_ret q hq)
    refine hLowerH.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast H' : (H:ℝ)≤(furstLocalLoss N:ℝ)*(D.W q).card) (by positivity)).trans ?_)
    calc
      _=(2*((N:ℝ)+1)*furstLocalLoss N)*C^2*(D.W q).card:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKW (sq_nonneg C)) (Nat.cast_nonneg _)
  have hQsub:D.Q⊆P.image (snap Δ):=D.Q_sub.trans (Finset.image_subset_image hP0)
  have hQGrid:=gridPoint_subset (snap_grid Δ P) hQsub
  have hQPos:D.Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_cases he:D.Q.card=0
    · rw [he,Nat.cast_zero,mul_zero] at hQlower
      exact False.elim ((not_le_of_gt (Real.rpow_pos_of_pos hΔ _)) hQlower)
    · exact Nat.pos_of_ne_zero he
  have hQReg:RegularGridSupport n D.Q t (K*C^2):=by
    refine ⟨hQPos,hQGrid,fun p hp=>by obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp (hQsub hp);exact snap_unit hΔ (hReg.2.2.1 z hz),hQlower,?_⟩
    intro x r R hr hR
    have hr0:=hΔ.trans_le hr
    have hR0:=hr0.trans_le hR
    have hBound:=closedPart_image_snap_cover P Δ hΔ x hr hR
    have hSub:closedPart D.Q x R⊆closedPart (P.image (snap Δ)) x R:=fun p hp=>closedPart_mem.mpr ⟨hQsub (closedPart_mem.mp hp).1,(closedPart_mem.mp hp).2⟩
    have H:= hReg.2.2.2.2 x r (R+Δ) (hδΔ.trans hr) (by linarith)
    have hRat:((R+Δ)/r)^t≤(2:ℝ)^t*(R/r)^t:=by
      rw [←Real.mul_rpow (by norm_num) (div_nonneg hR0.le hr0.le)]
      have H:R+Δ≤2*R:=by linarith only [hr,hR]
      exact Real.rpow_le_rpow (by positivity) ((div_le_div_of_nonneg_right H hr0.le).trans_eq (by ring)) ht
    calc
      _ ≤ (5:ℝ)^d*projectionCoverCount r (closedPart P x (R+Δ)):=by exact_mod_cast (coverCount_mono r hSub).trans hBound
      _ ≤ (5:ℝ)^d*(C*((R+Δ)/r)^t):=mul_le_mul_of_nonneg_left H (by positivity)
      _ ≤ (5:ℝ)^d*(C*(2^t*(R/r)^t)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRat hC0) (by positivity)
      _=(5:ℝ)^d*2^t*C*(R/r)^t:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul hKC hCsq hC0 (by linarith only [hK1])) (Real.rpow_nonneg (div_nonneg hR0.le hr0.le) _)
  have hWsub:∀q∈D.Q,D.W q⊆P:=fun q hq p hp=>hP0 (Finset.mem_filter.mp (D.W_sub q hq hp)).1
  have hWq:∀q∈D.Q,∀p∈D.W q,snap Δ p=q:=fun q hq p hp=>(Finset.mem_filter.mp (D.W_sub q hq hp)).2
  refine ⟨⟨P0,hP0,D,hQReg,?_,?_,?_⟩⟩
  · intro q hq
    let W:=D.W q
    have hPos:W.Nonempty:=by
      apply Finset.card_pos.mp
      by_cases he:W.card=0
      · have H:=hWlower q hq
        change s^(-t)≤K*C^2*W.card at H
        rw [he,Nat.cast_zero,mul_zero] at H
        exact False.elim ((not_le_of_gt (Real.rpow_pos_of_pos hs _)) H)
      · exact Nat.pos_of_ne_zero he
    refine ⟨hPos.image _,zoomPoints_grid hn W (gridPoint_subset hReg.2.1 (hWsub q hq)) q (hWq q hq),?_,?_,?_⟩
    · intro p hp
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
      unfold zoomMap
      rw [←hWq q hq z hz]
      exact zoom_point_unit (j:=j) z
    · rw [zoomPoints_card]
      exact hWlower q hq
    · intro x r R hr hR
      have hr0:=hs.le.trans hr
      have hR0:=hr0.trans hR
      exact (zoom_closedPart_cover hn q P W (hWsub q hq) t C hReg x r R hr hR).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hKZ hCsq hC0 (by linarith only [hK1])) (Real.rpow_nonneg (div_nonneg hR0 hr0) _))
  · intro q hq g hg
    obtain ⟨p,hp,v,hv,rfl⟩:=D.T_parent q hq g hg
    exact snap_unit hΔ (hDir p (hP0 (Finset.mem_filter.mp hp).1) v hv)
  · intro q hq p hp g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hg)
    exact snap_unit hs (hDir p (hWsub q hq hp) v (D.fine_sub q hq p hp hv))

end
end R339.CSWZ
