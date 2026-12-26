import R339.CSWZUniformZoom
import R339.CSWZFurstRegularStep
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- A split relative to an actual uniform point reference, preserving
a controlled proportion on BOTH scales. This is stronger than
requiring regularity of the chosen actual subsets at a single
dimension and is the input for nonregular branching intervals. -/
structure FurstDensityStep (B k m j n M N:ℕ)(U P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(γ C:ℝ) where
  P0:Finset (Param (k+m))
  P0_sub:P0⊆P
  split:FurstSplitData k m (B*j) (B*n) 0 M N P0 S γ C
  Q_sub:split.Q⊆cubeParent B n U
  Q_nonempty:split.Q.Nonempty
  Q_density:((cubeParent B n U).card:ℝ)≤regularStepLoss (k+m) N 0*C*(split.Q.card:ℝ)
  zoom_sub:∀q∈split.Q,zoomPoints (B*n) q (split.W q)⊆uniformZoomLevel B n (j-n) U q
  zoom_nonempty:∀q∈split.Q,(split.W q).Nonempty
  zoom_density:∀q∈split.Q,((uniformZoomLevel B n (j-n) U q).card:ℝ)≤regularStepLoss (k+m) N 0*C*(split.W q).card
  coarse_dir:∀q∈split.Q,∀g∈split.T q,gridCenter (dyScale (B*n)) g∈unitCube (k*m)
  zoom_dir:∀q∈split.Q,∀p∈split.W q,∀g∈split.Z q p,gridCenter (dyScale (B*j-B*n)) g∈unitCube (k*m)

lemma uniform_fiber_density_split {B d j n:ℕ}(hn:n≤j){U P P0:Finset (Param d)}
    (hUGrid:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hP:P⊆U)(hP0:P0⊆P)(hP0n:P0.Nonempty)(H N:ℕ)(C:ℝ)(hC:0≤C)
    (hDensity:(U.card:ℝ)≤C*P.card)(hRet:P.card≤(N+1)*P0.card)
    (hBalance:∀q∈coarsePoints (B*n) P0,H≤(pointFiber (B*n) P0 q).card∧(pointFiber (B*n) P0 q).card<2*H):
    ∃V:ℕ,0<V∧(∀q∈cubeParent B n U,(pointFiber (B*n) U q).card=V)∧
      ((cubeParent B n U).card:ℝ)≤C*((N:ℝ)+1)*(coarsePoints (B*n) P0).card∧
      (V:ℝ)≤2*C*((N:ℝ)+1)*H:=by
  let R:=coarsePoints (B*n) P0
  let Q:=cubeParent B n U
  have hRsub:R⊆Q:=Finset.image_subset_image (hP0.trans hP)
  obtain ⟨V,hV,hVfib,hVcard⟩:=descendants_uniform hUGrid hU hn le_rfl
  rw [cubeParent_id hUGrid] at hVcard
  have hVF:∀q∈Q,(pointFiber (B*n) U q).card=V:=by
    intro q hq
    have H:=hVfib q hq
    unfold descendants at H
    rw [cubeParent_id hUGrid] at H
    exact H
  have hUQ:U.card=Q.card*V:=hVcard
  have hV1:0<(V:ℝ):=by exact_mod_cast hV
  have hQpos:0<(Q.card:ℝ):=by exact_mod_cast parentCard_pos U (cubeUniform_nonempty hU) (n:=n)
  have hP0Upper1:P0.card≤R.card*V:=by
    rw [←pointFiber_card_sum P0]
    calc
      _≤∑q∈R,V:=Finset.sum_le_sum fun q hq=>(Finset.card_le_card (Finset.filter_subset_filter _ (hP0.trans hP))).trans_eq (hVF q (hRsub hq))
      _=_:=by simp
  have hP0Upper2:P0.card≤2*H*R.card:=by
    rw [←pointFiber_card_sum P0]
    calc
      _≤∑q∈R,2*H:=Finset.sum_le_sum fun q hq=>(hBalance q hq).2.le
      _=_:=by simp;ring
  have hP0density:(U.card:ℝ)≤C*((N:ℝ)+1)*P0.card:=
    hDensity.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hRet : (P.card:ℝ)≤((N:ℝ)+1)*P0.card) hC).trans_eq (by ring))
  have hQdensity:(Q.card:ℝ)≤C*((N:ℝ)+1)*R.card:=by
    apply (mul_le_mul_right hV1).mp
    have HE:(U.card:ℝ)=(Q.card:ℝ)*(V:ℝ):=by exact_mod_cast hUQ
    rw [←HE]
    exact hP0density.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hP0Upper1 : (P0.card:ℝ)≤R.card*(V:ℝ)) (by positivity)).trans_eq (by ring))
  have hVdensity:(V:ℝ)≤2*C*((N:ℝ)+1)*H:=by
    apply (mul_le_mul_left hQpos).mp
    have HE:(U.card:ℝ)=(Q.card:ℝ)*(V:ℝ):=by exact_mod_cast hUQ
    rw [←HE]
    have hRle:(R.card:ℝ)≤(Q.card:ℝ):=by exact_mod_cast Finset.card_le_card hRsub
    have hP2:(P0.card:ℝ)≤2*(H:ℝ)*(Q.card:ℝ):=
      (show (P0.card:ℝ)≤2*(H:ℝ)*(R.card:ℝ) by exact_mod_cast hP0Upper2).trans
        (mul_le_mul_of_nonneg_left hRle (by positivity))
    exact hP0density.trans ((mul_le_mul_of_nonneg_left hP2 (by positivity)).trans_eq (by ring))

  exact ⟨V,hV,hVF,hQdensity,hVdensity⟩

lemma uniformZoom_final_eq {B d j n:ℕ}(hn:n≤j){U:Finset (Param d)}(hUGrid:GridPoints (baseScale B j) U)(q:Param d):
    uniformZoomLevel B n (j-n) U q=zoomPoints (B*n) q (pointFiber (B*n) U q):=by
  unfold uniformZoomLevel descendants pointFiber
  rw [Nat.add_sub_of_le hn,cubeParent_id hUGrid]
  rfl

theorem actual_furst_density_step {B k m j n:ℕ}(hn:n≤j)
    (U P:Finset (Param (k+m)))(hUGrid:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hUBox:∀p∈U,p∈unitCube (k+m))(hP:P⊆U)(hPn:P.Nonempty)
    (S:Param (k+m)→Finset (Lattice (k*m)))(M N:ℕ)(hM:0<M)(hMN:M≤2^N)(hN:P.card*M≤2^N)
    (γ C:ℝ)(hC:1≤C)(hDensity:(U.card:ℝ)≤C*P.card)
    (hS:∀p∈P,(S p).card=M)(hDir:∀p∈P,∀g∈S p,gridCenter (dyScale (B*j)) g∈unitCube (k*m))
    (hSp:∀p∈P,directionGridSpread (B*j) (S p) γ C):
    Nonempty (FurstDensityStep B k m j n M N U P S γ C):=by
  let d:=k+m
  let K:=regularStepLoss d N 0
  have hnB:B*n≤B*j:=Nat.mul_le_mul_left B hn
  have hC0:0≤C:=by linarith
  have hNP:P.card≤2^N:=(Nat.le_mul_of_pos_right _ hM).trans hN
  obtain ⟨P0,hP0,H,hH,hRet,hBalance⟩:=select_point_fiber_mass P hPn (B*n) N hNP
  have hP0n:P0.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H0
    have H':P0.card=0:=Nat.eq_zero_of_le_zero H0
    rw [H',mul_zero] at hRet
    exact (not_le_of_gt hPn.card_pos) hRet
  obtain ⟨V,hV,hVF,hQdensity,hVdensity⟩:=uniform_fiber_density_split hn hUGrid hU hP hP0 hP0n H N C hC0 hDensity hRet hBalance
  obtain ⟨D⟩:=actual_furst_multiscale_split hnB (Nat.zero_le _) P0 (fun p hp=>hUBox p (hP (hP0 hp))) S M N hM hMN
    (fun p hp=>hS p (hP0 hp)) (fun p hp g hg v=>abs_le.mpr ⟨by linarith [(hDir p (hP0 hp) g hg v).1],(hDir p (hP0 hp) g hg v).2⟩)
    ((Nat.mul_le_mul_right _ (Finset.card_le_card hP0)).trans hN) γ C hC0 (fun p hp=>hSp p (hP0 hp))
  have hQsub:D.Q⊆cubeParent B n U:=D.Q_sub.trans (Finset.image_subset_image (hP0.trans hP))
  have hQn:D.Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H0
    have H':=D.Q_ret
    rw [Nat.eq_zero_of_le_zero H0,mul_zero] at H'
    exact (not_le_of_gt ((hP0n.image (snap (dyScale (B*n)))).card_pos)) H'
  have hWn:∀q∈D.Q,(D.W q).Nonempty:=by
    intro q hq
    apply Finset.card_pos.mp
    by_contra! H0
    have H':=(D.W_ret q hq)
    rw [Nat.eq_zero_of_le_zero H0,mul_zero] at H'
    exact (not_le_of_gt (pointFiber_nonempty (D.Q_sub hq)).card_pos) H'
  have hWsub:∀q∈D.Q,D.W q⊆pointFiber (B*n) U q:=fun q hq=>(D.W_sub q hq).trans (Finset.filter_subset_filter _ (hP0.trans hP))
  have hQDen:((cubeParent B n U).card:ℝ)≤K*C*D.Q.card:=by
    refine hQdensity.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast D.Q_ret : ((coarsePoints (B*n) P0).card:ℝ)≤(furstQloss N:ℝ)*D.Q.card) (by positivity)).trans ?_)
    have hKQ:2*((N:ℝ)+1)*furstQloss N≤K:=(regularStepLoss_bounds d N 0).2.1
    have hQ0:0≤(furstQloss N:ℝ):=Nat.cast_nonneg _
    have hK1:((N:ℝ)+1)*furstQloss N≤K:=by nlinarith only [hKQ,mul_nonneg (show 0≤((N:ℝ)+1) by positivity) hQ0]
    calc
      _=((N:ℝ)+1)*furstQloss N*C*D.Q.card:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hC0) (Nat.cast_nonneg _)
  have hZDen:∀q∈D.Q,((uniformZoomLevel B n (j-n) U q).card:ℝ)≤K*C*(D.W q).card:=by
    intro q hq
    rw [uniformZoom_final_eq hn hUGrid,zoomPoints_card,hVF q (hQsub hq)]
    have hW:H≤furstLocalLoss N*(D.W q).card:=((hBalance q (D.Q_sub hq)).1).trans (D.W_ret q hq)
    have hKW:2*((N:ℝ)+1)*furstLocalLoss N≤K:=(regularStepLoss_bounds d N 0).2.2.1
    exact hVdensity.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hW : (H:ℝ)≤(furstLocalLoss N:ℝ)*(D.W q).card) (by positivity)).trans
      ((show 2*C*((N:ℝ)+1)*(furstLocalLoss N*(D.W q).card:ℝ)=(2*((N:ℝ)+1)*furstLocalLoss N)*C*(D.W q).card by ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKW hC0) (Nat.cast_nonneg _))))
  refine ⟨⟨P0,hP0,D,hQsub,hQn,hQDen,?_,hWn,hZDen,?_,?_⟩⟩
  · intro q hq
    rw [uniformZoom_final_eq hn hUGrid]
    exact Finset.image_subset_image (hWsub q hq)
  · intro q hq g hg
    obtain ⟨p,hp,v,hv,rfl⟩:=D.T_parent q hq g hg
    exact snap_unit (dyScale_pos _) (hDir p (hP0 (Finset.mem_filter.mp hp).1) v hv)
  · intro q hq p hp g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hg)
    exact snap_unit (dyScale_pos _) (hDir p (hP0 (Finset.mem_filter.mp (D.W_sub q hq hp)).1) v (D.fine_sub q hq p hp hv))

end
end R339.CSWZ
