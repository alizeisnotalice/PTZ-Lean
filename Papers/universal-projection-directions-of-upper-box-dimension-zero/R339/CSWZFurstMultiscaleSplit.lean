import R339.CSWZFurstFineRefine
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def furstLoss (N:ℕ):ℕ:=32*(N+1)^3
def furstQloss (N:ℕ):ℕ:=4*(N+1)^4
def furstLocalLoss (N:ℕ):ℕ:=2*furstLoss N*(N+1)^2
def furstProductLoss (k m N:ℕ):ℕ:=32*furstLoss N*(N+1)*(4*m+5)^k*(2*m+5)^k

def zoomMap {d:ℕ}(n:ℕ)(q p:Param d):Param d:=(dyScale n)⁻¹ • (p-q)
def zoomPoints {d:ℕ}(n:ℕ)(q:Param d)(P:Finset (Param d)):Finset (Param d):=P.image (zoomMap n q)
def zoomShadings {k m:ℕ}(n:ℕ)(q:Param (k+m))(S:Param (k+m)→Finset (Lattice (k*m)))(p:Param (k+m)):
    Finset (Lattice (k*m)):=S (q+dyScale n • p)

lemma zoomMap_inv {d:ℕ}(n:ℕ)(q p:Param d):q+dyScale n • zoomMap n q p=p:=by
  unfold zoomMap
  rw [smul_smul,mul_inv_cancel₀ (dyScale_pos n).ne',one_smul]
  abel
lemma zoomMap_injective {d:ℕ}(n:ℕ)(q:Param d):Function.Injective (zoomMap n q):=fun p p' h=>by
  simpa only [zoomMap_inv] using congrArg (fun v=>q+dyScale n • v) h
lemma zoomPoints_card {d:ℕ}(n:ℕ)(q:Param d)(P:Finset (Param d)):(zoomPoints n q P).card=P.card:=Finset.card_image_of_injective _ (zoomMap_injective n q)

/-- Actual multiscale finite refinement data. Points, shadings and
all affine cells are genuine objects; the relative estimates use
the original full incidence family, not a proxy or an externally
assumed Furst bound. -/
structure FurstSplitData (k m j n a M N:ℕ)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(γ C:ℝ) where
  Q:Finset (Param (k+m))
  T:Param (k+m)→Finset (Lattice (k*m))
  W:Param (k+m)→Finset (Param (k+m))
  Sfine:Param (k+m)→Param (k+m)→Finset (Lattice (k*m))
  Z:Param (k+m)→Param (k+m)→Finset (Lattice (k*m))
  Mc:ℕ
  L:ℕ
  Mz:Param (k+m)→ℕ
  Hz:Param (k+m)→ℕ
  Mc_pos:0<Mc
  L_pos:0<L
  Q_sub:Q⊆coarsePoints n P
  Q_ret:(coarsePoints n P).card≤furstQloss N*Q.card
  T_card:∀q∈Q,(T q).card=Mc
  T_spread:∀q∈Q,directionGridSpread n (T q) γ ((furstLoss N:ℝ)*C)
  T_uniform:∀q∈Q,∀g∈(T q).image (directionParent n a),
    ((T q).filter fun v=>directionParent n a v=g).card=L
  T_parent:∀q∈Q,∀g∈T q,∃p∈pointFiber n P q,∃v∈S p,directionParent j n v=g
  W_sub:∀q∈Q,W q⊆pointFiber n P q
  W_ret:∀q∈Q,(pointFiber n P q).card≤furstLocalLoss N*(W q).card
  fine_sub:∀q∈Q,∀p∈W q,Sfine q p⊆S p
  fine_parent:∀q∈Q,∀p∈W q,∀g∈Sfine q p,directionParent j n g∈T q
  fine_card:∀q∈Q,∀p∈W q,(Sfine q p).card=fineCommonSize M (furstLoss N)
  Mz_pos:∀q∈Q,0<Mz q
  Hz_pos:∀q∈Q,0<Hz q
  zoom_size:∀q∈Q,M≤16*furstLoss N*(N+1)*Hz q*Mz q
  zoom_multiplicity:∀q∈Q,∀p∈W q,∀g∈Z q p,Hz q≤((Sfine q p).filter fun v=>directionParent j (j-n) v=g).card
  Z_parent:∀q∈Q,∀p∈W q,Z q p⊆(Sfine q p).image (directionParent j (j-n))
  Z_card:∀q∈Q,∀p∈W q,(Z q p).card=Mz q
  Z_spread:∀q∈Q,∀p∈W q,directionGridSpread (j-n) (Z q p) γ (((16*furstLoss N*(N+1):ℕ):ℝ)*C)
  product:∀q∈Q,
    (affineGridFamily n Q T).card*(affineGridFamily (j-n) (zoomPoints n q (W q)) (zoomShadings n q (Z q))).card*M
      ≤furstProductLoss k m N*(affineGridFamily j P S).card*Mc*Mz q

/-- Actual multiscale Furstenberg split with a uniform direction
profile on the intermediate scale and explicit polynomial losses.
Source I Proposition 5.1 in the finite lattice chart. -/
theorem actual_furst_multiscale_split {k m j n a:ℕ}(hn:n≤j)(ha:a≤n)
    (P:Finset (Param (k+m)))(hBox:∀p∈P,p∈unitCube (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))(M N:ℕ)(hM:0<M)(hMN:M≤2^N)
    (hS:∀p∈P,(S p).card=M)(hDir:∀p∈P,∀g∈S p,∀v,|gridCenter (dyScale j) g v|≤1)
    (hN:P.card*M≤2^N)(γ C:ℝ)(hC:0≤C)(hSp:∀p∈P,directionGridSpread j (S p) γ C):
    Nonempty (FurstSplitData k m j n a M N P S γ C):=by
  let A:=furstLoss N
  let Mc0:=fineCommonSize M A
  have hA:0<A:=by unfold A furstLoss;positivity
  have hMc0:0<Mc0:=fineCommonSize_pos _ _
  have hMcM:Mc0≤M:=max_le (Nat.succ_le_of_lt hM) (Nat.div_le_self _ _)
  obtain ⟨Q,hQB,T,H,Mc,L,Oc,hMc,hL,hOc,hQR,hT⟩:=actual_furst_coarse_select hn ha P hBox S M N hM hS hDir hN
  let R:=fun q=>pointFiber n P q
  have hChoice:∀q:Param (k+m),∃Pq:Finset (Param (k+m)),∃Sf:Param (k+m)→Finset (Lattice (k*m)),q∈Q→
      Pq⊆R q∧(R q).card≤2*A*Pq.card∧
      ∀p∈Pq,Sf p⊆S p∧(Sf p).card=Mc0∧∀g∈Sf p,directionParent j n g∈T q:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨Pq,hPq,Sf,hRet,hSf⟩:=actual_furst_fine_refine (R q) S (T q) M (H q) A hM hA
        (fun p hp=>hS p (Finset.mem_filter.mp hp).1) (hT q hq).2.2.1
        (by rw [(hT q hq).2.1];exact (hT q hq).2.2.2.1)
      exact ⟨Pq,Sf,fun _=>⟨hPq,hRet,hSf⟩⟩
    · exact ⟨∅,fun _=>∅,fun h=>(hq h).elim⟩
  choose Pq Sf hSf using hChoice
  have hZoom:∀q:Param (k+m),∃W:Finset (Param (k+m)),∃Z:Param (k+m)→Finset (Lattice (k*m)),∃Mz Hz:ℕ,q∈Q→
      W⊆Pq q∧0<Mz∧0<Hz∧(Pq q).card≤(N+1)^2*W.card∧Mc0≤4*(N+1)*Hz*Mz∧
      ∀p∈W,Z p⊆(Sf q p).image (directionParent j (j-n))∧(Z p).card=Mz∧∀g∈Z p,Hz≤((Sf q p).filter fun v=>directionParent j (j-n) v=g).card:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨W,hW,Z,Mz,Hz,hMz,hHz,hR,hMR,hZ⟩:=actual_furst_zoom_shadings (j:=j) (n:=j-n) (Pq q) (Sf q) Mc0 N hMc0 (hMcM.trans hMN)
        (fun p hp=>(hSf q hq).2.2 p hp |>.2.1)
      exact ⟨W,Z,Mz,Hz,fun _=>⟨hW,hMz,hHz,hR,hMR,hZ⟩⟩
    · exact ⟨∅,fun _=>∅,1,1,fun h=>(hq h).elim⟩
  choose W Z Mz Hz hW using hZoom
  have hWsub:∀q∈Q,W q⊆R q:=fun q hq=>(hW q hq).1.trans (hSf q hq).1
  have hFine:∀q∈Q,∀p∈W q,Sf q p⊆S p∧(Sf q p).card=Mc0∧∀g∈Sf q p,directionParent j n g∈T q:=
    fun q hq p hp=>(hSf q hq).2.2 p ((hW q hq).1 hp)
  have hCoarseSp:∀q∈Q,directionGridSpread n (T q) γ ((A:ℝ)*C):=by
    intro q hq
    have hMass:((A:ℝ)⁻¹)*(∑p∈R q,(S p).card:ℝ)≤(H q:ℝ)*(T q).card:=by
      have hEq:∑p∈R q,(S p).card=M*(R q).card:=by
        calc
          _=∑_p∈R q,M:=Finset.sum_congr rfl (fun p hp=>hS p (Finset.mem_filter.mp hp).1)
          _=_:=by simp;ring
      rw [←Nat.cast_sum,hEq,(hT q hq).2.1,inv_mul_le_iff₀ (by exact_mod_cast hA)]
      have H' := (hT q hq).2.2.2.1
      exact_mod_cast (by unfold A furstLoss;convert H' using 1 <;> ring : M*(R q).card≤A*(H q*Mc))
    simpa only [div_inv_eq_mul,one_div,mul_comm] using direction_almost_cover_spread hn (R q) S (T q) (H q) (hT q hq).1 γ C ((A:ℝ)⁻¹)
      (inv_pos.mpr (by exact_mod_cast hA)) hC (fun p hp=>hSp p (Finset.mem_filter.mp hp).1) (hT q hq).2.2.1 hMass
  have hFineSp:∀q∈Q,∀p∈W q,directionGridSpread j (Sf q p) γ (((4*A:ℕ):ℝ)*C):=by
    intro q hq p hp
    apply directionGridSpread_restrict hC (hFine q hq p hp).1 _ (by positivity) _ (hSp p (Finset.mem_filter.mp (hWsub q hq hp)).1)
    rw [hS p (Finset.mem_filter.mp (hWsub q hq hp)).1,(hFine q hq p hp).2.1]
    exact_mod_cast fineCommonSize_lower M A hA
  have hZSp:∀q∈Q,∀p∈W q,directionGridSpread (j-n) (Z q p) γ (((16*A*(N+1):ℕ):ℝ)*C):=by
    intro q hq p hp
    let B:Finset Unit:={()}
    have hZ:=(hW q hq).2.2.2.2.2 p hp
    have hMass:((4*(N+1):ℕ):ℝ)⁻¹*(∑_u∈B,(Sf q p).card:ℝ) ≤ (Hz q:ℝ)*(Z q p).card:=by
      simp only [B,Finset.sum_singleton,(hFine q hq p hp).2.1,hZ.2.1]
      rw [inv_mul_le_iff₀ (by positivity)]
      exact_mod_cast (by convert (hW q hq).2.2.2.2.1 using 1 <;> ring : Mc0≤(4*(N+1))*(Hz q*Mz q))
    have hCC:0≤ ((4*A:ℕ):ℝ)*C:=mul_nonneg (by positivity) hC
    have H':=direction_almost_cover_spread (by omega:j-n≤j) B (fun _=>Sf q p) (Z q p) (Hz q) (hW q hq).2.2.1 γ (((4*A:ℕ):ℝ)*C) ((4*(N+1):ℕ):ℝ)⁻¹
      (by positivity) hCC (fun _ _=>hFineSp q hq p hp) (fun g hg=>by simpa [B] using hZ.2.2 g hg) hMass
    convert H' using 1
    push_cast
    rw [div_inv_eq_mul]
    ring
  have hFc:=coarse_affine_total_count (j:=j) (n:=n) (2*m+2:ℕ) (by positivity) (affineGridFamily n Q T) (affineGridFamily j P S) Oc
    (fun z hz=>by obtain ⟨q,hq,g,hg,rfl⟩:=affineGridFamily_mem.mp hz;exact ((hT q hq).2.2.2.2.2.1 g hg).1)
  have hFc':(affineGridFamily n Q T).card*Oc≤(affineGridFamily j P S).card*(4*m+5)^k:=by
    have H:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rw [H] at hFc
    exact hFc
  have hZoomSize:∀q∈Q,M≤16*A*(N+1)*Hz q*Mz q:=by
    intro q hq
    have H:=(fineCommonSize_lower M A hA).trans (Nat.mul_le_mul_left _ (hW q hq).2.2.2.2.1)
    exact H.trans_eq (by ring)
  refine ⟨⟨Q,T,W,Sf,Z,Mc,L,Mz,Hz,hMc,hL,hQB,hQR,
    (fun q hq=>(hT q hq).2.1),hCoarseSp,(fun q hq=>(hT q hq).2.2.2.2.1),(fun q hq=>(hT q hq).2.2.2.2.2.2),
    hWsub,?_,(fun q hq p hp=>(hFine q hq p hp).1),(fun q hq p hp=>(hFine q hq p hp).2.2),
    (fun q hq p hp=>(hFine q hq p hp).2.1),(fun q hq=>(hW q hq).2.1),(fun q hq=>(hW q hq).2.2.1),hZoomSize,
    (fun q hq p hp=>((hW q hq).2.2.2.2.2 p hp).2.2),
    (fun q hq p hp=>((hW q hq).2.2.2.2.2 p hp).1),(fun q hq p hp=>((hW q hq).2.2.2.2.2 p hp).2.1),
    hZSp,?_⟩⟩
  · intro q hq
    exact ((hSf q hq).2.1.trans (Nat.mul_le_mul_left _ (hW q hq).2.2.2.1)).trans_eq (by unfold furstLocalLoss A;ring)
  · intro q hq
    let F0:=(affineGridFamily j P S).card
    let Fc:=(affineGridFamily n Q T).card
    let Fq:=(affineGridFamily j (W q) (Sf q)).card
    let Fz:=(affineGridFamily (j-n) (zoomPoints n q (W q)) (zoomShadings n q (Z q))).card
    have hFq:Fq≤Mc*(2*Oc):=by
      unfold Fq
      have H:=coarse_affine_local_upper hn q (W q)
        (fun p hp=>hBox p (Finset.mem_filter.mp (hWsub q hq hp)).1) (fun p hp=>(Finset.mem_filter.mp (hWsub q hq hp)).2)
        (Sf q) (T q) (fun p hp g hg=>hDir p (Finset.mem_filter.mp (hWsub q hq hp)).1 g ((hFine q hq p hp).1 hg))
        (fun p hp=> (hFine q hq p hp).2.2) (affineGridFamily j P S)
        (affineGridFamily_mono (fun p hp=>(Finset.mem_filter.mp (hWsub q hq hp)).1) (fun p hp=>(hFine q hq p hp).1))
        (2*Oc) (fun g hg=>((hT q hq).2.2.2.2.2.1 g hg).2.le)
      rwa [(hT q hq).2.1] at H
    have hFz:Fz*Hz q≤Fq*(2*m+5)^k:=affine_zoom_local_lower hn q (W q) (fun p hp=>(Finset.mem_filter.mp (hWsub q hq hp)).2) (Sf q) (Z q) (Hz q)
      (fun p hp=>((hW q hq).2.2.2.2.2 p hp).2.2)
    have hMz:M≤16*A*(N+1)*Hz q*Mz q:=by
      have H:=(fineCommonSize_lower M A hA).trans (Nat.mul_le_mul_left _ (hW q hq).2.2.2.2.1)
      exact H.trans_eq (by ring)
    calc
      _=Fc*Fz*M:=rfl
      _ ≤ Fc*Fz*(16*A*(N+1)*Hz q*Mz q):=Nat.mul_le_mul_left _ hMz
      _=Fc*(16*A*(N+1)*Mz q)*(Fz*Hz q):=by ring
      _ ≤ Fc*(16*A*(N+1)*Mz q)*(Fq*(2*m+5)^k):=Nat.mul_le_mul_left _ hFz
      _ ≤ Fc*(16*A*(N+1)*Mz q)*(Mc*(2*Oc)*(2*m+5)^k):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hFq)
      _=Fc*Oc*(32*A*(N+1)*Mz q*Mc*(2*m+5)^k):=by ring
      _ ≤ F0*(4*m+5)^k*(32*A*(N+1)*Mz q*Mc*(2*m+5)^k):=Nat.mul_le_mul_right _ hFc'
      _=_:=by unfold furstProductLoss A;ring

end
end R339.CSWZ
