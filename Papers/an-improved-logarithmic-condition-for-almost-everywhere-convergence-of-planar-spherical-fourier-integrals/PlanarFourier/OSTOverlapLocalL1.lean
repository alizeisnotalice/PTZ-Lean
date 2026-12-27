import PlanarFourier.OSTCutoffVariationL2
import PlanarFourier.OSTTreeDerivative
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import R17.ActualStrongMax

/- Canonical consolidated source component: PlanarFourier.OSTDisjointBlocksVariation -/


namespace PlanarFourier.OST
open Set MeasureTheory Finset R256.Actual
open scoped Classical ENNReal BigOperators SchwartzMap
noncomputable section
set_option maxHeartbeats 2800000

lemma block_endpoints_no_inside {ι:Type}(A:Finset ι)(lo hi:ι→ℕ)
    (hio:∀i∈A,lo i<hi i)
    (hdis:∀i∈A,∀j∈A,i≠j→Disjoint (Set.Ioc (lo i) (hi i)) (Set.Ioc (lo j) (hi j)))
    {i:ι}(hiA:i∈A):
    ∀v∈A.image lo∪A.image hi,¬ (lo i<v∧v<hi i):=by
  intro v hv hv'
  rcases mem_union.mp hv with h|h
  · obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    have hne:i≠j:=fun h=>by subst j;omega
    have H:lo j+1∈Set.Ioc (lo i) (hi i):=⟨by omega,by omega⟩
    have H':lo j+1∈Set.Ioc (lo j) (hi j):=⟨by omega,by linarith [hio j hj]⟩
    exact Set.disjoint_left.mp (hdis i hiA j hj hne) H H'
  · obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    have hne:i≠j:=fun h=>by subst j;omega
    exact Set.disjoint_left.mp (hdis i hiA j hj hne) ⟨hv'.1,hv'.2.le⟩ ⟨hio j hj,le_rfl⟩

/-- Arbitrary disjoint positive-length blocks on a finite sequence
are controlled by its actual ordered variation, including blocks
whose consecutive endpoints meet. -/
theorem disjoint_blocks_variation {ι:Type}(A:Finset ι)(lo hi:ι→ℕ)
    {N:ℕ}(hN:∀i∈A,hi i≤N)(hio:∀i∈A,lo i<hi i)
    (hdis:∀i∈A,∀j∈A,i≠j→Disjoint (Set.Ioc (lo i) (hi i)) (Set.Ioc (lo j) (hi j)))
    (r:ℝ)(hr:0<r)(m:ℕ→ℂ):
    ENNReal.ofReal ((∑i∈A,‖m (hi i)-m (lo i)‖^r)^(1/r))≤variationRUpTo r m N:=by
  classical
  by_cases hA:A.Nonempty
  · let S:=A.image lo∪A.image hi
    have hlo:∀i∈A,lo i∈S:=fun i h=>mem_union.mpr (Or.inl (mem_image_of_mem lo h))
    have hhi:∀i∈A,hi i∈S:=fun i h=>mem_union.mpr (Or.inr (mem_image_of_mem hi h))
    have hbound:∀v∈S,v≤N:=by
      intro v hv
      rcases mem_union.mp hv with h|h
      · obtain ⟨i,hi',rfl⟩:=mem_image.mp h
        exact (hio i hi').le.trans (hN i hi')
      · obtain ⟨i,hi',rfl⟩:=mem_image.mp h;exact hN i hi'
    have hcard:0<S.card:=by
      obtain ⟨i,hi'⟩:=hA
      exact Finset.card_pos.mpr ⟨lo i,hlo i hi'⟩
    let n:=S.card-1
    have hEq:S.card=n+1:=by unfold n;omega
    let E:=S.orderIsoOfFin hEq
    let π:Fin (n+1)→ℕ:=S.orderEmbOfFin hEq
    have hπ:StrictMono π:=(S.orderEmbOfFin hEq).strictMono
    have hπN:∀j,π j≤N:=fun j=>hbound _ (S.orderEmbOfFin_mem hEq j)
    have hE:∀j,((E j: S):ℕ)=π j:=fun j=>S.coe_orderIsoOfFin_apply hEq j
    let lIdx:↑A→Fin (n+1):=fun i=>E.symm ⟨lo i.1,hlo i.1 i.2⟩
    let rIdx:↑A→Fin (n+1):=fun i=>E.symm ⟨hi i.1,hhi i.1 i.2⟩
    have hL:∀i:↑A,π (lIdx i)=lo i.1:=by
      intro i
      change π (E.symm ⟨lo i.1,hlo i.1 i.2⟩)=lo i.1
      rw [←hE,E.apply_symm_apply]
    have hR:∀i:↑A,π (rIdx i)=hi i.1:=by
      intro i
      change π (E.symm ⟨hi i.1,hhi i.1 i.2⟩)=hi i.1
      rw [←hE,E.apply_symm_apply]
    have hAdj:∀i:↑A,(rIdx i).val=(lIdx i).val+1:=by
      intro i
      have hlt:lIdx i<rIdx i:=by
        apply (hπ.lt_iff_lt).mp
        rw [hL,hR];exact hio i.1 i.2
      apply Classical.byContradiction
      intro hne
      have hlt':(lIdx i).val<(rIdx i).val:=hlt
      let j:Fin (n+1):=⟨ (lIdx i).val+1,
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt') (rIdx i).isLt⟩
      have h1:lIdx i<j:=by
        change (lIdx i).val<(lIdx i).val+1
        omega
      have h2:j<rIdx i:=by
        change (lIdx i).val+1<(rIdx i).val
        omega
      exact block_endpoints_no_inside A lo hi hio hdis i.2 (π j) (S.orderEmbOfFin_mem hEq j)
        ⟨by rw [←hL];exact hπ h1,by rw [←hR];exact hπ h2⟩
    let k:↑A→Fin n:=fun i=>⟨ (lIdx i).val,by have H:=hAdj i;omega⟩
    have hkv:∀i:↑A,(k i).castSucc=lIdx i:=fun i=>Fin.ext rfl
    have hks:∀i:↑A,(k i).succ=rIdx i:=fun i=>Fin.ext (hAdj i).symm
    have hinj:Function.Injective k:=by
      intro i j hij
      apply Subtype.ext
      apply Classical.byContradiction
      intro hn
      have he:lo i.1=lo j.1:=by
        rw [←hL i,←hL j,←hkv i,←hkv j,hij]
      have H:lo i.1+1∈Set.Ioc (lo i.1) (hi i.1):=⟨by omega,by linarith [hio i.1 i.2]⟩
      have H':lo i.1+1∈Set.Ioc (lo j.1) (hi j.1):=by rw [he];exact ⟨by omega,by linarith [hio j.1 j.2]⟩
      exact Set.disjoint_left.mp (hdis i.1 i.2 j.1 j.2 hn) H H'
    have hSum:∑i∈A,‖m (hi i)-m (lo i)‖^r≤∑i:Fin n,increment m π i^r:=by
      calc
        _=∑i:↑A,increment m π (k i)^r:=by
          rw [←Finset.sum_attach A (fun i=>‖m (hi i)-m (lo i)‖^r)]
          refine Finset.sum_congr rfl (fun i _=>?_ )
          unfold increment
          rw [hkv,hks,hL,hR]
        _=∑j∈ (Finset.univ.image k),increment m π j^r:=by
          symm
          rw [Finset.sum_image (fun _ _ _ _ h=>hinj h)]
        _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Real.rpow_nonneg (norm_nonneg _) _)
    have H:rPartition r m π≤variationRUpTo r m N:=by
      unfold variationRUpTo
      exact le_iSup_of_le n (le_iSup_of_le π (by simp [hπ,hπN]))
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Finset.sum_nonneg
      (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)) hSum (one_div_nonneg.mpr hr.le))).trans H
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp [Real.zero_rpow (inv_ne_zero hr.ne')]

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTSelectedScaleBlocks -/

namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators SchwartzMap
noncomputable section
set_option maxHeartbeats 2700000

def cutTiles {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ)(i:Fin N):Finset (MultiTile ρ):=
  (longTiles B J).filter (fun P=>tileSelect P ξ x i)

def tileTimeSet {ρ:TreeClass}(B:Finset (MultiTile ρ)):Finset ℤ:=
  B.image (fun P=>P.time.scale)

lemma cutTiles_subset {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ)(i:Fin N):cutTiles B J ξ x i⊆B:=
  fun P hp=>(mem_filter.mp (mem_filter.mp hp).1).1

lemma sameScale_select_iff {ρ:TreeClass}{S:Finset (MultiTile ρ)}{T:TreeTop}
    (hsep:separated S){P Q:MultiTile ρ}(hp:P∈S)(hq:Q∈S)
    (hP:treeMember P T)(hQ:treeMember Q T)(hscale:P.time.scale=Q.time.scale)
    {N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ)(i:Fin N):
    tileSelect P ξ x i↔tileSelect Q ξ x i:=by
  unfold tileSelect MultiTile.lowerBand MultiTile.lowerCell MultiTile.highBand
  rw [same_tree_freq_of_scale hsep hp hq hP hQ hscale]

lemma cutTile_between_bounds {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}
    (hsep:separated S)(hB:B⊆fullTree S T)(ho:∀P∈B,lOverlaps P T)
    {j:ℤ}(hj:-1≤j∧j≤1)(hJ:∀P∈B,freqOffset P T=j)
    {N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ)(i:Fin N)
    (hne:(cutTiles B J ξ x i).Nonempty):
    let L:=tileTimeSet (cutTiles B J ξ x i)
    let lo:=L.min' (hne.image _)
    let hi:=L.max' (hne.image _)
    ∀P:MultiTile ρ,P∈cutTiles B J ξ x i↔P∈B∧lo≤P.time.scale∧P.time.scale≤hi:=by
  let A:=cutTiles B J ξ x i
  let L:=tileTimeSet A
  let lo:=L.min' (hne.image _)
  let hi:=L.max' (hne.image _)
  have hlo:lo∈L:=Finset.min'_mem _ _
  have hhi:hi∈L:=Finset.max'_mem _ _
  obtain ⟨P,hP,hPe⟩:=mem_image.mp hlo
  obtain ⟨Q,hQ,hQe⟩:=mem_image.mp hhi
  have hPB:P∈B:=cutTiles_subset B J ξ x i hP
  have hQB:Q∈B:=cutTiles_subset B J ξ x i hQ
  change ∀P:MultiTile ρ,P∈cutTiles B J ξ x i↔P∈B∧lo≤P.time.scale∧P.time.scale≤hi
  intro R
  constructor
  · intro hR
    exact ⟨cutTiles_subset B J ξ x i hR,
      Finset.min'_le L _ (mem_image_of_mem _ hR),
      Finset.le_max' L _ (mem_image_of_mem _ hR)⟩
  · rintro ⟨hRB,hRlo,hRhi⟩
    have hp:=mem_fullTree.mp (hB hPB)
    have hq:=mem_fullTree.mp (hB hQB)
    have hr:=mem_fullTree.mp (hB hRB)
    have H:=overlap_select_convex hsep hp.1 hr.1 hq.1 hp.2 hr.2 hq.2
      (ho P hPB) (ho R hRB) (ho Q hQB) hj (hJ P hPB) (hJ R hRB) (hJ Q hQB)
      (by simpa [hPe] using hRlo) (by simpa [hQe] using hRhi)
      (mem_filter.mp (mem_filter.mp hP).1).2 (mem_filter.mp hP).2 (mem_filter.mp hQ).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hRB,H.1⟩,H.2⟩

def activeCutIndices {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ):Finset (Fin N):=
  Finset.univ.filter (fun i=>(cutTiles B J ξ x i).Nonempty)

def cutTimeMin {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ)(i:Fin N):ℤ:=
  if h:(cutTiles B J ξ x i).Nonempty then (tileTimeSet (cutTiles B J ξ x i)).min' (h.image _) else 0
def cutTimeMax {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ)(i:Fin N):ℤ:=
  if h:(cutTiles B J ξ x i).Nonempty then (tileTimeSet (cutTiles B J ξ x i)).max' (h.image _) else 0

lemma cutTime_mem {ρ:TreeClass}{N:ℕ}{B:Finset (MultiTile ρ)}{J:Dyadic}
    {ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}{i:Fin N}(hi:i∈activeCutIndices B J ξ x):
    cutTimeMin B J ξ x i∈tileTimeSet (cutTiles B J ξ x i)∧
    cutTimeMax B J ξ x i∈tileTimeSet (cutTiles B J ξ x i):=by
  have h:=(mem_filter.mp hi).2
  exact ⟨by rw [cutTimeMin,dif_pos h];exact Finset.min'_mem _ _,
    by rw [cutTimeMax,dif_pos h];exact Finset.max'_mem _ _⟩

lemma cutTime_bounds {ρ:TreeClass}{N:ℕ}{B:Finset (MultiTile ρ)}{J:Dyadic}
    {ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}{i:Fin N}(hi:i∈activeCutIndices B J ξ x)
    {p q:ℤ}(hB:∀P∈B,p≤P.time.scale∧P.time.scale≤q):
    p≤cutTimeMin B J ξ x i∧cutTimeMin B J ξ x i≤cutTimeMax B J ξ x i∧cutTimeMax B J ξ x i≤q:=by
  have h:=(mem_filter.mp hi).2
  rw [cutTimeMin,cutTimeMax,dif_pos h,dif_pos h]
  let L:=tileTimeSet (cutTiles B J ξ x i)
  have hmin:=Finset.min'_mem L (h.image _)
  have hmax:=Finset.max'_mem L (h.image _)
  obtain ⟨P,hP,hPe⟩:=mem_image.mp hmin
  obtain ⟨Q,hQ,hQe⟩:=mem_image.mp hmax
  exact ⟨hPe ▸ (hB P (cutTiles_subset B J ξ x i hP)).1,
    Finset.min'_le L _ hmax, hQe ▸ (hB Q (cutTiles_subset B J ξ x i hQ)).2⟩

lemma cutTile_exact_band {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}
    (hsep:separated S)(hB:B⊆fullTree S T)(ho:∀P∈B,lOverlaps P T)
    {j:ℤ}(hj:-1≤j∧j≤1)(hJ:∀P∈B,freqOffset P T=j)
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}{i:Fin N}(hi:i∈activeCutIndices B J ξ x):
    cutTiles B J ξ x i=B.filter (fun P=>cutTimeMin B J ξ x i≤P.time.scale∧P.time.scale≤cutTimeMax B J ξ x i):=by
  have h:=(mem_filter.mp hi).2
  ext P
  rw [mem_filter,cutTimeMin,cutTimeMax,dif_pos h,dif_pos h]
  exact cutTile_between_bounds hsep hB ho hj hJ ξ x i h P

/-- Actual selected scale bands of distinct jumps are disjoint, not
merely those existing scales which happened to be sampled. -/
lemma selected_time_bands_disjoint {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}
    (hsep:separated S)(hB:B⊆fullTree S T)(ho:∀P∈B,lOverlaps P T)
    {j:ℤ}(hj:-1≤j∧j≤1)(hJ:∀P∈B,freqOffset P T=j)
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}(hm:StrictMono (fun i=>ξ i x))
    {i t:Fin N}(hi:i∈activeCutIndices B J ξ x)(ht:t∈activeCutIndices B J ξ x)(hne:i≠t):
    Disjoint (Set.Icc (cutTimeMin B J ξ x i) (cutTimeMax B J ξ x i))
      (Set.Icc (cutTimeMin B J ξ x t) (cutTimeMax B J ξ x t)):=by
  rw [Set.disjoint_left]
  intro v hv hw
  rcases le_total (cutTimeMin B J ξ x i) (cutTimeMin B J ξ x t) with h|h
  · obtain ⟨P,hP,hPe⟩:=mem_image.mp (cutTime_mem ht).1
    have hPB:=cutTiles_subset B J ξ x t hP
    have hPi:P∈cutTiles B J ξ x i:=by
      rw [cutTile_exact_band hsep hB ho hj hJ hi,mem_filter,hPe]
      exact ⟨hPB,h,hw.1.trans hv.2⟩
    exact hne (tileSelect_unique P hm (mem_filter.mp hPi).2 (mem_filter.mp hP).2)
  · obtain ⟨P,hP,hPe⟩:=mem_image.mp (cutTime_mem hi).1
    have hPB:=cutTiles_subset B J ξ x i hP
    have hPt:P∈cutTiles B J ξ x t:=by
      rw [cutTile_exact_band hsep hB ho hj hJ ht,mem_filter,hPe]
      exact ⟨hPB,h,hv.1.trans hw.2⟩
    exact hne (tileSelect_unique P hm (mem_filter.mp hP).2 (mem_filter.mp hPt).2)

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTLowpassReproduce -/

namespace PlanarFourier.OST
open MeasureTheory Set Complex
open scoped Classical ENNReal SchwartzMap FourierTransform BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def lowpassRaw (u:ℝ):ℂ:=((edgeSin (u+2)*edgeCos (u-2):ℝ):ℂ)
lemma lowpassRaw_smooth:ContDiff ℝ (↑ (⊤:ℕ∞)) lowpassRaw:=
  Complex.ofRealCLM.contDiff.comp ((edgeSin_smooth.comp (by fun_prop)).mul (edgeCos_smooth.comp (by fun_prop)))
lemma lowpassRaw_one {u:ℝ}(hu:|u|≤1):lowpassRaw u=1:=by
  unfold lowpassRaw
  rw [edgeSin_full (by linarith [(abs_le.mp hu).1]),edgeCos_full (by linarith [(abs_le.mp hu).2])]
  norm_num
lemma lowpassRaw_zero {u:ℝ}(hu:3≤|u|):lowpassRaw u=0:=by
  unfold lowpassRaw
  rcases le_or_gt 0 u with hp|hn
  · rw [abs_of_nonneg hp] at hu
    rw [edgeCos_zero (by linarith)];simp
  · rw [abs_of_neg hn] at hu
    rw [edgeSin_zero (by linarith)];simp
lemma lowpassRaw_compact:HasCompactSupport lowpassRaw:=by
  apply HasCompactSupport.intro (isCompact_Icc (a:=(-3:ℝ)) (b:=3))
  intro u hu
  exact lowpassRaw_zero (by by_contra! h;exact hu (Ioo_subset_Icc_self (abs_lt.mp h)))
def lowpassFrequency :𝓢(ℝ,ℂ):=schwartzCompactReal lowpassRaw lowpassRaw_smooth lowpassRaw_compact
def lowpassPhysical :𝓢(ℝ,ℂ):=realInverseSchwartz lowpassFrequency

def lowpassDilate (L:ℝ)(hL:0<L):𝓢(ℝ,ℂ):=
  schwartzCompactReal (fun u=>lowpassRaw (L*u)) (lowpassRaw_smooth.comp (by fun_prop)) (by
    apply HasCompactSupport.intro (isCompact_Icc (a:= -3/L) (b:=3/L))
    intro u hu
    apply lowpassRaw_zero
    by_contra! H
    apply hu
    have hb:=abs_lt.mp H
    exact ⟨ (div_le_iff₀ hL).mpr (by linarith [hb.1]),(le_div_iff₀ hL).mpr (by linarith [hb.2])⟩)

lemma lowpass_scaled_inverse (L:ℝ)(hL:0<L)(x:ℝ):
    realInverseSchwartz (lowpassDilate L hL) x=(L⁻¹:ℝ)•lowpassPhysical (x/L):=by
  unfold lowpassPhysical realInverseSchwartz
  rw [schwartz_inverse_line,schwartz_inverse_line,PlanarFourier.lineInverse,PlanarFourier.lineInverse]
  have hEq:(fun u:ℝ=>PlanarFourier.cis2pi (u*x)*lowpassDilate L hL u)=
      (fun u:ℝ=>(fun v=>PlanarFourier.cis2pi (v*(x/L))*lowpassFrequency v) (L*u)):=by
    funext u
    have he:u*x=(L*u)*(x/L):=by field_simp [hL.ne'];ring
    rw [he] <;> rfl
  rw [hEq]
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure ℝ)
    (fun v:ℝ=>PlanarFourier.cis2pi (v*(x/L))*lowpassFrequency v) L (hR:=hL.le)
  have hd:Module.finrank ℝ ℝ=1:=by simp
  rw [hd,pow_one] at H
  simpa [smul_eq_mul] using H

lemma lowpass_kernel_decay:
    ∃ A:ℝ,0<A∧∀ (L:ℝ)(hL:0<L)(x:ℝ),
      ‖realInverseSchwartz (lowpassDilate L hL) x‖≤A/L/(1+|x|/L)^2:=by
  obtain ⟨A,hA,H⟩:=uniform_family_schwartz_decay (fun _=>lowpassPhysical) 2
  refine ⟨A,hA,fun L hL x=>?_⟩
  rw [lowpass_scaled_inverse,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
  have hh:=H (0:TreeClass) (x/L)
  rw [abs_div,abs_of_pos hL] at hh
  exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hL.le)).trans_eq (by ring)

lemma real_fourier_translate (g:𝓢(ℝ,ℂ))(x ξ:ℝ):
    𝓕 (fun y=>g (x+y)) ξ=PlanarFourier.cis2pi (x*ξ)*𝓕 (⇑g) ξ:=by
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  let f:=fun y:ℝ=>PlanarFourier.cis2pi (-y*ξ)*g y
  have phase (y:ℝ):
      Complex.exp (↑(-2*Real.pi*⟪y,ξ⟫)*Complex.I)=PlanarFourier.cis2pi (-y*ξ):=by
    have hi:inner ℝ y ξ=y*ξ:=by simp [RCLike.inner_apply,mul_comm]
    rw [hi,PlanarFourier.cis2pi,show -2*Real.pi*(y*ξ)=2*Real.pi*(-y*ξ) from by ring]
  have hEq:(fun y:ℝ=>Complex.exp (↑(-2*Real.pi*⟪y,ξ⟫)*Complex.I) • g (x+y))=
    fun y:ℝ=>PlanarFourier.cis2pi (x*ξ)*f (y+x):=by
    funext y
    rw [phase,smul_eq_mul]
    unfold f
    rw [←mul_assoc,←PlanarFourier.cis2pi_add,show x*ξ+(-(y+x)*ξ)=-y*ξ from by ring,add_comm x y]
  have hfEq:(∫y:ℝ,f y)=(∫y:ℝ,Complex.exp (↑(-2*Real.pi*⟪y,ξ⟫)*Complex.I) • g y):=by
    apply integral_congr_ae
    filter_upwards with y
    rw [phase,smul_eq_mul] <;> rfl
  rw [hEq,integral_const_mul,integral_add_right_eq_self f x,hfEq]

/-- Exact reproducing convolution on the real compact spectral core,
deduced from actual Fourier bilinear duality (no assumed reproducer). -/
lemma true_lowpass_reproduce (s:𝓢(ℝ,ℂ))(L:ℝ)(hL:0<L)
    (hs:∀u,s u≠0→|u|≤1/L)(x:ℝ):
    (∫y,realInverseSchwartz (lowpassDilate L hL) (x-y)*realInverseSchwartz s y)=
      realInverseSchwartz s x:=by
  let ψ:=realInverseSchwartz (lowpassDilate L hL)
  have hψ:Integrable (fun y:ℝ=>ψ (x+y)) volume:=by
    simpa [add_comm] using ψ.integrable.comp_add_right x
  have H:=real_fourier_bilinear s.integrable hψ
  have H1:(∫y:ℝ,ψ (x-y)*realInverseSchwartz s y)=
      ∫y:ℝ,𝓕 (⇑s) y*ψ (x+y):=by
    rw [←integral_neg_eq_self (fun y:ℝ=>ψ (x-y)*realInverseSchwartz s y)]
    congr 1
    funext y
    have hs':realInverseSchwartz s (-y)=𝓕 (⇑s) y:=by
      rw [realInverseSchwartz_coe,Real.fourierIntegralInv_eq_fourierIntegral_neg,neg_neg]
    rw [sub_neg_eq_add,hs',mul_comm]
  rw [H1,H]
  simp_rw [real_fourier_translate ψ]
  have hf:𝓕 (⇑ψ)=lowpassDilate L hL:=by
    change ⇑ (SchwartzMap.fourierTransformCLE ℂ ψ)=_
    unfold ψ realInverseSchwartz
    rw [(SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply]
  rw [hf,show realInverseSchwartz s x=PlanarFourier.lineInverse s x from schwartz_inverse_line s x]
  unfold PlanarFourier.lineInverse
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu:s u=0
  · simp [hu]
  · have hb:|L*u|≤1:=by
      rw [abs_mul,abs_of_pos hL]
      exact (mul_le_mul_of_nonneg_left (hs u hu) hL.le).trans_eq (by field_simp [hL.ne'])
    have Hχ:lowpassDilate L hL u=1:=by
      change lowpassRaw (L*u)=1
      exact lowpassRaw_one hb
    rw [Hχ,mul_one,mul_comm u x,mul_comm (s u)]

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTBlockCutoffIdentity -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset R256.Actual
open scoped Classical ENNReal BigOperators SchwartzMap FourierTransform
noncomputable section
set_option maxHeartbeats 2700000

def packetSpectrumSum {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)(c:MultiTile ρ→ℂ):𝓢(ℝ,ℂ):=
  ∑P∈B,c P•demodTileFrequency P T

lemma packetSpectrumSum_inverse {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)(c:MultiTile ρ→ℂ)(x:ℝ):
    realInverseSchwartz (packetSpectrumSum B T c) x=
      PlanarFourier.cis2pi (-T.freq*x)*(∑P∈B,c P*tilePhysical P x):=by
  unfold packetSpectrumSum realInverseSchwartz
  rw [map_sum,ost_realSchwartz_sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P _=>?_)
  rw [map_smul,SchwartzMap.smul_apply,smul_eq_mul]
  change c P*realInverseSchwartz (demodTileFrequency P T) x=_
  rw [demodTile_inverse];ring

def cutoffSpectrum {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)(c:MultiTile ρ→ℂ)(k:ℤ):𝓢(ℝ,ℂ):=
  packetSpectrumSum (B.filter (fun P=>k-1≤P.time.scale)) T c

lemma cutoffSpectrum_freq_partition {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)(c:MultiTile ρ→ℂ)(k:ℤ):
    cutoffSpectrum B T c k=
      ∑b∈B.image (fun P=>P.freq.scale),if b+k≤0 then demodBlock B T c b else 0:=by
  unfold cutoffSpectrum packetSpectrumSum
  have hEq:∀P:MultiTile ρ,(k-1≤P.time.scale)↔ (P.freq.scale+k≤0):=by
    intro P
    have h:=P.scale_eq
    constructor <;> intro H <;> omega
  simp_rw [hEq]
  rw [Finset.sum_filter]
  rw [←Finset.sum_fiberwise_of_maps_to (s:=B) (t:=B.image (fun P:MultiTile ρ=>P.freq.scale))
    (g:=fun P:MultiTile ρ=>P.freq.scale)
    (fun P hP=>mem_image_of_mem (fun Q:MultiTile ρ=>Q.freq.scale) hP)
    (fun P:MultiTile ρ=>if P.freq.scale+k≤0 then c P•demodTileFrequency P T else 0)]
  refine Finset.sum_congr rfl (fun b hb=>?_ )
  unfold demodBlock scaleTiles
  split_ifs with H
  · refine Finset.sum_congr rfl (fun P hp=>?_);rw [if_pos (by simpa [(mem_filter.mp hp).2] using H)]
  · exact Finset.sum_eq_zero (fun P hp=>if_neg (by simpa [(mem_filter.mp hp).2] using H))

lemma cutoffSpectrum_inverse {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)(c:MultiTile ρ→ℂ)(k:ℤ)(x:ℝ):
    realInverseSchwartz (cutoffSpectrum B T c k) x=
      cutoffBlockSum (B.image (fun P=>P.freq.scale)) (fun b=>realInverseSchwartz (demodBlock B T c b)) k x:=by
  rw [cutoffSpectrum_freq_partition]
  unfold realInverseSchwartz cutoffBlockSum
  rw [map_sum,ost_realSchwartz_sum_apply]
  refine Finset.sum_congr rfl (fun b hb=>?_ )
  split_ifs with h <;>simp

lemma cutoffSpectrum_interval {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)
    (c:MultiTile ρ→ℂ){l u:ℤ}(hlu:l≤u):
    packetSpectrumSum (B.filter (fun P=>l≤P.time.scale∧P.time.scale≤u)) T c=
      cutoffSpectrum B T c (l+1)-cutoffSpectrum B T c (u+2):=by
  unfold cutoffSpectrum packetSpectrumSum
  have hE:(B.filter (fun P=>l+1-1≤P.time.scale))=
      (B.filter (fun P=>l≤P.time.scale∧P.time.scale≤u))∪ (B.filter (fun P=>u+2-1≤P.time.scale)):=by
    ext P
    simp only [Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨hP,hL⟩
      by_cases hU:P.time.scale≤u
      · exact Or.inl ⟨hP,by omega,hU⟩
      · exact Or.inr ⟨hP,by omega⟩
    · rintro (⟨hP,hL,hU⟩|⟨hP,hU⟩) <;> exact ⟨hP,by omega⟩
  rw [hE,Finset.sum_union]
  · abel
  · apply Finset.disjoint_left.mpr
    intro P hP hQ
    have h1:=(mem_filter.mp hP).2.2
    have h2:=(mem_filter.mp hQ).2
    omega

lemma longSelected_bandlimited {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}
    (ho:∀P∈B,lOverlaps P T)
    {N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ)(i:Fin N)(c:MultiTile ρ→ℂ):
    ∀u,packetSpectrumSum (cutTiles B J ξ x i) T c u≠0→|u|≤1/J.len:=by
  intro u hu
  by_contra! hn
  apply hu
  unfold packetSpectrumSum
  rw [ost_realSchwartz_sum_apply]
  refine Finset.sum_eq_zero (fun P hp=>?_ )
  have hPL:=long_wave_width (mem_filter.mp (mem_filter.mp hp).1).2
  have hB:=cutTiles_subset B J ξ x i hp
  have hzero:demodTileRaw P T u=0:=by
    by_contra H
    have hS:=demodTile_support (ho P hB) H
    have hU:0≤u:=by linarith [hS.1,P.freq.len_pos]
    have hsmall:6*P.freq.len≤1/J.len:=by
      refine (mul_le_mul_of_nonneg_left hPL (by norm_num)).trans ?_
      rw [show 1/(256*J.len)=(1/256:ℝ)*(1/J.len) by field_simp [J.len_ne_zero] <;> ring]
      nlinarith [show 0≤1/J.len from one_div_nonneg.mpr J.len_pos.le]
    exact hn.not_le (by rw [abs_of_nonneg hU];exact hS.2.trans hsmall)
  simp [show demodTileFrequency P T u=demodTileRaw P T u from rfl,hzero]

lemma selected_spectrum_variation {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}
    (hsep:separated S)(hB:B⊆fullTree S T)(ho:∀P∈B,lOverlaps P T)
    {j:ℤ}(hj:-1≤j∧j≤1)(hJ:∀P∈B,freqOffset P T=j)
    {p q:ℤ}(hpq:p≤q)(hBounds:∀P∈B,p≤P.time.scale∧P.time.scale≤q)
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}(hm:StrictMono (fun i=>ξ i x))
    (c:MultiTile ρ→ℂ)(r:ℝ)(hr:2<r)(y:ℝ):
    (∑i∈activeCutIndices B J ξ x,‖realInverseSchwartz (packetSpectrumSum (cutTiles B J ξ x i) T c) y‖^r)^(1/r)≤
      cutoffVariationReal r (B.image (fun P=>P.freq.scale)) (fun b=>demodBlock B T c b) (q+2) ((q+1-p).toNat) y:=by
  let A:=activeCutIndices B J ξ x
  let m:=fun n:ℕ=>cutoffBlockSum (B.image (fun P=>P.freq.scale))
    (fun b=>realInverseSchwartz (demodBlock B T c b)) (q+2-(n:ℤ)) y
  let l:=fun i:Fin N=>(q-cutTimeMax B J ξ x i).toNat
  let u:=fun i:Fin N=>(q+1-cutTimeMin B J ξ x i).toNat
  let D:ℕ:=(q+1-p).toNat
  have hD:(D:ℤ)=q+1-p:=Int.toNat_of_nonneg (by omega)
  have hL:∀i∈A,(l i:ℤ)=q-cutTimeMax B J ξ x i:=fun i hi=>
    Int.toNat_of_nonneg (sub_nonneg.mpr (cutTime_bounds hi hBounds).2.2)
  have hU:∀i∈A,(u i:ℤ)=q+1-cutTimeMin B J ξ x i:=fun i hi=>
    Int.toNat_of_nonneg (by linarith [(cutTime_bounds hi hBounds).2.1,(cutTime_bounds hi hBounds).2.2])
  have hN:∀i∈A,u i≤D:=by intro i hi;have hu:=hU i hi;have H:=(cutTime_bounds hi hBounds).1;omega
  have hio:∀i∈A,l i<u i:=by
    intro i hi;have hl:=hL i hi;have hu:=hU i hi;have H:=(cutTime_bounds hi hBounds).2.1;omega
  have hdis:∀i∈A,∀t∈A,i≠t→Disjoint (Set.Ioc (l i) (u i)) (Set.Ioc (l t) (u t)):=by
    intro i hi t ht hne
    rw [Set.disjoint_left]
    intro v hv hw
    have H:=selected_time_bands_disjoint hsep hB ho hj hJ hm hi ht hne
    let z:ℤ:=q+1-v
    have hi':z∈Set.Icc (cutTimeMin B J ξ x i) (cutTimeMax B J ξ x i):=by
      change _≤z∧z≤_
      have hiL:=hL i hi
      have hiU:=hU i hi
      have H1:=hv.1
      have H2:=hv.2
      unfold z
      omega
    have ht':z∈Set.Icc (cutTimeMin B J ξ x t) (cutTimeMax B J ξ x t):=by
      change _≤z∧z≤_
      have htL:=hL t ht
      have htU:=hU t ht
      have H1:=hw.1
      have H2:=hw.2
      unfold z
      omega
    exact Set.disjoint_left.mp H hi' ht'
  have hdiff:∀i∈A,realInverseSchwartz (packetSpectrumSum (cutTiles B J ξ x i) T c) y=m (u i)-m (l i):=by
    intro i hi
    rw [cutTile_exact_band hsep hB ho hj hJ hi,cutoffSpectrum_interval B T c (cutTime_bounds hi hBounds).2.1]
    unfold m
    rw [←cutoffSpectrum_inverse,←cutoffSpectrum_inverse]
    have hh1:q+2-(u i:ℤ)=cutTimeMin B J ξ x i+1:=by rw [hU i hi];ring
    have hh2:q+2-(l i:ℤ)=cutTimeMax B J ξ x i+2:=by rw [hL i hi];ring
    rw [hh1,hh2]
    unfold realInverseSchwartz
    rw [map_sub,SchwartzMap.sub_apply]
  have H:=disjoint_blocks_variation A l u hN hio hdis r (by linarith) m
  have he:∑i∈A,‖realInverseSchwartz (packetSpectrumSum (cutTiles B J ξ x i) T c) y‖^r=
      ∑i∈A,‖m (u i)-m (l i)‖^r:=Finset.sum_congr rfl (fun i hi=>by rw [hdiff i hi])
  rw [he]
  have htop:=finiteCutoffVariation_ne_top hr (B.image (fun P=>P.freq.scale)) (fun b=>demodBlock B T c b) (q+2) D y
  have HH:=ENNReal.toReal_mono (show variationRUpTo r m D≠∞ from htop) H
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.sum_nonneg
    (fun i _=>Real.rpow_nonneg (norm_nonneg (m (u i)-m (l i))) r)) _)] at HH
  exact HH

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTRealHL -/



namespace PlanarFourier.OST
open Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology RealInnerProductSpace
open Filter
noncomputable section
set_option maxHeartbeats 1400000

/-- The true one-dimensional Haar chart, isolated from the planar
    Fourier development so the maximal receiver only needs R17. -/
def hlChart : R136.BVSpace 1 ≃ᵐ ℝ:=
  (EuclideanSpace.measurableEquiv (Fin 1)).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
lemma hlChart_preserving : MeasurePreserving hlChart (volume:Measure (R136.BVSpace 1)) volume:=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 1))
lemma hlChart_apply (x:R136.BVSpace 1):hlChart x=x 0:=rfl
lemma hlChart_inner (x y:R136.BVSpace 1):inner ℝ x y=hlChart x*hlChart y:=by
  rw [PiLp.inner_apply,Fin.sum_univ_one]
  simp [hlChart_apply,mul_comm]

def realHL (f:ℝ→ℝ)(x:ℝ):ℝ:=
  R17.maxReal 0 (f∘hlChart) (hlChart.symm x)
lemma realHL_nonneg (f:ℝ→ℝ)(x:ℝ):0≤realHL f x:=ENNReal.toReal_nonneg
lemma realHL_measurable (f:ℝ→ℝ):Measurable (realHL f):=
  ((R136.posMax_measurable (d:=1) (α:=0) le_rfl _).ennreal_toReal).comp hlChart.symm.measurable

lemma lineChart_norm_diff (x y:R136.BVSpace 1):
    ‖x-y‖=|hlChart x-hlChart y|:=by
  have H:‖x-y‖^2=(hlChart x-hlChart y)^2:=by
    rw [←real_inner_self_eq_norm_sq,hlChart_inner]
    simp only [hlChart_apply,PiLp.sub_apply]
    ring
  nlinarith [norm_nonneg (x-y),abs_nonneg (hlChart x-hlChart y),
      sq_abs (hlChart x-hlChart y)]
lemma lineChart_ball_preimage (x:ℝ)(r:ℝ):
    ball (hlChart.symm x) r=
      hlChart⁻¹' Ioo (x-r) (x+r):=by
  ext y
  rw [mem_ball,dist_eq_norm,lineChart_norm_diff,MeasurableEquiv.apply_symm_apply,mem_preimage,mem_Ioo]
  rw [abs_lt]
  constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]

lemma realHL_l2 (f:ℝ→ℝ)(hf:Measurable f)(hI:Integrable f volume)(hn:∀x,0≤f x):
    (∫⁻x:ℝ,ENNReal.ofReal ((realHL f x)^2))≤
      24*∫⁻x:ℝ,ENNReal.ofReal (f x^2):=by
  let g:=f∘hlChart
  have hg:Measurable g:=hf.comp hlChart.measurable
  have hgi:Integrable g volume:=(hlChart_preserving.integrable_comp hI.aestronglyMeasurable).mpr hI
  have H:=R17.actual_maximal_strong_rpow (d:=1) hg hgi (fun x=>hn _) (α:=0) (p:=2)
      (by norm_num) (by norm_num)
  norm_num [Real.rpow_two] at H
  have H1:(∫⁻x:ℝ,ENNReal.ofReal ((realHL f x)^2))=
      ∫⁻z:R136.BVSpace 1,ENNReal.ofReal ((R17.maxReal 0 g z)^2):=by
    exact hlChart_preserving.symm.lintegral_comp_emb hlChart.symm.measurableEmbedding
      (fun z:R136.BVSpace 1=>ENNReal.ofReal ((R17.maxReal 0 g z)^2))
  rw [H1]
  refine H.trans_eq ?_
  have he:(∫⁻z:R136.BVSpace 1,ENNReal.ofReal (g z^2))=
      ∫⁻t:ℝ,ENNReal.ofReal (f t^2):=
    hlChart_preserving.lintegral_comp_emb hlChart.measurableEmbedding
      (fun t:ℝ=>ENNReal.ofReal (f t^2))
  rw [he]

lemma realHL_interval_all (f:ℝ→ℝ)(hf:Measurable f)(hI:Integrable f volume)(hn:∀x,0≤f x):
    ∀ᵐ x ∂ (volume:Measure ℝ),∀r:ℝ,0<r→
      (∫⁻y in Ioo (x-r) (x+r),ENNReal.ofReal (f y))≤
        ENNReal.ofReal (2*r)*ENNReal.ofReal (realHL f x):=by
  let g:=f∘hlChart
  have hg:Measurable g:=hf.comp hlChart.measurable
  have hgi:Integrable g volume:=(hlChart_preserving.integrable_comp hI.aestronglyMeasurable).mpr hI
  have hmass:(∫⁻z:R136.BVSpace 1,ENNReal.ofReal (g z))≠∞:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall (fun z=>hn _))]
    exact ENNReal.ofReal_ne_top
  have ha:=R136.apertureMax_ae_finite (d:=1) (by norm_num)
    (α:=0) le_rfl (fun z=>ENNReal.ofReal (g z)) hmass
  have hpre:∀ᵐ x∂(volume:Measure ℝ),R136.posMax 0 (fun z=>ENNReal.ofReal (g z)) (hlChart.symm x)≠∞:=
    ae_of_ae_map hlChart_preserving.symm.aemeasurable (by rw [hlChart_preserving.symm.map_eq];exact ha)
  filter_upwards [hpre] with x hx r hr
  let y:=hlChart.symm x
  have H:=R136.posAvg_le_max (d:=1) (g:=fun z=>ENNReal.ofReal (g z)) (α:=0) hr
      (x:=y) (y:=y) (by simp)
  have he:volume (ball y r)=ENNReal.ofReal (2*r):=by
    rw [show ball y r=hlChart⁻¹' Ioo (x-r) (x+r) from lineChart_ball_preimage x r,
      ←Measure.map_apply hlChart.measurable measurableSet_Ioo,
      hlChart_preserving.map_eq,Real.volume_Ioo]
    congr 1;ring
  have hE:(∫⁻z in ball y r,ENNReal.ofReal (g z))=∫⁻t in Ioo (x-r) (x+r),ENNReal.ofReal (f t):=by
    rw [show ball y r=hlChart⁻¹' Ioo (x-r) (x+r) from lineChart_ball_preimage x r]
    exact hlChart_preserving.setLIntegral_comp_preimage measurableSet_Ioo
      (ENNReal.measurable_ofReal.comp hf)
  have hM:=mul_le_mul_right' H (volume (ball y r))
  rw [R136.posAvg_mul_vol _ _ hr,hE,he] at hM
  have hmax:R136.posMax 0 (fun z=>ENNReal.ofReal (g z)) y=ENNReal.ofReal (realHL f x):=
    (ENNReal.ofReal_toReal (show R136.posMax 0 (fun z=>ENNReal.ofReal (g z)) y≠∞ from hx)).symm
  rw [hmax,mul_comm (ENNReal.ofReal (realHL f x))] at hM
  exact hM

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTLowpassMaximal -/


namespace PlanarFourier.OST
open MeasureTheory Set Filter
open scoped Classical ENNReal SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000

lemma dyadicKernel_shell_point (L:ℝ)(hL:0<L)(y z:ℝ):
    ENNReal.ofReal (((1+|z-y|/L)^2)⁻¹)≤
      ∑'n:ℕ,(Ioo (y-(2:ℝ)^(n+1)*L) (y+(2:ℝ)^(n+1)*L)).indicator
        (fun _=>ENNReal.ofReal ((1/4:ℝ)^n)) z:=by
  let d:=|z-y|/L
  have hd:0≤d:=by unfold d;positivity
  have H:∃n:ℕ,d<(2:ℝ)^(n+1):=by
    obtain ⟨n,hn⟩:∃n:ℕ,d<(2:ℝ)^n:=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).eventually_gt_atTop d).exists
    exact ⟨n,hn.trans (by rw [pow_succ];linarith [show 0<(2:ℝ)^n by positivity])⟩
  let n:=Nat.find H
  have hn:d<(2:ℝ)^(n+1):=Nat.find_spec H
  have hn0:((1+d)^2)⁻¹≤ (1/4:ℝ)^n:=by
    by_cases he:n=0
    · simp [he]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg d])
    · have H1:(2:ℝ)^n≤d:=by
        have H':¬d<(2:ℝ)^(n-1+1):=fun hh=>by
          have hmin:=Nat.find_min' H hh
          change n≤n-1 at hmin
          omega
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero he),not_lt] at H'
      have H2:((2:ℝ)^n)^2≤ (1+d)^2:=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      refine (inv_anti₀ (by positivity) H2).trans_eq ?_
      rw [←pow_mul,Nat.mul_comm,pow_mul,←inv_pow];norm_num
  have hmem:z∈Ioo (y-(2:ℝ)^(n+1)*L) (y+(2:ℝ)^(n+1)*L):=by
    unfold d at hn
    have H:|z-y|<(2:ℝ)^(n+1)*L:=(div_lt_iff₀ hL).mp hn
    exact ⟨by linarith [(abs_lt.mp H).1],by linarith [(abs_lt.mp H).2]⟩
  refine (ENNReal.ofReal_le_ofReal hn0).trans ?_
  rw [←indicator_of_mem hmem (fun _=>ENNReal.ofReal ((1/4:ℝ)^n))]
  exact ENNReal.le_tsum n

lemma lowpass_maximal_point (A:ℝ)(hA:0<A)
    (hkernel:∀ (L:ℝ)(hL:0<L)(x:ℝ),
      ‖realInverseSchwartz (lowpassDilate L hL) x‖≤A/L/(1+|x|/L)^2)
    (V:ℝ→ℝ)(hV:Measurable V)(hI:Integrable V volume)(hV0:∀x,0≤V x):
    ∀ᵐ y ∂ (volume:Measure ℝ),∀L:ℝ,∀hL:0<L,∀x:ℝ,|x-y|≤L→
      (∫⁻z,ENNReal.ofReal ‖realInverseSchwartz (lowpassDilate L hL) (x-z)‖*ENNReal.ofReal (V z))≤
        ENNReal.ofReal (32*A)*ENNReal.ofReal (realHL V y):=by
  filter_upwards [realHL_interval_all V hV hI hV0] with y hy L hL x hxy
  let R:=fun n:ℕ=>(2:ℝ)^(n+1)*L
  let W:=fun n:ℕ=>Ioo (y-R n) (y+R n)
  let G:=fun (n:ℕ)(z:ℝ)=>(W n).indicator (fun z=>ENNReal.ofReal ((1/4:ℝ)^n)*ENNReal.ofReal (V z)) z
  have hK:0≤4*A/L:=by positivity
  have hpt:∀z,ENNReal.ofReal ‖realInverseSchwartz (lowpassDilate L hL) (x-z)‖*ENNReal.ofReal (V z)≤
      ENNReal.ofReal (4*A/L)*∑'n,G n z:=by
    intro z
    have hbase:1+|z-y|/L≤2*(1+|x-z|/L):=by
      have H:=abs_add (z-x) (x-y)
      rw [show z-x+(x-y)=z-y from by ring,abs_sub_comm z x] at H
      have H1:|z-y|/L≤|x-z|/L+1:=(div_le_iff₀ hL).mpr (by
        rw [add_mul,div_mul_cancel₀ _ hL.ne',one_mul];linarith)
      linarith [div_nonneg (abs_nonneg (x-z)) hL.le]
    have hker:‖realInverseSchwartz (lowpassDilate L hL) (x-z)‖≤
        (4*A/L)*((1+|z-y|/L)^2)⁻¹:=by
      refine (hkernel L hL (x-z)).trans ?_
      have H:=pow_le_pow_left₀ (by positivity) hbase 2
      rw [mul_pow] at H
      rw [←div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_left H (div_nonneg hA.le hL.le)).trans_eq (by ring)
    refine (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hker) _).trans ?_
    rw [ENNReal.ofReal_mul hK,mul_assoc]
    apply mul_le_mul_left'
    refine (mul_le_mul_right' (dyadicKernel_shell_point L hL y z) _).trans_eq ?_
    rw [←ENNReal.tsum_mul_right]
    refine tsum_congr (fun n=>?_ )
    unfold G W R
    by_cases h:z∈Ioo (y-(2:ℝ)^(n+1)*L) (y+(2:ℝ)^(n+1)*L)
    · simp [h]
    · simp [h]
  have hG:∀n,Measurable (G n):=fun n=>
    (measurable_const.mul (ENNReal.measurable_ofReal.comp hV)).indicator measurableSet_Ioo
  calc
    _≤∫⁻z,ENNReal.ofReal (4*A/L)*∑'n,G n z:=lintegral_mono hpt
    _=ENNReal.ofReal (4*A/L)*∑'n,∫⁻z,G n z:=by
      rw [lintegral_const_mul _ (Measurable.ennreal_tsum hG),lintegral_tsum (fun n=>(hG n).aemeasurable)]
    _≤ENNReal.ofReal (4*A/L)*∑'n,ENNReal.ofReal ((1/4:ℝ)^n)*
        (ENNReal.ofReal (2*R n)*ENNReal.ofReal (realHL V y)):=by
      apply mul_le_mul_left'
      apply ENNReal.tsum_le_tsum
      intro n
      unfold G
      have hVm:Measurable (fun z:ℝ=>ENNReal.ofReal (V z)):=ENNReal.measurable_ofReal.comp hV
      rw [lintegral_indicator measurableSet_Ioo,
        lintegral_const_mul (μ:=volume.restrict (W n)) (ENNReal.ofReal ((1/4:ℝ)^n)) hVm]
      exact mul_le_mul_left' (hy (R n) (by unfold R;positivity)) _
    _=_:=by
      let M:=ENNReal.ofReal (realHL V y)
      have hEq:∀n:ℕ,(1/4:ℝ)^n*(2*R n)=4*L*(1/2:ℝ)^n:=by
        intro n
        unfold R
        rw [pow_succ,show (1/2:ℝ)=(1/4)*2 by norm_num,mul_pow];ring
      have hseries:(∑'n:ℕ,ENNReal.ofReal ((1/2:ℝ)^n))=ENNReal.ofReal 2:=by
        rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      have hsum:(∑'n:ℕ,ENNReal.ofReal ((1/4:ℝ)^n)*(ENNReal.ofReal (2*R n)*M))=
          ENNReal.ofReal (8*L)*M:=by
        calc
          _=∑'n:ℕ,ENNReal.ofReal (4*L*(1/2:ℝ)^n)*M:=by
            apply tsum_congr
            intro n
            rw [←mul_assoc,←ENNReal.ofReal_mul (show 0≤(1/4:ℝ)^n by positivity),hEq]
          _=(∑'n:ℕ,ENNReal.ofReal (4*L*(1/2:ℝ)^n))*M:=ENNReal.tsum_mul_right
          _=(ENNReal.ofReal (4*L)*ENNReal.ofReal 2)*M:=by
            simp_rw [ENNReal.ofReal_mul (show 0≤4*L by positivity)]
            rw [ENNReal.tsum_mul_left,hseries]
          _=_:=by rw [←ENNReal.ofReal_mul (show 0≤4*L by positivity)];congr 2;ring
      rw [hsum,←mul_assoc,←ENNReal.ofReal_mul hK]
      congr 2
      field_simp [hL.ne'];ring

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTOverlapLocalL1 -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators SchwartzMap
open Filter
noncomputable section
set_option maxHeartbeats 2800000

lemma longTileOutput_expand {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)(x:ℝ):
    tileOutput (longTiles B J) ξ a c x=
      ∑i∈activeCutIndices B J ξ x,a i x*∑P∈cutTiles B J ξ x i,c P*tilePhysical P x:=by
  unfold tileOutput tileJumpFactor
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [show activeCutIndices B J ξ x=Finset.univ.filter (fun i=>(cutTiles B J ξ x i).Nonempty) from rfl,
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  by_cases hi:(cutTiles B J ξ x i).Nonempty
  · rw [if_pos hi]
    unfold cutTiles
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun P _=>?_ )
    split_ifs <;> ring
  · rw [if_neg hi]
    refine Finset.sum_eq_zero (fun P hp=>?_ )
    rw [if_neg (fun h=>hi ⟨P,mem_filter.mpr ⟨hp,h⟩⟩),mul_zero]

lemma active_longMarginal {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q:ℝ)(x:ℝ):
    ENNReal.ofReal (∑i∈activeCutIndices B J ξ x,‖a i x‖^q)≤longMarginal B J ξ a q x:=by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)]
  unfold longMarginal
  calc
    _=∑i∈activeCutIndices B J ξ x,
      (if ξ i.castSucc x∈longLowerUnion B J then ENNReal.ofReal (‖a i x‖^q) else 0):=by
      refine Finset.sum_congr rfl (fun i hi=>?_ )
      obtain ⟨P,hP⟩:=(mem_filter.mp hi).2
      have H: ξ i.castSucc x∈longLowerUnion B J:=by
        simp only [longLowerUnion,Set.mem_iUnion]
        exact ⟨P,(mem_filter.mp hP).1,((mem_filter.mp hP).2).1⟩
      rw [if_pos H]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>zero_le _)

def treeCutoffV {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)(c:MultiTile ρ→ℂ)
    (p q:ℤ)(r:ℝ):ℝ→ℝ:=
  cutoffVariationReal r (B.image (fun P=>P.freq.scale)) (fun b=>demodBlock B T c b) (q+2) ((q+1-p).toNat)

lemma overlap_long_demod_integral {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}
    (ho:∀P∈B,lOverlaps P T)
    {N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)(x:ℝ):
    PlanarFourier.cis2pi (-T.freq*x)*tileOutput (longTiles B J) ξ a c x=
      ∫y,realInverseSchwartz (lowpassDilate J.len J.len_pos) (x-y)*
        (∑i∈activeCutIndices B J ξ x,a i x*
          realInverseSchwartz (packetSpectrumSum (cutTiles B J ξ x i) T c) y):=by
  let ψ:=realInverseSchwartz (lowpassDilate J.len J.len_pos)
  let g:=fun i:Fin N=>realInverseSchwartz (packetSpectrumSum (cutTiles B J ξ x i) T c)
  have hbound:∃C:ℝ,∀y,‖ψ (x-y)‖≤C:=⟨ (SchwartzMap.seminorm ℝ 0 0) ψ,fun y=>SchwartzMap.norm_le_seminorm ℝ ψ (x-y)⟩
  obtain ⟨C,hC⟩:=hbound
  have hInt:∀i,Integrable (fun y=>ψ (x-y)*g i y) volume:=by
    intro i
    refine ((g i).integrable.norm.const_mul C).mono' (by fun_prop) (Eventually.of_forall (fun y=>?_ ))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
  rw [longTileOutput_expand,Finset.mul_sum]
  have hdist:(fun y:ℝ=>ψ (x-y)*(∑i∈activeCutIndices B J ξ x,a i x*g i y))=
      fun y:ℝ=>∑i∈activeCutIndices B J ξ x,ψ (x-y)*(a i x*g i y):=by
    funext y
    rw [Finset.mul_sum]
  change _=(∫y,ψ (x-y)*(∑i∈activeCutIndices B J ξ x,a i x*g i y))
  rw [hdist,integral_finset_sum _ (fun i _=>by
      have H: (fun y=>ψ (x-y)*(a i x*g i y))=fun y=>a i x*(ψ (x-y)*g i y):=funext (fun _=>by ring)
      rw [H];exact (hInt i).const_mul _)]
  refine Finset.sum_congr rfl (fun i hi=>?_ )
  change PlanarFourier.cis2pi (-T.freq*x)*(a i x*∑P∈cutTiles B J ξ x i,c P*tilePhysical P x)=
    ∫y,ψ (x-y)*(a i x*g i y)
  have he:(fun y=>ψ (x-y)*(a i x*g i y))=(fun y=>a i x*(ψ (x-y)*g i y)):=funext (fun _=>by ring)
  rw [he,integral_const_mul,true_lowpass_reproduce _ _ _ (longSelected_bandlimited ho ξ x i c) x,
    packetSpectrumSum_inverse]
  ring

lemma overlap_long_dual_bound {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}
    (hsep:separated S)(hB:B⊆fullTree S T)(ho:∀P∈B,lOverlaps P T)
    {j:ℤ}(hj:-1≤j∧j≤1)(hJ:∀P∈B,freqOffset P T=j)
    {p q:ℤ}(hpq:p≤q)(hBounds:∀P∈B,p≤P.time.scale∧P.time.scale≤q)
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}(hm:StrictMono (fun i=>ξ i x))
    (a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)
    {s r:ℝ}(hsr:s.HolderConjugate r)(hr:2<r):
    ENNReal.ofReal ‖tileOutput (longTiles B J) ξ a c x‖≤
      (longMarginal B J ξ a s x)^(1/s)*
        ∫⁻y,ENNReal.ofReal ‖realInverseSchwartz (lowpassDilate J.len J.len_pos) (x-y)‖*
          ENNReal.ofReal (treeCutoffV B T c p q r y):=by
  let A:=activeCutIndices B J ξ x
  let ψ:=realInverseSchwartz (lowpassDilate J.len J.len_pos)
  let g:=fun i:Fin N=>realInverseSchwartz (packetSpectrumSum (cutTiles B J ξ x i) T c)
  let V:=treeCutoffV B T c p q r
  let D:=longMarginal B J ξ a s x
  have hV0:∀y,0≤V y:=fun y=>cutoffVariationReal_nonneg ..
  have hVm:Measurable V:=cutoffVariationReal_measurable ..
  have hVI:Integrable V volume:=cutoffVariationReal_integrable hr ..
  have hpt:∀y,ENNReal.ofReal ‖∑i∈A,a i x*g i y‖≤D^(1/s)*ENNReal.ofReal (V y):=by
    intro y
    have hVar:=selected_spectrum_variation (J:=J) hsep hB ho hj hJ hpq hBounds hm c r hr y
    let K:= (∑i∈A,‖a i x‖^s)^(1/s)
    have hK:0≤K:=by unfold K;positivity
    have hH:=Real.inner_le_Lp_mul_Lq_of_nonneg (s:=A) (f:=fun i=>‖a i x‖)
      (g:=fun i=>‖g i y‖) hsr (fun _ _=>norm_nonneg _) (fun _ _=>norm_nonneg _)
    have hnorm:‖∑i∈A,a i x*g i y‖≤K*V y:=by
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_mul]
      exact hH.trans (mul_le_mul_of_nonneg_left hVar hK)
    have hK':ENNReal.ofReal K≤D^(1/s):=by
      unfold K D
      rw [←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)) (one_div_nonneg.mpr hsr.pos.le)]
      exact ENNReal.rpow_le_rpow (active_longMarginal B J ξ a s x) (one_div_nonneg.mpr hsr.pos.le)
    exact (ENNReal.ofReal_le_ofReal hnorm).trans (by rw [ENNReal.ofReal_mul hK];exact mul_le_mul_right' hK' _)
  let f:ℝ→ℂ:=fun y=>ψ (x-y)*∑i∈A,a i x*g i y
  have hInt:Integrable f volume:=by
    have hG:Integrable (fun y:ℝ=>∑i∈A,a i x*g i y) volume:=
      integrable_finset_sum _ (fun i _=>(g i).integrable.const_mul _)
    let C:ℝ:=(SchwartzMap.seminorm ℝ 0 0) ψ
    refine (hG.norm.const_mul C).mono' (by fun_prop) (Eventually.of_forall (fun y=>?_ ))
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ ψ (x-y)) (norm_nonneg _)
  have he:‖tileOutput (longTiles B J) ξ a c x‖=‖∫y,f y‖:=by
    have HF:(∫y,f y)=PlanarFourier.cis2pi (-T.freq*x)*tileOutput (longTiles B J) ξ a c x:=
      (overlap_long_demod_integral ho ξ a c x).symm
    rw [HF,norm_mul,PlanarFourier.cis2pi_norm,one_mul]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm f)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hInt.norm (Eventually.of_forall (fun y=>norm_nonneg _))]
  have H:∀y,ENNReal.ofReal ‖f y‖≤D^(1/s)*(ENNReal.ofReal ‖ψ (x-y)‖*ENNReal.ofReal (V y)):=by
    intro y
    unfold f
    rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    refine (mul_le_mul_left' (hpt y) _).trans_eq (by ac_rfl)
  refine (lintegral_mono H).trans_eq ?_
  have hψm:Measurable (fun y:ℝ=>ENNReal.ofReal ‖ψ (x-y)‖):=
    (ψ.continuous.comp (show Continuous (fun y:ℝ=>x-y) from by fun_prop)).measurable.norm.ennreal_ofReal
  have hU:Measurable (fun y:ℝ=>ENNReal.ofReal ‖ψ (x-y)‖*ENNReal.ofReal (V y)):=
    hψm.mul (ENNReal.measurable_ofReal.comp hVm)
  change (∫⁻y:ℝ,D^(1/s)*(ENNReal.ofReal ‖ψ (x-y)‖*ENNReal.ofReal (V y)))=
    D^(1/s)*∫⁻y:ℝ,ENNReal.ofReal ‖ψ (x-y)‖*ENNReal.ofReal (V y)
  exact lintegral_const_mul _ hU

end
end PlanarFourier.OST

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.OST.block_endpoints_no_inside
#print axioms PlanarFourier.OST.disjoint_blocks_variation
#print axioms PlanarFourier.OST.cutTiles_subset
#print axioms PlanarFourier.OST.sameScale_select_iff
#print axioms PlanarFourier.OST.cutTile_between_bounds
#print axioms PlanarFourier.OST.cutTime_mem
#print axioms PlanarFourier.OST.cutTime_bounds
#print axioms PlanarFourier.OST.cutTile_exact_band
#print axioms PlanarFourier.OST.selected_time_bands_disjoint
#print axioms PlanarFourier.OST.lowpassRaw_smooth
#print axioms PlanarFourier.OST.lowpassRaw_one
#print axioms PlanarFourier.OST.lowpassRaw_zero
#print axioms PlanarFourier.OST.lowpassRaw_compact
#print axioms PlanarFourier.OST.lowpass_scaled_inverse
#print axioms PlanarFourier.OST.lowpass_kernel_decay
#print axioms PlanarFourier.OST.real_fourier_translate
#print axioms PlanarFourier.OST.true_lowpass_reproduce
#print axioms PlanarFourier.OST.packetSpectrumSum_inverse
#print axioms PlanarFourier.OST.cutoffSpectrum_freq_partition
#print axioms PlanarFourier.OST.cutoffSpectrum_inverse
#print axioms PlanarFourier.OST.cutoffSpectrum_interval
#print axioms PlanarFourier.OST.longSelected_bandlimited
#print axioms PlanarFourier.OST.selected_spectrum_variation
#print axioms PlanarFourier.OST.hlChart_preserving
#print axioms PlanarFourier.OST.hlChart_apply
#print axioms PlanarFourier.OST.hlChart_inner
#print axioms PlanarFourier.OST.realHL_nonneg
#print axioms PlanarFourier.OST.realHL_measurable
#print axioms PlanarFourier.OST.lineChart_norm_diff
#print axioms PlanarFourier.OST.lineChart_ball_preimage
#print axioms PlanarFourier.OST.realHL_l2
#print axioms PlanarFourier.OST.realHL_interval_all
#print axioms PlanarFourier.OST.dyadicKernel_shell_point
#print axioms PlanarFourier.OST.lowpass_maximal_point
#print axioms PlanarFourier.OST.longTileOutput_expand
#print axioms PlanarFourier.OST.active_longMarginal
#print axioms PlanarFourier.OST.overlap_long_demod_integral
#print axioms PlanarFourier.OST.overlap_long_dual_bound
