import R339.CSWZNonstickySmallAssembly
import R339.CSWZLargeRefinement
import R339.CSWZSlabletPhysicalUpper
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

lemma actual_point_coarse_image {k m j h:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):
    actualFiberImage I Prod.fst (fun z=>directionParent j (j-h) z.2) p=
      (incidencePointDirections I p).image (directionParent j (j-h)):=by
  ext g
  constructor
  · intro hg
    obtain ⟨z,hz,hzp,hg⟩:=actualFiberImage_mem.mp hg
    have hzpair:z=(p,z.2):=Prod.ext hzp rfl
    exact mem_image_actual.mpr ⟨z.2,incidencePointDirections_mem.mpr (hzpair ▸ hz),hg⟩
  · intro hg
    obtain ⟨u,hu,he⟩:=mem_image_actual.mp hg
    exact actualFiberImage_mem.mpr ⟨(p,u),incidencePointDirections_mem.mp hu,rfl,he⟩

lemma actual_point_coarse_child_count {k m j h:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m))(g:Lattice (k*m)):
    (fiberSet I (fun z=>(z.1,directionParent j (j-h) z.2)) (p,g)).card=
      ((incidencePointDirections I p).filter fun v=>directionParent j (j-h) v=g).card:=by
  let A:=fiberSet I (fun z=>(z.1,directionParent j (j-h) z.2)) (p,g)
  let B:=(incidencePointDirections I p).filter fun v=>directionParent j (j-h) v=g
  have HE:A.image Prod.snd=B:=by
    ext v
    constructor
    · intro hv
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
      have hpz:z.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hz).2
      have hzpair:z=(p,z.2):=Prod.ext hpz rfl
      exact Finset.mem_filter.mpr ⟨incidencePointDirections_mem.mpr (hzpair ▸ (mem_fiberSet_actual.mp hz).1),congrArg Prod.snd (mem_fiberSet_actual.mp hz).2⟩
    · intro hv
      obtain ⟨hvP,hvg⟩:=Finset.mem_filter.mp hv
      exact mem_image_actual.mpr ⟨(p,v),mem_fiberSet_actual.mpr ⟨incidencePointDirections_mem.mp hvP,Prod.ext rfl hvg⟩,rfl⟩
  change A.card=B.card
  rw [←HE,Finset.card_image_of_injOn]
  intro x hx y hy he
  exact Prod.ext ((congrArg Prod.fst (mem_fiberSet_actual.mp hx).2).trans (congrArg Prod.fst (mem_fiberSet_actual.mp hy).2).symm) he

/-- Actual large-drop assembly. The prepared retained configuration
has point/slablet and direction fibers that are genuinely jointly
regularized. Given the proven sparse local gain and previous KT
exponent, this combines (3.36) and (3.37) for the SAME incidence set.
Explicit loss factors are fixed dimensional and powers of L,K. -/
theorem actual_nonsticky_large_assembly {k m j n h M:ℕ}(hn:n≤j)(hh:h≤j-n)
    {P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{I:Finset (ActualIncidence k m)}
    (hI:I⊆actualIncidences P S)(hPg:GridPoints (dyScale j) P)(hBox:∀p∈P,p∈unitCube (k+m))
    (hDir:∀p∈P,∀g∈S p,StrictGridDirection j g)
    {s C L K η ρ e loss Ckt es:ℝ}(hC:0<C)(hL:0<L)(hK:0<K)
    (R:LargeRefined k m j n h M P S I s C L K)
    (hSps:((2*K)^2)*((L*C)*(2*K)*K)≤dyScale h^(-es))
    (hSpkt:((2*K)^2)*((2*K)*(K*(L*C)))≤dyScale (j-h)^(-e))
    (hCkt:0≤Ckt)(hCktbar:Ckt≤dyScale (j-h)^(-e))
    (hPKT:LiteralGridKatzTao (dyScale j) (k:ℝ) Ckt j P)
    (hKT:PositiveKTAt 1 k m (j-h) s e loss)
    (hSparse:∀F∈R.T.image (coarseAffineForPair j n),∀Mz:ℕ,0<Mz→∀Cs Ks:ℝ,0≤Cs→0≤Ks→Ks*Cs≤dyScale h^(-es)→
      (∀x∈actualSlabletPoints j n h R.T F,Mz≤(slabletUnionDirections j n h R.T F x).card∧
        ((slabletUnionDirections j n h R.T F x).card:ℝ)≤Ks*Mz)→
      (∀x∈actualSlabletPoints j n h R.T F,directionGridSpread h (slabletUnionDirections j n h R.T F x) s Cs)→
      dyScale h^(η-ρ)*((actualSlabletPoints j n h R.T F).card:ℝ)*(Mz:ℝ)≤
        ((4*m+5:ℕ)^k:ℝ)*(actualFiberImage R.T (coarseAffineForPair j n) (slabletMidAffine j n h) F).card):
    dyScale (j-h)^loss*dyScale h^(η-ρ)*(P.card:ℝ)*(M:ℝ)≤
      L^3*K^2*(2*K)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*
        (((4*m+5:ℕ)^k:ℝ)^2)*(affineGridFamily j P S).card:=by
  let T:=R.T
  let V:=T.image (slabletPointLabel j n h)
  let U:=T.image Prod.fst
  let B:=T.image (fun z=>(z.1,directionParent j (j-h) z.2))
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let Kp:ℝ:=((2*m+5:ℕ)^(k+m):ℝ)
  let Kz:ℝ:=((2*m+5:ℕ)^k:ℝ)
  let LL:ℝ:=(2*K)^2
  let g:=dyScale h^(η-ρ)/Kf
  have hKf:0<Kf:=by unfold Kf;positivity
  have hg:0<g:=div_pos (Real.rpow_pos_of_pos (dyScale_pos h) _) hKf
  obtain ⟨v,hv,hMin⟩:=Finset.exists_min_image V (fun v=>(slabletUnionDirections j n h T v.1 v.2).card) (R.nonempty.image _)
  let Mmid:ℕ:=(slabletUnionDirections j n h T v.1 v.2).card
  have hMmid:0<Mmid:=by
    unfold Mmid slabletUnionDirections
    rw [Prod.eta]
    exact (actualFiberImage_nonempty hv).card_pos
  have hG:∀F∈T.image (coarseAffineForPair j n),g*((actualSlabletPoints j n h T F).card:ℝ)*(Mmid:ℝ)≤
      (actualFiberImage T (coarseAffineForPair j n) (slabletMidAffine j n h) F).card:=by
    intro F hF
    have H:=hSparse F hF Mmid hMmid ((L*C)*(2*K)*K) LL (by positivity) (by positivity) hSps
      (fun x hx=>⟨hMin (F,x) (slabletPointLabel_mem.mpr hx),R.unionComparable (F,x) (slabletPointLabel_mem.mpr hx) v hv⟩)
      (fun x hx=>R.unionSpread (F,x) (slabletPointLabel_mem.mpr hx))
    unfold g
    apply (mul_le_mul_right hKf).mp
    calc
      _=dyScale h^(η-ρ)*((actualSlabletPoints j n h T F).card:ℝ)*(Mmid:ℝ):=by field_simp <;> ring
      _≤_:=H.trans_eq (by ring)
  have hTBox:∀z∈T,z.1∈unitCube (k+m):=fun z hz=>hBox _ (actualIncidences_mem.mp (hI (R.sub hz))).1
  have hTDir:∀z∈T,StrictGridDirection j z.2:=fun z hz=>hDir _ (actualIncidences_mem.mp (hI (R.sub hz))).1 _ (actualIncidences_mem.mp (hI (R.sub hz))).2
  let Hov:=Kp*LL*Kf*LL/g
  have hHov:0≤Hov:=by unfold Hov;positivity
  have hOverlap:=actual_mid_gain_physical_upper hn hh T hTBox hTDir (show 0<(Mmid:ℝ) by exact_mod_cast hMmid)
    (show 0≤LL by unfold LL;positivity) (show 0≤LL by unfold LL;positivity) hg
    (fun F hF x hx=>R.unionComparable (F,x) (slabletPointLabel_mem.mpr hx) v hv)
    hG R.affineSlabletComparable
  obtain ⟨p0,hp0,hMinP⟩:=Finset.exists_min_image U (fun p=>(actualFiberImage T Prod.fst (fun z=>directionParent j (j-h) z.2) p).card) (R.nonempty.image _)
  let Mz:ℕ:=(actualFiberImage T Prod.fst (fun z=>directionParent j (j-h) z.2) p0).card
  have hMz:0<Mz:=(actualFiberImage_nonempty hp0).card_pos
  obtain ⟨w,hw,hMinH⟩:=Finset.exists_min_image B (fun w=>(fiberSet T (fun z=>(z.1,directionParent j (j-h) z.2)) w).card) (R.nonempty.image _)
  let Hz:ℕ:=(fiberSet T (fun z=>(z.1,directionParent j (j-h) z.2)) w).card
  have hHz:0<Hz:=fiberSet_pos T (fun z=>(z.1,directionParent j (j-h) z.2)) (mem_image_actual.mpr (mem_image_actual.mp hw))
  let S0:=incidencePointDirections T
  let D0:=fun p=>(S0 p).image (directionParent j (j-h))
  have hDMin:∀p∈U,Mz≤(D0 p).card:=by
    intro p hp
    unfold D0 S0
    rw [←actual_point_coarse_image]
    exact hMinP p hp
  have hDMax:∀p∈U,((D0 p).card:ℝ)≤LL*Mz:=by
    intro p hp
    unfold D0 S0
    rw [←actual_point_coarse_image]
    exact R.pointCoarseComparable p hp p0 hp0
  have hChild:∀p∈U,∀g∈D0 p,Hz≤((S0 p).filter fun u=>directionParent j (j-h) u=g).card∧
      (((S0 p).filter fun u=>directionParent j (j-h) u=g).card:ℝ)≤2*K*Hz:=by
    intro p hp g hg
    obtain ⟨u,hu,he⟩:=mem_image_actual.mp hg
    have hwB:(p,g)∈B:=mem_image_actual.mpr ⟨(p,u),incidencePointDirections_mem.mp hu,Prod.ext rfl he⟩
    rw [←actual_point_coarse_child_count]
    exact ⟨hMinH _ hwB,R.pointChildComparable _ hwB w hw⟩
  have hDspread:∀p∈U,directionGridSpread (j-h) (D0 p) s ((2*K)*(K*(L*C))):=by
    intro p hp
    have hN:(S0 p).Nonempty:=by
      obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
      have hzpair:z=(p,z.2):=Prod.ext hzp rfl
      exact ⟨z.2,incidencePointDirections_mem.mpr (hzpair ▸ hz)⟩
    apply actual_parent_spread_comparable (show j-h≤j by omega) (S0 p) hN (by positivity) (by positivity) (R.pointSpread p hp)
    intro u hu v hv
    obtain ⟨u0,hu0,hue⟩:=mem_image_actual.mp hu
    obtain ⟨v0,hv0,hve⟩:=mem_image_actual.mp hv
    have huB:(p,u)∈B:=mem_image_actual.mpr ⟨(p,u0),incidencePointDirections_mem.mp hu0,Prod.ext rfl hue⟩
    have hvB:(p,v)∈B:=mem_image_actual.mpr ⟨(p,v0),incidencePointDirections_mem.mp hv0,Prod.ext rfl hve⟩
    rw [←actual_point_coarse_child_count,←actual_point_coarse_child_count]
    exact R.pointChildComparable _ huB _ hvB
  have hChoose:∀p:Param (k+m),∃W:Finset (Lattice (k*m)),p∈U→W⊆D0 p∧W.card=Mz:=by
    intro p
    by_cases hp:p∈U
    · obtain ⟨W,hW,hWc⟩:=Finset.exists_subset_card_eq (hDMin p hp)
      exact ⟨W,fun _=>⟨hW,hWc⟩⟩
    · exact ⟨∅,fun H=>(hp H).elim⟩
  choose W hW using hChoose
  have hWSub:∀p∈U,W p⊆D0 p:=fun p hp=>(hW p hp).1
  have hWCard:∀p∈U,(W p).card=Mz:=fun p hp=>(hW p hp).2
  have hWDir:∀p∈U,∀g∈W p,StrictGridDirection (j-h) g:=by
    intro p hp g hg
    obtain ⟨v,hv,rfl⟩:=mem_image_actual.mp (hWSub p hp hg)
    exact strictGridDirection_parent v (hTDir _ (incidencePointDirections_mem.mp hv))
  have hWSp:∀p∈U,directionGridSpread (j-h) (W p) s (dyScale (j-h)^(-e)):=by
    intro p hp
    apply directionGridSpread_mono_constant hSpkt
    apply directionGridSpread_restrict (by positivity) (hWSub p hp) LL (by unfold LL;positivity) _ (hDspread p hp)
    rw [hWCard p hp]
    exact hDMax p hp
  have hUP:U⊆P:=by
    intro p hp
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hp
    exact (actualIncidences_mem.mp (hI (R.sub hz))).1
  have hUKT:=actual_gridKT_subset_const (dyScale_pos j) hPg hUP le_rfl hPKT
  have HB:=actual_physical_bucket_sum (show h≤j by omega) T R.nonempty (gridPoint_subset hPg hUP) hCkt hCktbar hHov hUKT hKT W Mz Hz hMz hWCard hWDir hWSp
    (fun p hp g hg=>(hChild p hp g (hWSub p hp hg)).1) hOverlap
  obtain ⟨p,hp⟩:=R.nonempty.image Prod.fst
  have hMassUpper:((S0 p).card:ℝ)≤LL*(Mz:ℝ)*(2*K)*(Hz:ℝ):=by
    have H0:(S0 p).card=∑v∈D0 p,((S0 p).filter fun u=>directionParent j (j-h) u=v).card:=
      Finset.card_eq_sum_card_fiberwise (f:=directionParent j (j-h)) (fun _ hu=>Finset.mem_image_of_mem _ hu)
    rw [H0,Nat.cast_sum]
    calc
      _≤∑_v∈D0 p,2*K*(Hz:ℝ):=Finset.sum_le_sum fun v hv=>(hChild p hp v hv).2
      _=((D0 p).card:ℝ)*(2*K*Hz):=by simp [nsmul_eq_mul]
      _≤LL*(Mz:ℝ)*(2*K*Hz):=mul_le_mul_of_nonneg_right (hDMax p hp) (by positivity)
      _=_:=by ring
  have hMM:(M:ℝ)≤(L*K)*(LL*(2*K))*(Mz:ℝ)*(Hz:ℝ):=
    (R.mass p hp).trans ((mul_le_mul_of_nonneg_left hMassUpper (mul_nonneg hL.le hK.le)).trans_eq (by ring))
  have hGainTotal:((dyScale (j-h)^loss*(P.card:ℝ)*(M:ℝ))*g)≤
      L^3*K^2*(2*K)^7*Kz*Kp*Kf*(T.image (fineAffineOnPair j)).card:=by
    calc
      _≤dyScale (j-h)^loss*(L^2*K*U.card)*((L*K)*(LL*(2*K))*(Mz:ℝ)*(Hz:ℝ))*g:=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left R.density (Real.rpow_nonneg (dyScale_pos _).le _))
          hMM (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg (dyScale_pos _).le _) (mul_nonneg (mul_nonneg (sq_nonneg L) hK.le) (Nat.cast_nonneg _)))) hg.le
      _=(L^3*K^2*LL*(2*K)*g)*(dyScale (j-h)^loss*(U.card:ℝ)*(Mz:ℝ)*(Hz:ℝ)):=by ring
      _≤(L^3*K^2*LL*(2*K)*g)*(Kz*Hov*(T.image (fineAffineOnPair j)).card):=
        mul_le_mul_of_nonneg_left HB (by positivity)
      _=_:=by unfold Hov LL;field_simp;ring
  have hTotal:dyScale (j-h)^loss*dyScale h^(η-ρ)*(P.card:ℝ)*(M:ℝ)≤
      L^3*K^2*(2*K)^7*Kz*Kp*Kf^2*(T.image (fineAffineOnPair j)).card:=by
    have H:=mul_le_mul_of_nonneg_right hGainTotal hKf.le
    convert H using 1
    · unfold g
      field_simp <;> ring
    · ring
  have Hsub:=fineAffineOnPair_subset (j:=j) (R.sub.trans hI)
  exact hTotal.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Hsub) (by positivity))
end
end R339.CSWZ
