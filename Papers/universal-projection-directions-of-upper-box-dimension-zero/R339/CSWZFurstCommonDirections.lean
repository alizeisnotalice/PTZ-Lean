import R339.CSWZFurstRegularGeometry
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma directionGridSpread_uniform {k m j:ℕ}(D:Finset (Lattice (k*m)))(hD:D.Nonempty)(γ C:ℝ)
    (hSp:directionGridSpread j D γ C):
    WeightedIndexedLiteralSpread j (gridCell (dyScale j)) D (uniformFiniteWeight D) γ C:=by
  intro T hT l hSing
  have H:=hSp T hT l hSing
  have hD0:0<(D.card:ℝ):=by exact_mod_cast hD.card_pos
  change ∑_i∈T,(D.card:ℝ)⁻¹≤C*(2:ℝ)^(-γ*(l:ℝ))
  simp only [Finset.sum_const]
  rw [nsmul_eq_mul,←div_eq_mul_inv]
  exact (div_le_iff₀ hD0).mpr H

lemma affineGridFamily_count {k m j:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (D:Finset (Lattice (k*m)))(hS:∀p∈P,S p⊆D):
    (affineGridFamily j P S).card=
      ∑g∈D,projectionCoverCount (dyScale j) ((P.filter fun p=>g∈S p).image (coordinateProjection (gridCenter (dyScale j) g))):=by
  let E:=fun g:Lattice (k*m)=>(((P.filter fun p=>g∈S p).image (coordinateProjection (gridCenter (dyScale j) g))).image (gridIndex (dyScale j))).image (fun v=>(g,v))
  have hE:affineGridFamily j P S=D.biUnion E:=by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hz
      exact Finset.mem_biUnion.mpr ⟨g,hS p hp hg,Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hg⟩)),rfl⟩⟩
    · intro hz
      obtain ⟨g,hg,hz⟩:=Finset.mem_biUnion.mp hz
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      exact affineGridFamily_mem.mpr ⟨p,(Finset.mem_filter.mp hp).1,g,(Finset.mem_filter.mp hp).2,rfl⟩
  rw [hE,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro g hg
    unfold E projectionCoverCount
    exact Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)
  · intro g hg h hh hne
    rw [Function.onFun,Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨v',hv',he⟩:=Finset.mem_image.mp hz'
    exact hne (congrArg Prod.fst he).symm

/-- When point-dependent shadings occupy a sufficiently large fraction
of one common spread-out direction family, the actual sticky
projection theorem gives the affine count, with no product-assumption.
The loss is constant (one half of M) rather than a dimension exponent. -/
theorem actual_regular_furst_common {k m:ℕ}(hk:0 < k)(hm:0 < m)(t γ u:ℝ)(ht:0 ≤ t)(hγ:0 < γ)(hγ1:γ ≤ 1)(hu:0 ≤ u)(hut:u < t)(huk:u < k):
    ∃b:ℝ,0<b∧∃J:ℕ,∀j≥J,∀P:Finset (Param (k+m)),
    RegularGridSupport j P t ((dyScale j)^(-b)) →
    ∀D:Finset (Lattice (k*m)),D.Nonempty→(∀g∈D,∀i,|gridCenter (dyScale j) g i|≤1)→
    directionGridSpread j D γ ((dyScale j)^(-b)) →
    ∀M:ℕ,0<M→(dyScale j)^b*(D.card:ℝ)≤M →
    ∀S:Param (k+m)→Finset (Lattice (k*m)),(∀p∈P,S p⊆D∧(S p).card=M)→
      (M:ℝ)*(dyScale j)^(-u)/2≤(affineGridFamily j P S).card:=by
  obtain ⟨e,he,J0,hJ0⟩:=actual_regular_projection_uniform hk hm t γ u ht hγ hγ1 hu hut huk
  let b:=e/4
  have hb:0<b:=by positivity
  have hTail:∀ᶠ j:ℕ in atTop,4*(dyScale j)^(e-b) < 1:=
    ((dyScale_pos_power_zero (show 0<e-b by unfold b;linarith)).const_mul 4).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨b,hb,max J0 J1,?_⟩
  intro j hj P hReg D hD hDir hSpread M hM hFrac S hS
  let δ:=dyScale j
  let μ:=uniformFiniteWeight P
  let ν:=uniformFiniteWeight D
  let center:=gridCenter δ (D:=k*m)
  let cells:=gridCell δ (D:=k*m)
  have hδ:=dyScale_pos j
  have hC:0≤δ^(-b):=Real.rpow_nonneg hδ.le _
  have hBudget:δ^(-b)≤δ^(-e):=Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (by unfold b;linarith)
  have hBudget2:max (δ^(-b)) ((δ^(-b))^2)≤δ^(-e):=by
    apply max_le hBudget
    rw [←Real.rpow_mul_natCast hδ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (by unfold b;norm_num;linarith)
  have hReg':FiniteStickyRegular P μ δ t (δ^(-e)):=
    finite_regular_mono_constant hδ hBudget2 (regularGridSupport_uniform_mass hC hReg)
  have hSp:=directionGridSpread_uniform D hD γ (δ^(-b)) hSpread
  have hSp':WeightedIndexedLiteralSpread j cells D ν γ (δ^(-e)):=fun T hT l hl=>(hSp T hT l hl).trans (mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg (by norm_num) _))
  have hD0:0<(D.card:ℝ):=by exact_mod_cast hD.card_pos
  have hMν:∑i∈D,ν i=1:=by unfold ν uniformFiniteWeight;simp [nsmul_eq_mul,hD0.ne']
  obtain ⟨G,hG,hBad,hGood⟩:=hJ0 j (by omega:J0≤j) P μ hReg.2.2.1 hReg' center cells D ν hD (fun _ _=> inv_nonneg.mpr hD0.le) hMν hDir
    (fun g hg=>⟨gridCenter δ g,(gridCell_iff hδ _ _).mpr (R339.Frostman.gridIndex_center hδ g)⟩)
    (fun g hg θ hθ=>grid_dist_center hδ hθ) hSp'
  let Q:=fun g=>P.filter fun p=>g∈S p
  let Good:=G.filter fun g=>δ^e≤finiteMass (Q g) μ
  have hGsub:Good⊆G:=Finset.filter_subset _ _
  have hP0:0<(P.card:ℝ):=by exact_mod_cast hReg.1.card_pos
  have hQμ:∀g,finiteMass (Q g) μ=((Q g).card:ℝ)/(P.card:ℝ):=by intro g;simp [finiteMass,μ,uniformFiniteWeight,div_eq_mul_inv]
  have hMass:∑g∈D,finiteMass (Q g) μ=M:=by
    simp_rw [hQμ]
    rw [←Finset.sum_div]
    have hEq:∑g∈D,(Q g).card=∑p∈P,(S p).card:=by
      calc
        _=∑g∈D,∑p∈P, if g∈S p then 1 else 0:=by apply Finset.sum_congr rfl;intro g hg;rw [←Finset.sum_filter];simp [Q]
        _=∑p∈P,∑g∈D, if g∈S p then 1 else 0:=Finset.sum_comm
        _=_:=by
          apply Finset.sum_congr rfl
          intro p hp
          rw [←Finset.sum_filter]
          have H:D.filter (fun g=>g∈S p)=S p:=by ext g;simp;exact fun hg=>(hS p hp).1 hg
          rw [H]
          simp
    rw [←Nat.cast_sum,hEq,Finset.sum_congr rfl (fun p hp=>(hS p hp).2)]
    simp [hP0.ne']
  have hEach:∀g,finiteMass (Q g) μ≤1:=fun g=>by
    rw [hQμ]
    exact (div_le_one hP0).mpr (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
  have hBad':((D\G).card:ℝ)≤δ^e*D.card:=by
    unfold finiteMass ν uniformFiniteWeight at hBad
    simp only [Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv] at hBad
    have hDE:(fun a b:Lattice (k*m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Lattice (k*m))):=Subsingleton.elim _ _
    rw [hDE] at hBad
    exact (div_le_iff₀ hD0).mp hBad
  have hSmall:∑g∈G\Good,finiteMass (Q g) μ≤δ^e*D.card:=by
    calc
      _≤∑_g∈G\Good,δ^e:=Finset.sum_le_sum fun g hg=>le_of_lt (lt_of_not_ge fun H=>(Finset.mem_sdiff.mp hg).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hg).1,H⟩))
      _=δ^e*((G\Good).card:ℝ):=by simp;ring
      _≤ _:=mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset.trans hG))) (Real.rpow_nonneg hδ.le _)
  have hBMass:∑g∈D\G,finiteMass (Q g) μ≤δ^e*D.card:=by
    calc
      _≤∑_g∈D\G,1:=Finset.sum_le_sum fun g _=>hEach g
      _≤ _:=by simpa using hBad'
  have hPart:∑g∈D,finiteMass (Q g) μ=(∑g∈D\G,finiteMass (Q g) μ)+(∑g∈G\Good,finiteMass (Q g) μ)+∑g∈Good,finiteMass (Q g) μ:=by
    rw [←Finset.sum_sdiff hG,←Finset.sum_sdiff hGsub]
    ring
  have hGoodCard:(M:ℝ)/2≤Good.card:=by
    have hE:2*δ^e*D.card < (M:ℝ)/2:=by
      have HH:=mul_lt_mul_of_pos_right (hJ1 j (by omega:J1≤j)) (mul_pos (Real.rpow_pos_of_pos hδ b) hD0)
      rw [show 4*(dyScale j)^(e-b)*(δ^b*(D.card:ℝ))=4*δ^e*D.card by
        unfold δ;rw [show 4*(dyScale j)^(e-b)*((dyScale j)^b*(D.card:ℝ))=4*((dyScale j)^(e-b)*(dyScale j)^b)*D.card by ring,←Real.rpow_add hδ,sub_add_cancel]] at HH
      linarith only [HH,hFrac]
    have hU:∑g∈Good,finiteMass (Q g) μ≤Good.card:=by simpa using Finset.sum_le_sum (fun g (hg:g∈Good)=>hEach g)
    linarith only [hMass,hPart,hBMass,hSmall,hE,hU]
  rw [affineGridFamily_count P S D (fun p hp=>(hS p hp).1),Nat.cast_sum]
  calc
    _=(M/2:ℝ)*δ^(-u):=by ring
    _≤(Good.card:ℝ)*δ^(-u):=mul_le_mul_of_nonneg_right hGoodCard (Real.rpow_nonneg hδ.le _)
    _=∑_g∈Good,δ^(-u):=by simp
    _≤∑g∈Good,(projectionCoverCount δ ((Q g).image (coordinateProjection (center g))):ℝ):=
      Finset.sum_le_sum fun g hg=>hGood g (hGsub hg) (Q g) (Finset.filter_subset _ _) (Finset.mem_filter.mp hg).2
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (hGsub.trans hG) (fun _ _ _=>Nat.cast_nonneg _)

end
end R339.CSWZ
