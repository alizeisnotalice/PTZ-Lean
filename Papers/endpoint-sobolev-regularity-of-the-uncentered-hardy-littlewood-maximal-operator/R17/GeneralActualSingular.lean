import R17.GeneralEndpoint
import R17.GeneralActualLocalShift
import R17.GeneralLargeBand
import R17.BVMaxMassBound
import R17.CubeCompactCover
import R17.ActualLipschitzNullMass
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]{B ρ δ:ℝ}
variable {I0:Type*}[Nonempty I0](F:I0→GeneralPair d B ρ δ)

def localCubeFactor (d:ℕ)(C:ℝ):ℝ:=C*(3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d))
def singularCubeFactor (d:ℕ)(C:ℝ):ℝ:=4*(d:ℝ)^2*localCubeFactor d C*(9:ℝ)^d

lemma localCubeFactor_pos {C:ℝ}(hC:0<C)(hd:0<d):0<localCubeFactor d C:=by
  have h:=annularCutoffC_pos
  unfold localCubeFactor
  positivity
lemma singularCubeFactor_pos {C:ℝ}(hC:0<C)(hd:0<d):0<singularCubeFactor d C:=by
  have h:=localCubeFactor_pos (d:=d) hC hd
  unfold singularCubeFactor
  positivity

lemma measure_small_cover_estimate (ν μ:Measure (X d))
    {D:ℝ}(hD:0≤D){K O:Set (X d)}{s:ℝ}(hs:0<s)
    (hK:IsCompact K)(hO:IsOpen O)(hKO:cthickening (4*(d:ℝ)*s) K⊆O)
    (hLocal:∀c:X d,ν (openCube c s)≤ENNReal.ofReal D*μ (openCube c (3*s))):
    ν K≤ENNReal.ofReal (D*(9:ℝ)^d)*μ O:=by
  obtain ⟨P,hP,hSub,hCount⟩:=compact_cube_cover hK hs
  calc
    _≤ν (⋃p∈P,openCube (gridCenter s p) s):=measure_mono hP
    _≤∑p∈P,ν (openCube (gridCenter s p) s):=measure_biUnion_finset_le _ _
    _≤∑p∈P,ENNReal.ofReal D*μ (openCube (gridCenter s p) (3*s)):=
      Finset.sum_le_sum (fun p _=>hLocal (gridCenter s p))
    _=ENNReal.ofReal D*(∑p∈P,μ (openCube (gridCenter s p) (3*s))):=by rw [Finset.mul_sum]
    _≤ENNReal.ofReal D*((9:ℝ≥0∞)^d*μ O):=
      mul_le_mul_left' (grid_triple_measure_sum μ hs P hO.measurableSet (fun p hp=>(hSub p hp).trans hKO)) _
    _=_:=by rw [←mul_assoc,←show ENNReal.ofReal ((9:ℝ)^d)=(9:ℝ≥0∞)^d by rw [ENNReal.ofReal_pow (by norm_num:0≤(9:ℝ)),ENNReal.ofReal_ofNat],←ENNReal.ofReal_mul hD]

/-- Local cube estimate with the explicit source parameter t≤ℓ(Q)/4.
Global BV and the literal support/normalization are the only inputs. -/
theorem general_actual_local_from_global (hρ:0≤ρ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget (fun J g=>generalBand F g J) C)
    {J:Set ℝ}(hJc:Convex ℝ J)(hJn:J.Nonempty){t:ℝ}(ht:0<t)(hJt:J⊆Ioc 0 t)
    {g:X d→ℝ}(hg:Integrable g volume)(G:PolarGradient univ g)(K:PolarGradient univ (generalBand F g J))
    (c:X d){r:ℝ}(hr:0<r)(htr:2*t≤r):
    K.mass (openCube c r)≤ENNReal.ofReal (localCubeFactor d C)*G.mass (openCube c (3*r)):=
  generic_signedBand_local_BV_explicit (fun J g=>generalBand F g J) hC hGlobal
    (generalBand_local_signed_shift F hρ) J hJc hJn t ht hJt g hg G K c r hr htr

/-- Actual compact null-set estimate for unrestricted positive intervals.
For small radii use the proved triple-cube estimate on a finite mesh;
for large radii use the literal BV-translation Lipschitz estimate.
Splitting and the weighted lattice measure estimate handle all mixed
intervals without assuming continuity at singular points. -/
theorem general_actual_compact_null_from_global (hρ:0≤ρ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget (fun J g=>generalBand F g J) C)
    {J:Set ℝ}(hJc:Convex ℝ J)(hJn:J.Nonempty)(hJp:J⊆Ioi 0)
    {g:X d→ℝ}(hg:Integrable g volume)(G:PolarGradient univ g)(U:PolarGradient univ (generalBand F g J))
    {K:Set (X d)}(hK:IsCompact K)(hNull:volume K=0):
    U.mass K≤ENNReal.ofReal (singularCubeFactor d C)*G.mass K:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let D:=localCubeFactor d C
  let E:=singularCubeFactor d C
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  have hD:0<D:=localCubeFactor_pos hC hd
  have hE:0<E:=singularCubeFactor_pos hC hd
  have hEO:U.mass K≤ENNReal.ofReal E*G.mass K:=by
    rw [K.measure_eq_iInf_isOpen G.mass]
    simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hE) ENNReal.ofReal_ne_top]
    apply le_iInf
    intro O
    apply le_iInf
    intro hKO
    apply le_iInf
    intro hO
    obtain ⟨η,hη,hηsub⟩:=hK.exists_cthickening_subset_open hO hKO
    let s:=η/(4*(d:ℝ))
    let t:=s/2
    have hs:0<s:=by unfold s;positivity
    have ht:0<t:=by unfold t;positivity
    have hthick:cthickening (4*(d:ℝ)*s) K⊆O:=by
      have H:4*(d:ℝ)*s=η:=by unfold s;field_simp
      rwa [H]
    let JL:=J∩Ioc 0 t
    let JH:=J∩Ici t
    have hJLc:Convex ℝ JL:=hJc.inter (convex_Ioc _ _)
    have hJHc:Convex ℝ JH:=hJc.inter (convex_Ici _)
    have hJLp:JL⊆Ioi 0:=inter_subset_left.trans hJp
    have hJHp:JH⊆Ioi 0:=inter_subset_left.trans hJp
    have hJLt:JL⊆Ioc 0 t:=inter_subset_right
    have hJHlower:∀r∈JH,t≤r:=fun r hr=>hr.2
    have hSmall(L:PolarGradient univ (generalBand F g JL))(hLn:JL.Nonempty):
        L.mass K≤ENNReal.ofReal (D*(9:ℝ)^d)*G.mass O:=
      measure_small_cover_estimate L.mass G.mass hD.le hs hK hO hthick
        (fun c=>general_actual_local_from_global F hρ hC hGlobal hJLc hLn ht hJLt hg G L c hs (by unfold t;ring_nf;exact le_rfl))
    have hLarge(H:PolarGradient univ (generalBand F g JH))(hHn:JH.Nonempty):H.mass K=0:=by
      obtain ⟨⟨L,hL⟩,M,hM,hb⟩:=generalBand_large_lipschitz F hρ hHn ht hJHlower hg G
      exact actual_lipschitz_nullMass_compact hL hM hb H hK hNull
    have hCoeff:ENNReal.ofReal (D*(9:ℝ)^d)≤ENNReal.ofReal E:=by
      apply ENNReal.ofReal_le_ofReal
      unfold E singularCubeFactor
      change D*(9:ℝ)^d≤4*(d:ℝ)^2*D*(9:ℝ)^d
      have hd1:1≤(d:ℝ):=by exact_mod_cast hd
      have H:1≤4*(d:ℝ)^2:=by nlinarith
      exact (le_mul_of_one_le_left (by positivity:D*(9:ℝ)^d≥0) H).trans_eq (by ring)
    by_cases hLn:JL.Nonempty
    · by_cases hHn:JH.Nonempty
      · obtain ⟨hUL,L,hL⟩:=hGlobal JL hJLc hLn hJLp g hg G
        obtain ⟨hUH,H,hH⟩:=hGlobal JH hJHc hHn hJHp g hg G
        have he:=generalBand_split_ae F hρ (fun r hr=>hJp hr) hLn hHn hg
        let V:=polarGradient_ae_congr U he
        have hMass:=actualBV_max_mass_domination hUL hUH L H V
        have HH:=hMass K
        change U.mass K≤(ENNReal.ofReal (4*(d:ℝ)^2) • (L.mass+H.mass)) K at HH
        rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply,hLarge H hHn,add_zero] at HH
        refine HH.trans ((mul_le_mul_left' (hSmall L hLn) _).trans_eq ?_)
        rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
        congr 2
        unfold E singularCubeFactor D
        ring
      · have hEq:J=JL:=by
          ext r
          constructor
          · intro hr
            refine ⟨hr,hJp hr,?_⟩
            by_contra hn
            exact hHn ⟨r,hr,le_of_lt (lt_of_not_ge hn)⟩
          · exact fun h=>h.1
        let L:PolarGradient univ (generalBand F g JL):=polarGradient_ae_congr U (Eventually.of_forall (fun x=>congrArg (fun J=>generalBand F g J x) hEq))
        exact (hSmall L hLn).trans (mul_le_mul_right' hCoeff _)
    · have hEq:J=JH:=by
        ext r
        constructor
        · intro hr
          refine ⟨hr,?_⟩
          change t≤r
          exact le_of_not_gt (fun hn=>hLn ⟨r,hr,hJp hr,hn.le⟩)
        · exact fun h=>h.1
      have hHn:JH.Nonempty:=hEq ▸ hJn
      let H:PolarGradient univ (generalBand F g JH):=polarGradient_ae_congr U (Eventually.of_forall (fun x=>congrArg (fun J=>generalBand F g J x) hEq))
      have HH:=hLarge H hHn
      change U.mass K=0 at HH
      rw [HH]
      exact zero_le _
  exact hEO

lemma measure_singular_apply_null (μ:Measure (X d))[IsFiniteMeasure μ]
    {A:Set (X d)}(hA:MeasurableSet A)(hNull:volume A=0):
    μ.singularPart volume A=μ A:=by
  have H:=μ.rnDeriv_add_singularPart (volume:Measure (X d))
  have hAC:volume.withDensity (μ.rnDeriv volume) A=0:=
    (withDensity_absolutelyContinuous _ _) hNull
  have HH:=congrArg (fun ν:Measure (X d)=>ν A) H
  change (volume.withDensity (μ.rnDeriv volume)+μ.singularPart volume) A=μ A at HH
  rw [Measure.add_apply,hAC,zero_add] at HH
  exact HH

/-- Source singular measure comparison on all measurable sets, via
actual compact inner regularity on a Lebesgue null carrier. -/
theorem general_actual_singular_from_global (hρ:0≤ρ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget (fun J g=>generalBand F g J) C)
    {J:Set ℝ}(hJc:Convex ℝ J)(hJn:J.Nonempty)(hJp:J⊆Ioi 0)
    {g:X d→ℝ}(hg:Integrable g volume)(G:PolarGradient univ g)(U:PolarGradient univ (generalBand F g J)):
    U.mass.singularPart volume≤ENNReal.ofReal (singularCubeFactor d C) • G.mass.singularPart volume:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure U.mass:=⟨U.finite⟩
  let μ:=U.mass.singularPart volume
  letI:IsFiniteMeasure μ:=isFiniteMeasure_of_le U.mass (Measure.singularPart_le _ _)
  have H:volume ⟂ₘ μ:=(U.mass.mutuallySingular_singularPart volume).symm
  obtain ⟨Z,hZ,hZN,hZμ⟩:=H
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.smul_apply,smul_eq_mul]
  have hEq:μ A=μ (A∩Z):=by
    have hE:(A:Set (X d))=ᵐ[μ](A∩Z:Set (X d)):=by
      have hz:∀ᵐ x ∂μ,x∈Z:=by rw [ae_iff];exact hZμ
      filter_upwards [hz] with x hx
      apply propext
      change x∈A ↔ x∈A∩Z
      simp [hx]
    exact measure_congr hE
  change μ A≤_
  rw [hEq]
  apply le_of_not_gt
  intro hn
  obtain ⟨K,hKAZ,hK,hKm⟩:=(hA.inter hZ).exists_lt_isCompact (μ:=μ) hn
  have hKN:volume K=0:=measure_mono_null (hKAZ.trans inter_subset_right) hZN
  have hUc:=general_actual_compact_null_from_global F hρ hC hGlobal hJc hJn hJp hg G U hK hKN
  rw [←measure_singular_apply_null G.mass hK.measurableSet hKN] at hUc
  have hh:μ K≤U.mass K:=Measure.singularPart_le _ _ _
  exact (not_lt_of_ge (hh.trans (hUc.trans (mul_le_mul_left' (measure_mono (hKAZ.trans inter_subset_left)) _)))) hKm

end
end R17
