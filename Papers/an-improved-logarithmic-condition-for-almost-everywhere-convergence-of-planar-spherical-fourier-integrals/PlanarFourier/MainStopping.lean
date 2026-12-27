import PlanarFourier.Grid

/- Canonical consolidated source component: PlanarFourier.MainStoppingGrid -/

namespace PlanarFourier
open MeasureTheory Set Filter Function R210.Actual
open scoped ENNReal Classical BigOperators
open Function
noncomputable section

/-- Actual first maximum on the half-open integer frequency mesh.
The last endpoint is estimated separately by Plancherel. -/
def winnerSet (g:ActualL2)(J:ℕ)(x:E):Finset ℕ :=
  (Finset.range (2^J)).filter (fun k=>∀ l∈Finset.range (2^J),
      ‖P g (mesh J l) x‖≤‖P g (mesh J k) x‖)
lemma winnerSet_mem_iff (g:ActualL2)(J:ℕ)(x:E)(k:ℕ):
    k∈winnerSet g J x↔k∈Finset.range (2^J)∧
      ∀ l∈Finset.range (2^J),‖P g (mesh J l) x‖≤‖P g (mesh J k) x‖:=by
  simp only [winnerSet,Finset.mem_filter]
lemma winnerSet_nonempty (g:ActualL2)(J:ℕ)(x:E):(winnerSet g J x).Nonempty:=by
  obtain ⟨k,hk,hmax⟩:=Finset.exists_max_image (Finset.range (2^J))
    (fun l=>‖P g (mesh J l) x‖) ⟨0,Finset.mem_range.mpr (by positivity)⟩
  exact ⟨k,(winnerSet_mem_iff g J x k).mpr ⟨hk,hmax⟩⟩
def winner (g:ActualL2)(J:ℕ)(x:E):ℕ :=
  (winnerSet g J x).min' (winnerSet_nonempty g J x)
lemma winner_mem (g:ActualL2)(J:ℕ)(x:E):winner g J x∈winnerSet g J x:=
  Finset.min'_mem _ _
lemma winner_lt (g:ActualL2)(J:ℕ)(x:E):winner g J x<2^J:=
  Finset.mem_range.mp ((winnerSet_mem_iff g J x (winner g J x)).mp (winner_mem g J x)).1
lemma winner_ge (g:ActualL2)(J:ℕ)(x:E){k:ℕ}(hk:k<2^J):
    ‖P g (mesh J k) x‖≤‖P g (mesh J (winner g J x)) x‖:=
  ((winnerSet_mem_iff g J x (winner g J x)).mp (winner_mem g J x)).2 k (Finset.mem_range.mpr hk)
lemma winnerSet_mem_measurable (g:ActualL2)(J k:ℕ):
    MeasurableSet {x:E|k∈winnerSet g J x}:=by
  have h: {x:E|k∈winnerSet g J x} =
      {x:E|k∈Finset.range (2^J)}∩
      ⋂ l:ℕ, {x:E|l∈Finset.range (2^J)→‖P g (mesh J l) x‖≤‖P g (mesh J k) x‖}:=by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,winnerSet_mem_iff]
  rw [h]
  have hConst:MeasurableSet {x:E|k∈Finset.range (2^J)}:=by
    by_cases hk:k∈Finset.range (2^J)
    · simp [hk]
    · simp [hk]
  refine hConst.inter (MeasurableSet.iInter fun l=>?_ )
  by_cases hl:l∈Finset.range (2^J)
  · simp only [hl,true_implies]
    exact measurableSet_le (P_continuous g _).norm.measurable (P_continuous g _).norm.measurable
  · simp [hl]
lemma winner_eq_iff (g:ActualL2)(J k:ℕ)(x:E):
    winner g J x=k ↔ k∈winnerSet g J x∧∀ l<k,l∉winnerSet g J x:=by
  constructor
  · intro h; subst k
    exact ⟨winner_mem g J x,fun l hl hm=>not_lt_of_ge
       (Finset.min'_le _ l hm) hl⟩
  · rintro ⟨hk,hmin⟩
    have hle:winner g J x≤k:=Finset.min'_le _ k hk
    exact le_antisymm hle (le_of_not_gt (fun h=>hmin _ h (winner_mem g J x)))
lemma winner_measurable (g:ActualL2)(J:ℕ):Measurable (winner g J):=by
  apply measurable_to_countable'
  intro k
  change MeasurableSet {x:E|winner g J x=k}
  simp_rw [winner_eq_iff]
  have H:{x:E|k∈winnerSet g J x∧∀l<k,l∉winnerSet g J x}=
      {x:E|k∈winnerSet g J x}∩⋂l:ℕ,{x:E|l<k→l∉winnerSet g J x}:=by ext x;simp
  rw [H]
  apply (winnerSet_mem_measurable g J k).inter
  refine MeasurableSet.iInter fun l=>?_
  by_cases h:l<k
  · rw [show {x:E|l<k→l∉winnerSet g J x}={x:E|l∈winnerSet g J x}ᶜ by
      ext x;simp [h]]
    exact (winnerSet_mem_measurable g J l).compl
  · simp [h]

def meshRank (J j k:ℕ):ℕ := k / 2^(J-j)
lemma meshRank_measurable (J j:ℕ){sel:E→ℕ}(hsel:Measurable sel):
    Measurable (fun x=>meshRank J j (sel x)):=
  (measurable_of_countable (meshRank J j)).comp hsel
lemma meshRank_zero {J k:ℕ}(hk:k<2^J):meshRank J 0 k=0:=by
  simp [meshRank,Nat.div_eq_of_lt hk]
lemma meshRank_self (J k:ℕ):meshRank J J k=k:=by simp [meshRank]
lemma meshRank_lt {J j k:ℕ}(hj:j≤J)(hk:k<2^J):meshRank J j k<2^j:=by
  unfold meshRank
  apply (Nat.div_lt_iff_lt_mul (by positivity:0<(2:ℕ)^(J-j))).mpr
  rwa [←pow_add,Nat.add_sub_of_le hj]
lemma meshRank_child {J j k:ℕ}(hj:0<j)(hJ:j≤J):
    meshRank J j k/2 = meshRank J (j-1) k:=by
  simp only [meshRank,Nat.div_div_eq_div_mul]
  have he:J-j+1=J-(j-1):=by omega
  rw [←pow_succ,he]
lemma meshRank_parity {J j k:ℕ}(hj:0<j)(hJ:j≤J):
    meshRank J j k = 2*meshRank J (j-1) k+(meshRank J j k)%2:=by
  rw [←meshRank_child hj hJ]
  exact (Nat.div_add_mod (meshRank J j k) 2).symm

def rankSet (J j:ℕ)(sel:E→ℕ)(k:ℕ):Set E := {x|meshRank J j (sel x)=k}
lemma rankSet_measurable (J j:ℕ){sel:E→ℕ}(hsel:Measurable sel)(k:ℕ):
    MeasurableSet (rankSet J j sel k):=
  (measurableSet_singleton k).preimage (meshRank_measurable J j hsel)

def heavyLists (J j K:ℕ)(sel:E→ℕ)(q:ℤ×ℤ):Finset ℕ :=
  (meshIndex j).filter (fun k=>ENNReal.ofReal (((K:ℝ)⁻¹)*(gridSide j)^2)
      ≤volume (rankSet J j sel k∩gridSquare j q))
lemma heavyLists_subset (J j K:ℕ)(sel:E→ℕ)(q:ℤ×ℤ):
    heavyLists J j K sel q⊆meshIndex j := Finset.filter_subset _ _
lemma heavyLists_card {J j K:ℕ}(hK:0<K){sel:E→ℕ}(hsel:Measurable sel)(q:ℤ×ℤ):
    (heavyLists J j K sel q).card≤K:=by
  let L:=heavyLists J j K sel q
  let A:ℕ→Set E:=fun k=>rankSet J j sel k∩gridSquare j q
  have hA:∀ k,MeasurableSet (A k):=fun k=>(rankSet_measurable J j hsel k).inter (gridSquare_measurable j q)
  have hD:Pairwise (Disjoint on A):=by
    intro k l hkl
    exact Set.disjoint_left.mpr (fun x hk hl=>hkl (hk.1.symm.trans hl.1))
  have hsum:∑ k∈L,volume (A k)≤volume (gridSquare j q):=by
    rw [←measure_biUnion_finset (fun k _ l _ hkl=>hD hkl) (fun k _=>hA k)]
    exact measure_mono (by intro x hx;obtain ⟨k,hk,hx'⟩:=Set.mem_iUnion₂.mp hx;exact hx'.2)
  have hlow:∑ k∈L,ENNReal.ofReal (((K:ℝ)⁻¹)*(gridSide j)^2) ≤∑ k∈L,volume (A k):=
    Finset.sum_le_sum (fun k hk=>(Finset.mem_filter.mp hk).2)
  have hfin:ENNReal.ofReal ((L.card:ℝ)*(((K:ℝ)⁻¹)*(gridSide j)^2))
       ≤ENNReal.ofReal ((gridSide j)^2):=by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,←nsmul_eq_mul,
      ←Finset.sum_const,←gridSquare_volume]
    exact hlow.trans hsum
  have hreal: (L.card:ℝ)*(((K:ℝ)⁻¹)*(gridSide j)^2)≤ (gridSide j)^2:=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hfin
  have hpos:0<(gridSide j)^2:=sq_pos_of_pos (gridSide_pos j)
  have hK':0<(K:ℝ):=by exact_mod_cast hK
  have hdiv:(L.card:ℝ)/(K:ℝ)≤1:=by
    apply (mul_le_mul_right hpos).mp
    simpa [div_eq_mul_inv,mul_assoc] using hreal
  exact_mod_cast (div_le_one₀ hK').mp hdiv

lemma measurable_countable_predicate {X Y:Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    (f:X→Y)(hf:Measurable f)(p:Y→Prop):
    MeasurableSet {x:X|p (f x)}:=by
  have h:MeasurableSet {y:Y|p y}:=(Set.to_countable _).measurableSet
  exact h.preimage hf

/-- Countable measurable branch selection proved before specializing to the
large Fourier representation, avoiding typeclass reduction on that representation. -/
lemma measurable_nat_branch {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (f:ℕ→X→Y)(b:X→ℕ)(hf:∀ k,Measurable (f k))(hb:Measurable b):
    Measurable (fun x=>f (b x) x):=by
  intro S hS
  have he:(fun x=>f (b x) x) ⁻¹' S =
      ⋃ k:ℕ,{x:X|b x=k}∩(f k) ⁻¹' S:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨b x,rfl,hx⟩
    · rintro ⟨k,hk,hx⟩
      rwa [hk]
  rw [he]
  exact MeasurableSet.iUnion (fun k=>((measurableSet_singleton k).preimage hb).inter
    (hf k hS))

def isHeavy (J j K:ℕ)(sel:E→ℕ)(x:E):Prop :=
  meshRank J j (sel x)∈heavyLists J j K sel (gridLabel j x)
lemma isHeavy_measurable (J j K:ℕ){sel:E→ℕ}(hsel:Measurable sel):
    MeasurableSet {x:E|isHeavy J j K sel x}:=by
  have hF:Measurable (fun x:E=>(gridLabel j x,meshRank J j (sel x))):=
    (gridLabel_measurable j).prodMk (meshRank_measurable J j hsel)
  exact measurable_countable_predicate _ hF
    (fun p:(ℤ×ℤ)×ℕ=>p.2∈heavyLists J j K sel p.1)

def lastHeavy (J K:ℕ)(sel:E→ℕ):ℕ→E→ℕ
  | 0 => fun _=>0
  | j+1 => fun x=>if isHeavy J (j+1) K sel x then j+1 else lastHeavy J K sel j x

lemma lastHeavy_measurable (J K:ℕ){sel:E→ℕ}(hsel:Measurable sel)(j:ℕ):
    Measurable (lastHeavy J K sel j):=by
  induction j with
  | zero => exact measurable_const
  | succ j ih => exact Measurable.ite (isHeavy_measurable J (j+1) K hsel) measurable_const ih
lemma lastHeavy_le (J K:ℕ)(sel:E→ℕ)(j:ℕ)(x:E):lastHeavy J K sel j x≤j:=by
  induction j with
  | zero => rfl
  | succ j ih => simp only [lastHeavy];split <;> omega
lemma lastHeavy_mono (J K:ℕ)(sel:E→ℕ)(x:E):Monotone (fun j=>lastHeavy J K sel j x):=by
  apply monotone_nat_of_le_succ
  intro j
  simp only [lastHeavy]
  split
  · exact (lastHeavy_le J K sel j x).trans (Nat.le_succ j)
  · exact le_rfl
lemma lastHeavy_chosen (J K:ℕ)(sel:E→ℕ)(j:ℕ)(x:E)
    (h:0<lastHeavy J K sel j x):
    isHeavy J (lastHeavy J K sel j x) K sel x:=by
  induction j with
  | zero => simp [lastHeavy] at h
  | succ j ih =>
    by_cases hh:isHeavy J (j+1) K sel x
    · simpa [lastHeavy,hh]
    · simpa [lastHeavy,hh] using ih (by simpa [lastHeavy,hh] using h)
lemma lastHeavy_greater_not (J K:ℕ)(sel:E→ℕ)(j:ℕ)(x:E)
    (hj:1≤j)(hJ:j≤J)(h:lastHeavy J K sel J x<j):
    ¬isHeavy J j K sel x:=by
  intro hh
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j≠0)
  have H:lastHeavy J K sel (t+1) x=t+1:=by simp [lastHeavy,hh]
  have hm:lastHeavy J K sel (t+1) x≤lastHeavy J K sel J x:=lastHeavy_mono J K sel x hJ
  omega

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.MainStoppingBands -/

namespace PlanarFourier
open MeasureTheory Set Filter Function R210.Actual
open scoped ENNReal Classical BigOperators
open Function
noncomputable section

def leftRadius (j:ℕ)(i:ℕ):ℝ := 1+mesh j (2*i)
def rightRadius (j:ℕ)(i:ℕ):ℝ := leftRadius j i+meshStep j
lemma mesh_succ (j k:ℕ):mesh j (k+1)=mesh j k+meshStep j:=by
  simp [mesh];ring
lemma mesh_double {j:ℕ}(hj:0<j)(i:ℕ):mesh j (2*i)=mesh (j-1) i:=by
  have h:j=j-1+1:=by omega
  unfold mesh meshStep
  rw [h,pow_succ]
  have H:(2:ℝ)^(j-1)≠0:=by positivity
  push_cast
  field_simp [H] <;> ring
lemma leftRadius_ge (j i:ℕ):1≤leftRadius j i:=by
  unfold leftRadius mesh
  have h:0≤ ((2*i:ℕ):ℝ)*(meshStep j):=mul_nonneg (Nat.cast_nonneg _) (meshStep_pos j).le
  linarith
lemma rightRadius_le {j i:ℕ}(hj:0<j)(hi:i<2^(j-1)):rightRadius j i≤2:=by
  have hJ:2^j=2*2^(j-1):=by
    conv_lhs=>rw [show j=j-1+1 by omega]
    rw [pow_succ,mul_comm]
  have hi':2*i+1≤2^j:=by omega
  have H:(2*i+1:ℕ)≤2^j:=hi'
  have H':((2*i+1:ℕ):ℝ)≤ (2:ℝ)^j:=by exact_mod_cast H
  have hp:0<(2:ℝ)^j:=by positivity
  unfold rightRadius leftRadius mesh meshStep
  push_cast at H' ⊢
  have hh:(((2:ℝ)*i+1)*((2:ℝ)^j)⁻¹)≤1:=by
    rw [←div_eq_mul_inv,div_le_one₀ hp]
    exact H'
  linarith

def tailSet (J j K:ℕ)(sel:E→ℕ)(i:ℕ):Set E :=
  {x|lastHeavy J K sel J x<j ∧ meshRank J j (sel x)=2*i+1}
lemma tailSet_measurable (J j K:ℕ){sel:E→ℕ}(hsel:Measurable sel)(i:ℕ):
    MeasurableSet (tailSet J j K sel i):=
  (measurableSet_lt (lastHeavy_measurable J K hsel J) measurable_const).inter
    (rankSet_measurable J j hsel (2*i+1))
lemma tailSet_pairwise (J j K:ℕ)(sel:E→ℕ):Pairwise (Disjoint on tailSet J j K sel):=by
  intro i k hne
  refine Set.disjoint_left.mpr (fun x hx hy=>hne ?_)
  have h₁:=hx.2
  have h₂:=hy.2
  omega
lemma tailSet_density {J j K:ℕ}(hj:1≤j)(hJ:j≤J){sel:E→ℕ}
    (hselb:∀x,sel x<2^J)(i:ℕ)(q:ℤ×ℤ):
    volume (tailSet J j K sel i∩gridSquare j q)
      ≤ENNReal.ofReal (((K:ℝ)⁻¹)*(gridSide j)^2):=by
  by_cases he:(tailSet J j K sel i∩gridSquare j q).Nonempty
  · obtain ⟨x,hx,hq⟩:=he
    have hnot:=lastHeavy_greater_not J K sel j x hj hJ hx.1
    have hq':gridLabel j x=q:=(gridSquare_label j q x).mp hq
    have hmem:2*i+1∈meshIndex j:=by
      apply Finset.mem_range.mpr
      have H:=meshRank_lt hJ (hselb x)
      rw [hx.2] at H
      omega
    have hlt: volume (rankSet J j sel (2*i+1)∩gridSquare j q)
          <ENNReal.ofReal (((K:ℝ)⁻¹)*(gridSide j)^2):=by
      unfold isHeavy at hnot
      rw [hq',hx.2] at hnot
      exact lt_of_not_ge (fun h=>hnot (Finset.mem_filter.mpr ⟨hmem,h⟩))
    have hs:tailSet J j K sel i∩gridSquare j q⊆rankSet J j sel (2*i+1)∩gridSquare j q:=
      fun z hz=>⟨hz.1.2,hz.2⟩
    exact (measure_mono hs).trans hlt.le
  · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty];exact bot_le

def tailIncrement (g:ActualL2)(J j K:ℕ)(sel:E→ℕ)(x:E):ℂ :=
  if lastHeavy J K sel J x<j then
    P g (mesh j (meshRank J j (sel x))) x -
    P g (mesh (j-1) (meshRank J (j-1) (sel x))) x else 0

def selectedMesh (g:ActualL2)(J j:ℕ)(sel:E→ℕ)(x:E):ℂ :=
  P g (mesh j (meshRank J j (sel x))) x
lemma selectedMesh_measurable (g:ActualL2)(J j:ℕ){sel:E→ℕ}(hsel:Measurable sel):
    Measurable (selectedMesh g J j sel):=by
  exact measurable_nat_branch (fun k=>P g (mesh j k)) (fun x=>meshRank J j (sel x))
    (fun k=>(P_continuous g (mesh j k)).measurable) (meshRank_measurable J j hsel)
lemma tailIncrement_measurable (g:ActualL2)(J j K:ℕ){sel:E→ℕ}(hsel:Measurable sel):
    Measurable (tailIncrement g J j K sel):=
  Measurable.ite (measurableSet_lt (lastHeavy_measurable J K hsel J) measurable_const)
    ((selectedMesh_measurable g J j hsel).sub (selectedMesh_measurable g J (j-1) hsel)) measurable_const

lemma tailIncrement_eq {J j K:ℕ}(hj:0<j)(hJ:j≤J)(g:ActualL2){sel:E→ℕ}
    (hselb:∀ x,sel x<2^J)(x:E):
    tailIncrement g J j K sel x=
      ∑ i:Fin (2^(j-1)),(tailSet J j K sel i.val).indicator
        (bandInv g (leftRadius j i) (rightRadius j i)) x:=by
  let k:=meshRank J j (sel x)
  let i:=meshRank J (j-1) (sel x)
  have hki:k=2*i+k%2:=meshRank_parity hj hJ
  have hi:i<2^(j-1):=meshRank_lt (by omega) (hselb x)
  have hprev:mesh (j-1) i=mesh j (2*i):=(mesh_double hj i).symm
  have hz:k%2=0∨k%2=1:=by omega
  by_cases h:lastHeavy J K sel J x<j
  · rcases hz with h0|h1
    · have hk:k=2*i:=by omega
      rw [tailIncrement,if_pos h]
      change P g (mesh j k) x-P g (mesh (j-1) i) x=_
      rw [hk,hprev,sub_self]
      symm;apply Finset.sum_eq_zero
      intro l hl
      have hh:x∉tailSet J j K sel l.val:=by intro hh;have H: k=2*l.val+1:=hh.2;omega
      exact indicator_of_not_mem hh _
    · have hk:k=2*i+1:=by omega
      have hmem:x∈tailSet J j K sel i:=⟨h,hk⟩
      rw [Finset.sum_eq_single ⟨i,hi⟩]
      · rw [tailIncrement,if_pos h]
        change P g (mesh j k) x-P g (mesh (j-1) i) x=(tailSet J j K sel i).indicator _ x
        rw [hk,hprev,indicator_of_mem hmem]
        unfold P leftRadius rightRadius
        rw [mesh_succ]
        have hh:1+mesh j (2*i)≤1+mesh j (2*i)+meshStep j:=by linarith [meshStep_pos j]
        have h0:1≤1+mesh j (2*i):=by
          apply le_add_of_nonneg_right
          unfold mesh
          exact mul_nonneg (Nat.cast_nonneg _) (meshStep_pos j).le
        rw [show 1+(mesh j (2*i)+meshStep j)=1+mesh j (2*i)+meshStep j by ring,
          bandInv_split g h0 hh]
        abel
      · intro l _ hl
        have hh:x∉tailSet J j K sel l.val:=by
          intro hh
          have H:k=2*l.val+1:=hh.2
          apply hl;apply Fin.ext
          change l.val=i
          omega
        exact indicator_of_not_mem hh _
      · simp
  · simp only [tailIncrement,if_neg h]
    symm;apply Finset.sum_eq_zero
    intro l hl
    exact indicator_of_not_mem (fun hh=>h hh.1) _

def actualBandInput (g:ActualL2)(j i:ℕ):ActualL2 :=
  T (bandSymbol (leftRadius j i) (rightRadius j i)) (FT.symm g)
lemma actualBandInput_ae (g:ActualL2)(j i:ℕ):
    bandInv g (leftRadius j i) (rightRadius j i)=ᵐ[volume]actualBandInput g j i:=
  bandInv_ae _ _ _
lemma actualBandInput_support (g:ActualL2)(j i:ℕ):
    ∀ᵐ ξ ∂ (volume:Measure E),ξ∉radialBand (leftRadius j i) (rightRadius j i)→
      FT (actualBandInput g j i) ξ=0:=by
  unfold actualBandInput
  rw [T_fourier,FT.apply_symm_apply]
  filter_upwards [frequency_ae (bandSymbol (leftRadius j i) (rightRadius j i)) g] with ξ hx
  intro ho
  rw [hx,bandSymbol_at]
  have h:¬ (leftRadius j i<‖ξ‖∧‖ξ‖≤rightRadius j i):=ho
  simp [h]
lemma oddBands_disjoint (j:ℕ):Pairwise (Disjoint on fun i:ℕ=>radialBand (leftRadius j i) (rightRadius j i)):=by
  intro i k hne
  refine Set.disjoint_left.mpr ?_
  intro ξ hx hy
  by_cases h:i<k
  · have hk:(2*i+1:ℝ)≤ (2*k:ℝ):=by exact_mod_cast (show 2*i+1≤2*k by omega)
    have H:rightRadius j i≤leftRadius j k:=by
      unfold rightRadius leftRadius mesh
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk (meshStep_pos j).le]
    exact not_lt_of_ge (hx.2.trans H) hy.1
  · have hk:(2*k+1:ℝ)≤ (2*i:ℝ):=by exact_mod_cast (show 2*k+1≤2*i by omega)
    have H:rightRadius j k≤leftRadius j i:=by
      unfold rightRadius leftRadius mesh
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk (meshStep_pos j).le]
    exact not_lt_of_ge (hy.2.trans H) hx.1
lemma actualBandInput_sum_energy (g:ActualL2)(j:ℕ):
    ∑ i:Fin (2^(j-1)),energy volume (actualBandInput g j i)≤energy volume g:=by
  simp_rw [energy_l2]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact disjointBand_energy g (fun i:Fin (2^(j-1))=>leftRadius j i)
    (fun i=>rightRadius j i) (fun i k h=>oddBands_disjoint j (fun he=>h (Fin.ext he)))

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.MainStoppingBounds -/

namespace PlanarFourier
open MeasureTheory Set Filter Function R210.Actual
open scoped ENNReal Classical BigOperators
open Function
noncomputable section
set_option maxHeartbeats 3000000

/-- Uniform version preserving a single C from Proposition 3.1. -/
lemma tailIncrement_uniform
    {C:ℝ}(hC:0<C)
    (H:∀ j:ℕ,1≤j→∀δ:ℝ,0<δ→δ≤1→∀ B:Set E,MeasurableSet B→
      (∀q,volume (B∩gridSquare j q)≤ENNReal.ofReal (δ*(gridSide j)^2))→
      ∀U:ActualL2,∀R:ℝ,1≤R→R+meshStep j≤2→
      (∀ᵐ ξ∂ (volume:Measure E),ξ∉radialBand R (R+meshStep j)→FT U ξ=0)→
      (∫⁻x in B,ENNReal.ofReal (‖U x‖^2))≤
        ENNReal.ofReal (C*(1+(j:ℝ))*Real.sqrt δ)*energy volume U)
    {J j K:ℕ}(hj:1≤j)(hJ:j≤J)(hK:0<K)(g:ActualL2){sel:E→ℕ}
    (hsel:Measurable sel)(hselb:∀x,sel x<2^J):
    energy volume (tailIncrement g J j K sel)≤
      ENNReal.ofReal (C*(1+(j:ℝ))*Real.sqrt ((K:ℝ)⁻¹))*energy volume g:=by
  -- Same integral assembly as the preceding lemma, retaining its original C:
  -- use the proof directly on the explicitly fixed local band bound.
  let I:=Fin (2^(j-1))
  let B:I→Set E:=fun i=>tailSet J j K sel i
  let U:I→ActualL2:=fun i=>actualBandInput g j i
  let V:I→E→ℂ:=fun i=>bandInv g (leftRadius j i) (rightRadius j i)
  have hB:∀i,MeasurableSet (B i):=fun i=>tailSet_measurable J j K hsel i
  have hD:Pairwise (Disjoint on B):=fun i k h=>tailSet_pairwise J j K sel (fun e=>h (Fin.ext e))
  have hV:∀i,V i=ᵐ[volume] U i:=fun i=>actualBandInput_ae g j i
  have hp:0<((K:ℝ)⁻¹):=by positivity
  have hp1:((K:ℝ)⁻¹)≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast hK)
  have he:∀x,ENNReal.ofReal (‖tailIncrement g J j K sel x‖^2)=
      ∑ i:I,(B i).indicator (fun y=>ENNReal.ofReal (‖V i y‖^2)) x:=by
    intro x
    rw [tailIncrement_eq (by omega) hJ g hselb x]
    by_cases he:∃i:I,x∈B i
    · obtain ⟨i,hi⟩:=he
      have hn:∀k:I,k≠i→x∉B k:=fun k hk hx=>Set.disjoint_left.mp (hD hk) hx hi
      rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
      · simp [B,V,hi]
      · intro k _ hk;exact indicator_of_not_mem (hn k hk) _
      · simp
      · intro k _ hk;exact indicator_of_not_mem (hn k hk) _
      · simp
    · push_neg at he
      have hh: ∑ i:I,(B i).indicator (V i) x=0:=Finset.sum_eq_zero (fun i _=>indicator_of_not_mem (he i) _)
      have hh':∑ i:I,(B i).indicator (fun y=>ENNReal.ofReal (‖V i y‖^2)) x=0:=
        Finset.sum_eq_zero (fun i _=>indicator_of_not_mem (he i) _)
      change ENNReal.ofReal (‖∑ i:I,(B i).indicator (V i) x‖^2)=_
      rw [hh,hh'];simp
  unfold energy
  simp_rw [he]
  rw [lintegral_finset_sum]
  · simp_rw [lintegral_indicator (hB _)]
    have hlocal (i:I): (∫⁻x in B i,ENNReal.ofReal (‖V i x‖^2))≤
        ENNReal.ofReal (C*(1+(j:ℝ))*Real.sqrt ((K:ℝ)⁻¹))*energy volume (U i):=by
      have hAE:(fun x=>ENNReal.ofReal (‖V i x‖^2))=ᵐ[volume.restrict (B i)]
          (fun x=>ENNReal.ofReal (‖U i x‖^2)):=
        ae_restrict_of_ae ((hV i).fun_comp (fun z:ℂ=>ENNReal.ofReal (‖z‖^2)))
      rw [lintegral_congr_ae hAE]
      exact H j hj _ hp hp1 _ (hB i) (tailSet_density hj hJ hselb i) (U i) (leftRadius j i)
        (leftRadius_ge j i) (rightRadius_le (by omega) i.isLt) (actualBandInput_support g j i)
    refine (Finset.sum_le_sum (fun i _=>hlocal i)).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_left' (actualBandInput_sum_energy g j) _
  · intro i hi
    exact ((bandInv_continuous g _ _).measurable.norm.pow_const 2).ennreal_ofReal.indicator (hB i)

def goodPart (g:ActualL2)(J K:ℕ)(sel:E→ℕ)(x:E):ℂ :=
  selectedMesh g J (lastHeavy J K sel J x) sel x
lemma goodPart_measurable (g:ActualL2)(J K:ℕ){sel:E→ℕ}(hsel:Measurable sel):
    Measurable (goodPart g J K sel):=by
  exact measurable_nat_branch (fun k=>selectedMesh g J k sel) (lastHeavy J K sel J)
    (fun k=>selectedMesh_measurable g J k hsel) (lastHeavy_measurable J K hsel J)
lemma goodPart_point (g:ActualL2)(J K:ℕ){sel:E→ℕ}(hselb:∀x,sel x<2^J)(x:E):
    ENNReal.ofReal (‖goodPart g J K sel x‖^2)≤
      ∑ k∈Finset.range J,localListEnergy g (k+1) (heavyLists J (k+1) K sel) x:=by
  let b:=lastHeavy J K sel J x
  have hb:b≤J:=lastHeavy_le J K sel J x
  by_cases hzero:b=0
  · change ENNReal.ofReal (‖selectedMesh g J b sel x‖^2)≤_
    rw [hzero]
    simp [selectedMesh,meshRank_zero (hselb x),mesh,P_zero]
  · have hpos:0<b:=Nat.pos_of_ne_zero hzero
    have hm:meshRank J b (sel x)∈heavyLists J b K sel (gridLabel b x):=
      lastHeavy_chosen J K sel J x hpos
    have h₁:ENNReal.ofReal (‖goodPart g J K sel x‖^2)≤
         localListEnergy g b (heavyLists J b K sel) x:=by
      change ENNReal.ofReal (‖P g (mesh b (meshRank J b (sel x))) x‖^2)≤_
      unfold localListEnergy
      exact Finset.le_sup (f:=fun k=>ENNReal.ofReal (‖P g (mesh b k) x‖^2)) hm
    have h₂:b-1∈Finset.range J:=Finset.mem_range.mpr (by omega)
    have h₃:b-1+1=b:=by omega
    refine h₁.trans ?_
    calc
      localListEnergy g b (heavyLists J b K sel) x =
          localListEnergy g (b-1+1) (heavyLists J (b-1+1) K sel) x:=by rw [h₃]
      _≤∑ k∈Finset.range J,localListEnergy g (k+1) (heavyLists J (k+1) K sel) x:=
        Finset.single_le_sum (f:=fun k=>localListEnergy g (k+1) (heavyLists J (k+1) K sel) x)
          (fun _ _=>zero_le _) h₂
lemma goodPart_bound {σ A:ℝ}(hσ:0<σ)(hA:0<A)
    (H:∀ j K:ℕ,1≤j→1≤K→∀g:ActualL2,AnnularInput g→∀L:(ℤ×ℤ)→Finset ℕ,
      (∀q,L q⊆meshIndex j∧ (L q).card≤K)→
      (∫⁻x,localListEnergy g j L x)≤ENNReal.ofReal (A^2*(K:ℝ)^(2*σ))*energy volume g)
    (g:ActualL2)(hg:AnnularInput g){J K:ℕ}(hK:0<K){sel:E→ℕ}
    (hsel:Measurable sel)(hselb:∀x,sel x<2^J):
    energy volume (goodPart g J K sel)≤
      (J:ℝ≥0∞)*(ENNReal.ofReal (A^2*(K:ℝ)^(2*σ))*energy volume g):=by
  unfold energy
  refine (lintegral_mono (goodPart_point g J K hselb)).trans ?_
  rw [lintegral_finset_sum _ (fun k _=>localListEnergy_measurable g _ _)]
  have HH (k:ℕ): (∫⁻x,localListEnergy g (k+1) (heavyLists J (k+1) K sel) x)≤
      ENNReal.ofReal (A^2*(K:ℝ)^(2*σ))*energy volume g:=
    H (k+1) K (by omega) hK g hg _ (fun q=>⟨heavyLists_subset J _ K sel q,heavyLists_card hK hsel q⟩)
  exact (Finset.sum_le_sum (fun k _=>HH k)).trans_eq (by simp [nsmul_eq_mul,energy])
end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.MainStopping -/

namespace PlanarFourier
open MeasureTheory Set Filter Function R210.Actual
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000

lemma telescope_after (F:ℕ→ℂ)(J b:ℕ)(hb:b≤J):
    F J=F b+∑k∈Finset.range J,if b<k+1 then F (k+1)-F k else 0:=by
  induction J generalizing b with
  | zero =>
    have h:b=0:=by omega
    subst b
    simp
  | succ J ih =>
    by_cases h:b=J+1
    · subst b
      have H:∑k∈Finset.range (J+1),ite (J+1<k+1) (F (k+1)-F k) 0=0:=by
        apply Finset.sum_eq_zero
        intro k hk
        exact if_neg (by have :=Finset.mem_range.mp hk;omega)
      rw [H,add_zero]
    · have hb':b≤J:=by omega
      rw [Finset.sum_range_succ,if_pos (by omega:b<J+1)]
      calc
        F (J+1)=F J+(F (J+1)-F J):=by abel
        _=F b+(∑k∈Finset.range J,if b<k+1 then F (k+1)-F k else 0)+(F (J+1)-F J):=by rw [←ih b hb']
        _=_:=by abel

lemma stopped_telescoping (g:ActualL2)(J K:ℕ)(sel:E→ℕ)(x:E):
    selectedMesh g J J sel x=goodPart g J K sel x+
      ∑ k∈Finset.range J,tailIncrement g J (k+1) K sel x:=by
  have H:=telescope_after (fun j=>selectedMesh g J j sel x) J (lastHeavy J K sel J x)
    (lastHeavy_le J K sel J x)
  simpa [goodPart,tailIncrement,selectedMesh] using H

lemma norm_sq_add_le (z w:ℂ):‖z+w‖^2≤2*‖z‖^2+2*‖w‖^2:=by
  have h:=norm_add_le z w
  have H:‖z+w‖^2≤ (‖z‖+‖w‖)^2:=pow_le_pow_left₀ (norm_nonneg _) h _
  nlinarith [sq_nonneg (‖z‖-‖w‖)]
lemma sum_norm_sq_le {ι:Type*}(s:Finset ι)(f:ι→ℂ):
    ‖∑ i∈s,f i‖^2≤ (s.card:ℝ)*(∑i∈s,‖f i‖^2):=by
  have h:=norm_sum_le s f
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq s (fun i=>‖f i‖) (fun _=>1:ι→ℝ)
lemma finalMesh (J:ℕ):mesh J (2^J)=1:=by
  unfold mesh meshStep;push_cast;exact mul_inv_cancel₀ (by positivity)
lemma selected_winner_point (g:ActualL2)(J K:ℕ)(x:E):
    globalMeshEnergy g J x≤
      ENNReal.ofReal (‖P g 1 x‖^2)+ENNReal.ofReal (‖selectedMesh g J J (winner g J) x‖^2):=by
  unfold globalMeshEnergy
  apply Finset.sup_le
  intro k hk
  have hk':k≤2^J:=by exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases he:k=2^J
  · subst k;rw [finalMesh];exact le_self_add
  · have hlt:k<2^J:=lt_of_le_of_ne hk' he
    have h:=winner_ge g J x hlt
    apply le_trans ?_ le_add_self
    apply ENNReal.ofReal_le_ofReal
    rw [selectedMesh,meshRank_self]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
lemma stopped_square_point (g:ActualL2)(J K:ℕ)(sel:E→ℕ)(x:E):
    ENNReal.ofReal (‖selectedMesh g J J sel x‖^2)≤
      2*ENNReal.ofReal (‖goodPart g J K sel x‖^2)+
      (2*(J:ℝ≥0∞))*(∑ k∈Finset.range J,ENNReal.ofReal (‖tailIncrement g J (k+1) K sel x‖^2)):=by
  rw [stopped_telescoping]
  have H:=norm_sq_add_le (goodPart g J K sel x) (∑k∈Finset.range J,tailIncrement g J (k+1) K sel x)
  have H':‖∑k∈Finset.range J,tailIncrement g J (k+1) K sel x‖^2≤
      (J:ℝ)*(∑k∈Finset.range J,‖tailIncrement g J (k+1) K sel x‖^2):=by
    simpa using sum_norm_sq_le (Finset.range J) (fun k=>tailIncrement g J (k+1) K sel x)
  have H'':‖goodPart g J K sel x+∑k∈Finset.range J,tailIncrement g J (k+1) K sel x‖^2≤
      2*‖goodPart g J K sel x‖^2+
      (2*(J:ℝ))*(∑k∈Finset.range J,‖tailIncrement g J (k+1) K sel x‖^2):=by linarith
  refine (ENNReal.ofReal_le_ofReal H'').trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),ENNReal.ofReal_natCast]
  norm_num
lemma stopped_energy (g:ActualL2)(J K:ℕ)(sel:E→ℕ)(hsel:Measurable sel):
    energy volume (selectedMesh g J J sel)≤
      2*energy volume (goodPart g J K sel)+
      (2*(J:ℝ≥0∞))*(∑ k∈Finset.range J,energy volume (tailIncrement g J (k+1) K sel)):=by
  unfold energy
  refine (lintegral_mono (stopped_square_point g J K sel)).trans_eq ?_
  have hG:Measurable (fun x=>ENNReal.ofReal (‖goodPart g J K sel x‖^2)):=
    ((goodPart_measurable g J K hsel).norm.pow_const 2).ennreal_ofReal
  have hT:∀k,Measurable (fun x=>ENNReal.ofReal (‖tailIncrement g J (k+1) K sel x‖^2)):=
    fun k=>((tailIncrement_measurable g J (k+1) K hsel).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_add_left (hG.const_mul _),lintegral_const_mul _ hG,
    lintegral_const_mul _ (Finset.measurable_sum _ (fun k _=>hT k)),
    lintegral_finset_sum _ (fun k _=>hT k)]
lemma meshEndpoint_energy (g:ActualL2):energy volume (P g 1)≤energy volume g:=by
  unfold P
  rw [show (1:ℝ)+1=2 by norm_num,bandInv_energy_ennreal]
  unfold energy
  simpa only [setLIntegral_univ] using
    (lintegral_mono_set (μ:=(volume:Measure E)) (f:=fun ξ:E=>ENNReal.ofReal (‖g ξ‖^2))
      (Set.subset_univ (radialBand 1 2)))
lemma wholeMesh_bound_from_stopping (g:ActualL2)(J K:ℕ):
    (∫⁻x,globalMeshEnergy g J x)≤energy volume g+
      (2*energy volume (goodPart g J K (winner g J))+
      (2*(J:ℝ≥0∞))*(∑ k∈Finset.range J,energy volume (tailIncrement g J (k+1) K (winner g J)))):=by
  have hEnd:Measurable (fun x=>ENNReal.ofReal (‖P g 1 x‖^2)):=
    ((P_continuous g 1).measurable.norm.pow_const 2).ennreal_ofReal
  refine (lintegral_mono (selected_winner_point g J K)).trans ?_
  rw [lintegral_add_left hEnd]
  exact add_le_add (meshEndpoint_energy g) (stopped_energy g J K _ (winner_measurable g J))

/-- Exact polynomial choice of the heavy list cap: K=(J+1)^6,
so δ=1/K and the sparse-energy loss √δ cancels J³. -/
def stoppingK (J:ℕ):ℕ := (1+J)^6
lemma stoppingK_pos (J:ℕ):0<stoppingK J:=by unfold stoppingK;positivity
lemma stoppingK_cast (J:ℕ):(stoppingK J:ℝ)=(1+(J:ℝ))^6:=by
  unfold stoppingK;push_cast;ring
lemma stoppingK_sqrt (J:ℕ):Real.sqrt ((stoppingK J:ℝ)⁻¹)=((1+(J:ℝ))^3)⁻¹:=by
  rw [stoppingK_cast,Real.sqrt_inv]
  rw [show (1+(J:ℝ))^6=((1+(J:ℝ))^3)^2 by ring,Real.sqrt_sq (by positivity)]
lemma stoppingK_power (J:ℕ)(ε:ℝ):
    (stoppingK J:ℝ)^(2*(ε/6))=(1+(J:ℝ))^(2*ε):=by
  rw [stoppingK_cast,←Real.rpow_natCast,←Real.rpow_mul (by positivity:(0:ℝ)≤1+(J:ℝ))]
  congr 1;norm_num;ring

/-- Main stopping theorem conditional ONLY on the two exact intermediate
numbered statements. Their separate proofs must be imported and discharged
before presenting the final result as unconditional. -/
theorem manuscriptThm11_of_props (h21:ManuscriptProp21)(h31:ManuscriptProp31):ManuscriptThm11:=by
  intro ε hε
  obtain ⟨A,hA,HA⟩:=h21 (ε/6) (by positivity)
  obtain ⟨C,hC,HC⟩:=h31
  let M:=Real.sqrt (1+2*A^2+2*C)
  have hM:0<M:=by unfold M;positivity
  refine ⟨M,hM,fun J hJ g hg=>?_⟩
  let K:=stoppingK J
  let sel:=winner g J
  have hK:0<K:=stoppingK_pos J
  have hsel:Measurable sel:=winner_measurable _ _
  have hselb:∀x,sel x<2^J:=winner_lt g J
  have hG:=goodPart_bound (by positivity:0<ε/6) hA HA g hg hK hsel hselb
  have hT (k:ℕ)(hk:k∈Finset.range J):energy volume (tailIncrement g J (k+1) K sel)≤
      ENNReal.ofReal (C*(1+(J:ℝ))*Real.sqrt ((K:ℝ)⁻¹))*energy volume g:=by
    have hkJ:k+1≤J:=by have :=Finset.mem_range.mp hk;omega
    refine (tailIncrement_uniform hC HC (by omega) hkJ hK g hsel hselb).trans ?_
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    have HK:(k:ℝ)+1≤ (J:ℝ):=by exact_mod_cast hkJ
    gcongr <;> linarith
  refine (wholeMesh_bound_from_stopping g J K).trans ?_
  have hsum:∑k∈Finset.range J,energy volume (tailIncrement g J (k+1) K sel)≤
      (J:ℝ≥0∞)*(ENNReal.ofReal (C*(1+(J:ℝ))*Real.sqrt ((K:ℝ)⁻¹))*energy volume g):=
    (Finset.sum_le_sum hT).trans_eq (by simp [nsmul_eq_mul])
  refine (add_le_add_left (add_le_add (mul_le_mul_left' hG 2)
     (mul_le_mul_left' hsum _)) _).trans ?_
  rw [←add_assoc]
  change (energy volume g +
      (2*((J:ℝ≥0∞)*(ENNReal.ofReal (A^2*(K:ℝ)^(2*(ε/6)))*energy volume g)))+
      (2*(J:ℝ≥0∞))*((J:ℝ≥0∞)*(ENNReal.ofReal (C*(1+(J:ℝ))*Real.sqrt ((K:ℝ)⁻¹))*energy volume g)))≤_
  -- Put the common finite energy factor on the right.
  let G:=energy volume g
  have he:(G+
      (2*((J:ℝ≥0∞)*(ENNReal.ofReal (A^2*(K:ℝ)^(2*(ε/6)))*G)))+
      (2*(J:ℝ≥0∞))*((J:ℝ≥0∞)*(ENNReal.ofReal (C*(1+(J:ℝ))*Real.sqrt ((K:ℝ)⁻¹))*G)))=
      (1+2*(J:ℝ≥0∞)*ENNReal.ofReal (A^2*(K:ℝ)^(2*(ε/6)))+
        2*(J:ℝ≥0∞)*(J:ℝ≥0∞)*ENNReal.ofReal (C*(1+(J:ℝ))*Real.sqrt ((K:ℝ)⁻¹)))*G:=by ring
  rw [he]
  apply mul_le_mul_right'
  rw [show (1:ℝ≥0∞)=ENNReal.ofReal 1 by norm_num,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,
    ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show K=stoppingK J from rfl,stoppingK_power,stoppingK_sqrt]
  have hM2:M^2=1+2*A^2+2*C:=Real.sq_sqrt (by positivity)
  rw [hM2]
  let X:ℝ:=1+(J:ℝ)
  have hX:1≤X:=by unfold X;exact le_add_of_nonneg_right (Nat.cast_nonneg J)
  have hXp:0<X:=by linarith
  have hpow:1≤X^(1+2*ε):=Real.one_le_rpow hX (by positivity)
  have hpoweq:X^(1+2*ε)=X*X^(2*ε):=by rw [Real.rpow_add hXp,Real.rpow_one]
  have hJX:(J:ℝ)≤X:=by unfold X;linarith
  have hgood:2*(J:ℝ)*(A^2*X^(2*ε))≤2*A^2*X^(1+2*ε):=by
    rw [hpoweq]
    nlinarith [mul_le_mul_of_nonneg_right hJX (show 0≤2*A^2*X^(2*ε) by positivity)]
  have htail:2*(J:ℝ)*(J:ℝ)*(C*X*(X^3)⁻¹)≤2*C:=by
    have hx2:(J:ℝ)^2≤X^2:=pow_le_pow_left₀ (by positivity) hJX _
    calc
      _=(2*C*(J:ℝ)^2*X)/(X^3):=by simp only [div_eq_mul_inv];ring
      _≤2*C:=by
        apply (div_le_iff₀ (pow_pos hXp _)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hx2 (show 0≤2*C*X by positivity)]
  have hTail' : 2*C≤2*C*X^(1+2*ε):=by nlinarith [mul_le_mul_of_nonneg_left hpow (show 0≤2*C by positivity)]
  change 1+2*(J:ℝ)*(A^2*X^(2*ε))+2*(J:ℝ)*(J:ℝ)*(C*X*(X^3)⁻¹)≤_
  nlinarith

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.winnerSet_mem_iff
#print axioms PlanarFourier.winnerSet_nonempty
#print axioms PlanarFourier.winner_mem
#print axioms PlanarFourier.winner_lt
#print axioms PlanarFourier.winner_ge
#print axioms PlanarFourier.winnerSet_mem_measurable
#print axioms PlanarFourier.winner_eq_iff
#print axioms PlanarFourier.winner_measurable
#print axioms PlanarFourier.meshRank_measurable
#print axioms PlanarFourier.meshRank_zero
#print axioms PlanarFourier.meshRank_self
#print axioms PlanarFourier.meshRank_lt
#print axioms PlanarFourier.meshRank_child
#print axioms PlanarFourier.meshRank_parity
#print axioms PlanarFourier.rankSet_measurable
#print axioms PlanarFourier.heavyLists_subset
#print axioms PlanarFourier.heavyLists_card
#print axioms PlanarFourier.measurable_countable_predicate
#print axioms PlanarFourier.measurable_nat_branch
#print axioms PlanarFourier.isHeavy_measurable
#print axioms PlanarFourier.lastHeavy_measurable
#print axioms PlanarFourier.lastHeavy_le
#print axioms PlanarFourier.lastHeavy_mono
#print axioms PlanarFourier.lastHeavy_chosen
#print axioms PlanarFourier.lastHeavy_greater_not
#print axioms PlanarFourier.mesh_succ
#print axioms PlanarFourier.mesh_double
#print axioms PlanarFourier.leftRadius_ge
#print axioms PlanarFourier.rightRadius_le
#print axioms PlanarFourier.tailSet_measurable
#print axioms PlanarFourier.tailSet_pairwise
#print axioms PlanarFourier.tailSet_density
#print axioms PlanarFourier.selectedMesh_measurable
#print axioms PlanarFourier.tailIncrement_measurable
#print axioms PlanarFourier.tailIncrement_eq
#print axioms PlanarFourier.actualBandInput_ae
#print axioms PlanarFourier.actualBandInput_support
#print axioms PlanarFourier.oddBands_disjoint
#print axioms PlanarFourier.actualBandInput_sum_energy
#print axioms PlanarFourier.tailIncrement_uniform
#print axioms PlanarFourier.goodPart_measurable
#print axioms PlanarFourier.goodPart_point
#print axioms PlanarFourier.goodPart_bound
#print axioms PlanarFourier.telescope_after
#print axioms PlanarFourier.stopped_telescoping
#print axioms PlanarFourier.norm_sq_add_le
#print axioms PlanarFourier.sum_norm_sq_le
#print axioms PlanarFourier.finalMesh
#print axioms PlanarFourier.selected_winner_point
#print axioms PlanarFourier.stopped_square_point
#print axioms PlanarFourier.stopped_energy
#print axioms PlanarFourier.meshEndpoint_energy
#print axioms PlanarFourier.wholeMesh_bound_from_stopping
#print axioms PlanarFourier.stoppingK_pos
#print axioms PlanarFourier.stoppingK_cast
#print axioms PlanarFourier.stoppingK_sqrt
#print axioms PlanarFourier.stoppingK_power
#print axioms PlanarFourier.manuscriptThm11_of_props
