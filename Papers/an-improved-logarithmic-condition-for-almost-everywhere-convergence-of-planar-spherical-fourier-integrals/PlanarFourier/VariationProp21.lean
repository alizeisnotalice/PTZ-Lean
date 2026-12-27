import PlanarFourier.VariationBlockPairing
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Data.Nat.Log

set_option maxHeartbeats 2000000

/- Exact recovered source body: PlanarFourier.VariationLocalSelector -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section

lemma path_comp_measurable (V:ℕ→E→ℂ)(hV:∀n,Measurable (V n))(n:E→ℕ)(hn:Measurable n):
    Measurable (fun x=>V (n x) x):=by
  intro A hA
  have he:(fun x=>V (n x) x) ⁻¹' A=⋃ k:ℕ,(n ⁻¹' {k})∩(V k ⁻¹' A):=by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨n x,rfl,hx⟩
    · rintro ⟨k,hk,hx⟩
      rw [hk]
      exact hx
  rw [he]
  exact MeasurableSet.iUnion (fun k=>(hn (measurableSet_singleton k)).inter (hV k hA))

def pathValue (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ)→Finset ℕ)(n:ℕ)(x:E):ℂ:=
  P g (mesh j (localRadiusIndex (L (gridLabel j x)) n)) x

lemma pathValue_measurable (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ)→Finset ℕ)(n:ℕ):
    Measurable (pathValue g j L n):=by
  have hIndex:Measurable (fun x:E=>localRadiusIndex (L (gridLabel j x)) n):=
    (measurable_of_countable (f:=fun q:ℤ×ℤ=>localRadiusIndex (L q) n)).comp (gridLabel_measurable j)
  unfold pathValue
  exact path_comp_measurable _ (fun k=>(P_continuous g (mesh j k)).measurable) _ hIndex

def pickIndex (V:ℕ→E→ℂ):ℕ→E→ℕ
  | 0=>fun _=>0
  | n+1=>fun x=>if ‖V (n+1) x‖>‖V (pickIndex V n x) x‖ then n+1 else pickIndex V n x

lemma pickIndex_le (V:ℕ→E→ℂ)(n:ℕ)(x:E):pickIndex V n x≤n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [pickIndex];split_ifs<;>omega

lemma pickIndex_max (V:ℕ→E→ℂ)(n:ℕ)(x:E)(m:ℕ)(hm:m≤n):
    ‖V m x‖≤‖V (pickIndex V n x) x‖:=by
  induction n with
  | zero=>
    have he:m=0:=by omega
    subst m
    simp [pickIndex]
  | succ n ih=>
    by_cases he:m=n+1
    · subst m
      simp only [pickIndex]
      split_ifs with h
      · rfl
      · exact le_of_not_gt h
    · have h:=ih (by omega)
      simp only [pickIndex]
      split_ifs with he
      · exact h.trans he.le
      · exact h

lemma pickIndex_measurable (V:ℕ→E→ℂ)(hV:∀n,Measurable (V n))(n:ℕ):
    Measurable (pickIndex V n):=by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    unfold pickIndex
    exact Measurable.ite (measurableSet_lt (path_comp_measurable V hV _ ih).norm (hV _).norm) measurable_const ih

def selectedIndex (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ)→Finset ℕ)(K:ℕ):E→ℕ:=
  pickIndex (pathValue g j L) K
def selectedValue (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ)→Finset ℕ)(K:ℕ)(x:E):ℂ:=
  pathValue g j L (selectedIndex g j L K x) x

lemma selectedIndex_measurable (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ)→Finset ℕ)(K:ℕ):
    Measurable (selectedIndex g j L K):=pickIndex_measurable _ (pathValue_measurable g j L) _
lemma selectedValue_measurable (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ)→Finset ℕ)(K:ℕ):
    Measurable (selectedValue g j L K):=path_comp_measurable _ (pathValue_measurable g j L) _ (selectedIndex_measurable g j L K)

lemma path_norm_sq_le_list (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ)→Finset ℕ)(n:ℕ)(x:E):
    ENNReal.ofReal (‖pathValue g j L n x‖^2)≤localListEnergy g j L x:=by
  let A:=L (gridLabel j x)
  by_cases hA:A.Nonempty
  · by_cases hn:n=0
    · subst n
      simp [pathValue,localRadiusIndex_zero,mesh,P_zero]
    · exact Finset.le_sup (f:=fun k=>ENNReal.ofReal (‖P g (mesh j k) x‖^2)) (localRadiusIndex_mem A hn hA)
  · have h: A=∅:=not_nonempty_iff_eq_empty.mp hA
    have hz:localRadiusIndex A n=0:=by simp [localRadiusIndex,h]
    unfold pathValue
    change ENNReal.ofReal (‖P g (mesh j (localRadiusIndex A n)) x‖^2)≤_
    simp [hz,mesh,P_zero]

theorem selectedValue_square_eq (g:ActualL2)(j K:ℕ)(L:(ℤ×ℤ)→Finset ℕ)
    (hL:∀q,(L q).card≤K)(x:E):
    ENNReal.ofReal (‖selectedValue g j L K x‖^2)=localListEnergy g j L x:=by
  apply le_antisymm
  · exact path_norm_sq_le_list g j L _ x
  · apply Finset.sup_le
    intro k hk
    obtain ⟨n,hn,hcard,he⟩:=localRadiusIndex_surj (L (gridLabel j x)) hk
    have h:=pickIndex_max (pathValue g j L) K x n (hcard.trans (hL _))
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [selectedValue,selectedIndex,pathValue,he] using h) 2)

lemma selectedValue_memLp (g:ActualL2)(j K:ℕ)(L:(ℤ×ℤ)→Finset ℕ)
    (hL:∀q,L q⊆meshIndex j):MemLp (selectedValue g j L K) 2 volume:=by
  let F(k:ℕ)(x:E):ℝ:=‖P g (mesh j k) x‖
  have hF(k:ℕ):MemLp (F k) 2 volume:=
    ((Lp.memLp (Pvector g (mesh j k))).ae_eq (Pvector_ae g _)).norm
  have hsum:MemLp (fun x:E=>∑ k∈meshIndex j,F k x) 2 volume:=by
    exact memLp_finset_sum _ (fun k _=>hF k)
  apply hsum.mono' (selectedValue_measurable g j L K).aestronglyMeasurable
  filter_upwards with x
  let n:=selectedIndex g j L K x
  let k:=localRadiusIndex (L (gridLabel j x)) n
  have hk:k∈meshIndex j:=localRadiusIndex_mesh (hL _) n
  have h:=Finset.single_le_sum (f:=fun k=>F k x) (fun i _=>norm_nonneg _) hk
  have hs:0≤∑k∈meshIndex j,F k x:=sum_nonneg (fun i _=>norm_nonneg _)
  simpa [selectedValue,pathValue,F,n,k,Real.norm_eq_abs,abs_of_nonneg hs] using h

/-- At each grid point an actual maximizing list value, not an artificial
independent finite vector. The selector remains in the original mesh. -/
def selectedVector (g:ActualL2)(j K:ℕ)(L:(ℤ×ℤ)→Finset ℕ)
    (hL:∀q,L q⊆meshIndex j):ActualL2:=(selectedValue_memLp g j K L hL).toLp _

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationWeightedCS -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Real Complex
open scoped Classical ENNReal BigOperators RealInnerProductSpace
noncomputable section

def weightedEnergy (w:E→ℝ)(u:ActualL2):ℝ≥0∞:=∫⁻ x,ENNReal.ofReal (w x*‖u x‖^2)

lemma positive_sqrt_inv_cancel {w:ℝ}(hw:0<w):
    Real.sqrt (w⁻¹)*Real.sqrt w=1:=by
  rw [←Real.sqrt_mul (inv_nonneg.mpr hw.le),inv_mul_cancel₀ hw.ne',Real.sqrt_one]

lemma weighted_inner_CS (w:E→ℝ)(hw:Measurable w)(hpos:∀x,0<w x)(u v:ActualL2):
    ENNReal.ofReal ‖inner ℂ v u‖≤
      (weightedEnergy (fun x=>(w x)⁻¹) u)^(1/2:ℝ)*(weightedEnergy w v)^(1/2:ℝ):=by
  let A(x:E):ℝ≥0∞:=ENNReal.ofReal (Real.sqrt ((w x)⁻¹)*‖u x‖)
  let B(x:E):ℝ≥0∞:=ENNReal.ofReal (Real.sqrt (w x)*‖v x‖)
  have hA:AEMeasurable A volume:=((hw.inv.sqrt.aemeasurable.mul (Lp.aestronglyMeasurable u).norm.aemeasurable)).ennreal_ofReal
  have hB:AEMeasurable B volume:=((hw.sqrt.aemeasurable.mul (Lp.aestronglyMeasurable v).norm.aemeasurable)).ennreal_ofReal
  have hAB(x:E):A x*B x=ENNReal.ofReal (‖v x‖*‖u x‖):=by
    unfold A B
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      _=Real.sqrt ((w x)⁻¹)*Real.sqrt (w x)*(‖v x‖*‖u x‖):=by ring
      _=_:=by rw [positive_sqrt_inv_cancel (hpos x),one_mul]
  have h2A(x:E):A x^(2:ℝ)=ENNReal.ofReal ((w x)⁻¹*‖u x‖^2):=by
    unfold A
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (inv_nonneg.mpr (hpos x).le)]
  have h2B(x:E):B x^(2:ℝ)=ENNReal.ofReal (w x*‖v x‖^2):=by
    unfold B
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (hpos x).le]
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume:Measure E)
      (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff]) hA hB
  calc
    _≤∫⁻ x,ENNReal.ofReal ‖inner ℂ (v x) (u x)‖:=by
      rw [MeasureTheory.L2.inner_def]
      simpa only [ofReal_norm_eq_enorm] using (enorm_integral_le_lintegral_enorm (μ:=volume) (fun x:E=>inner ℂ (v x) (u x)))
    _≤∫⁻ x,A x*B x:=by
      apply lintegral_mono
      intro x
      dsimp only
      rw [hAB]
      exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _≤_:=by
      simpa only [Pi.mul_apply,h2A,h2B,weightedEnergy] using H

/-- Cauchy–Schwarz across the actual finite families and the physical
integral with paired reciprocal weights. No finite-dimensional surrogate
for the L² functions occurs here. -/
theorem finite_weighted_inner_CS {ι:Type*}(s:Finset ι)(u v:ι→ActualL2)(w:ι→E→ℝ)
    (hw:∀i∈s,Measurable (w i))(hpos:∀i∈s,∀x,0<w i x):
    ENNReal.ofReal ‖∑i∈s,inner ℂ (v i) (u i)‖≤
      (∑i∈s,weightedEnergy (fun x=>(w i x)⁻¹) (u i))^(1/2:ℝ)*
        (∑i∈s,weightedEnergy (w i) (v i))^(1/2:ℝ):=by
  let A(i:ι):ℝ≥0∞:=(weightedEnergy (fun x=>(w i x)⁻¹) (u i))^(1/2:ℝ)
  let B(i:ι):ℝ≥0∞:=(weightedEnergy (w i) (v i))^(1/2:ℝ)
  have hA(i:ι):A i^(2:ℝ)=weightedEnergy (fun x=>(w i x)⁻¹) (u i):=by
    unfold A
    rw [←ENNReal.rpow_mul]
    norm_num
  have hB(i:ι):B i^(2:ℝ)=weightedEnergy (w i) (v i):=by
    unfold B
    rw [←ENNReal.rpow_mul]
    norm_num
  calc
    _≤∑i∈s,ENNReal.ofReal ‖inner ℂ (v i) (u i)‖:=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _≤∑i∈s,A i*B i:=sum_le_sum (fun i hi=>weighted_inner_CS (w i) (hw i hi) (hpos i hi) (u i) (v i))
    _≤_:=by
      have H:=ENNReal.inner_le_Lp_mul_Lq (s:=s) (f:=A) (g:=B)
        (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
      simpa only [hA,hB] using H

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationFirstFactor -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section

lemma weighted_fun_meas (w:E→ℝ)(hw:Measurable w)(v:ActualL2):
    AEMeasurable (fun x=>ENNReal.ofReal (w x*‖v x‖^2)) volume:=
  (hw.aemeasurable.mul ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2)).ennreal_ofReal

lemma sector_weighted_blocks {j K:ℕ}{r:ℝ}(hr:2<r)(hK:1≤K)
    (U:Finset (ℤ×ℤ))(L:(ℤ×ℤ)→Finset ℕ)
    (hL:∀q,L q⊆meshIndex j∧(L q).card≤K)
    (g:ActualL2)(ℓ B:ℕ)(C:ℝ≥0∞)
    (hC:∀x:E,∑' q:ℤ×ℤ,ENNReal.ofReal ((gridWeight j q x)⁻¹)≤C):
    ∑q∈U,∑b∈range B,weightedEnergy (fun x=>(gridWeight j q x)⁻¹) (actualBlockVector j (L q) g ℓ b)
      ≤C*ENNReal.ofReal ((K:ℝ)^(1-2/r))*
        (∫⁻x,finiteVariation0Sq (meshValues j) r (fun u=>P g u x)):=by
  let W(q:ℤ×ℤ)(x:E):ℝ≥0∞:=ENNReal.ofReal ((gridWeight j q x)⁻¹)
  let V(x:E):ℝ≥0∞:=finiteVariation0Sq (meshValues j) r (fun u=>P g u x)
  let F(q:ℤ×ℤ)(b:ℕ):ActualL2:=actualBlockVector j (L q) g ℓ b
  have hV:AEMeasurable V volume:=by
    unfold V
    exact (finiteVariation0Sq_measurable (meshValues j) r (P g) (fun u=> (P_continuous g u).measurable)).aemeasurable
  have hMeas(q:ℤ×ℤ)(b:ℕ):
      AEMeasurable (fun x:E=>ENNReal.ofReal ((gridWeight j q x)⁻¹*‖F q b x‖^2)) volume:=
    weighted_fun_meas _ (gridWeight_measurable j q).inv _
  have hAE:∀ᵐ x∂(volume:Measure E),∀q:ℤ×ℤ,∀b:ℕ,
      F q b x=R210.blockInc (fun n=>P g (mesh j (localRadiusIndex (L q) n)) x) ℓ b:=
    ae_all_iff.mpr (fun q=>ae_all_iff.mpr (fun b=>actualBlockVector_ae j (L q) g ℓ b))
  calc
    _=∫⁻x,∑q∈U,∑b∈range B,ENNReal.ofReal ((gridWeight j q x)⁻¹*‖F q b x‖^2):=by
      change (∑q∈U,∑b∈range B,∫⁻x,ENNReal.ofReal ((gridWeight j q x)⁻¹*‖F q b x‖^2))=_
      have hInner(q:ℤ×ℤ):(∑b∈range B,∫⁻x,ENNReal.ofReal ((gridWeight j q x)⁻¹*‖F q b x‖^2))=
          ∫⁻x,∑b∈range B,ENNReal.ofReal ((gridWeight j q x)⁻¹*‖F q b x‖^2):=
        (lintegral_finset_sum' (range B) (fun b _=>hMeas q b)).symm
      simp_rw [hInner]
      exact (lintegral_finset_sum' U (fun q _=>Finset.aemeasurable_sum _ (fun b _=>hMeas q b))).symm
    _≤∫⁻x,(C*ENNReal.ofReal ((K:ℝ)^(1-2/r)))*V x:=by
      apply lintegral_mono_ae
      filter_upwards [hAE] with x hx
      calc
        _=∑q∈U,W q x*(∑b∈range B,ENNReal.ofReal (‖F q b x‖^2)):=by
          simp_rw [W,ENNReal.ofReal_mul (inv_nonneg.mpr (gridWeight_pos j _ x).le),mul_sum]
        _≤∑q∈U,W q x*(ENNReal.ofReal ((K:ℝ)^(1-2/r))*V x):=by
          apply sum_le_sum
          intro q hq
          apply mul_le_mul_left'
          simp_rw [hx]
          exact actual_local_block_energy (hL q).1 (hL q).2 hK hr (fun u=>P g u x) ℓ B
        _=(∑q∈U,W q x)*ENNReal.ofReal ((K:ℝ)^(1-2/r))*V x:=by rw [←sum_mul,←mul_assoc]
        _≤_:=mul_le_mul' (mul_le_mul' ((ENNReal.sum_le_tsum U).trans (hC x)) le_rfl) le_rfl
    _=_:=lintegral_const_mul'' _ hV

theorem sector_block_family_weighted_bound {r:ℝ}(hr:2<r)(h22:ManuscriptLemma22):
    ∃ C:ℝ,0<C∧∀j K:ℕ,1≤j→1≤K→∀g:ActualL2,AnnularInput g→
      ∀U:Finset (ℤ×ℤ),∀L:(ℤ×ℤ)→Finset ℕ,
      (∀q,L q⊆meshIndex j∧(L q).card≤K)→∀ℓ B:ℕ,
        ∑k:Fin (sectorCount j),∑q∈U,∑b∈range B,
          weightedEnergy (fun x=>(gridWeight j q x)⁻¹) (actualBlockVector j (L q) (sectorInput j k g) ℓ b)
          ≤ENNReal.ofReal (C*(K:ℝ)^(1-2/r))*energy volume g:=by
  obtain ⟨A,hA,HA⟩:=h22 r hr
  obtain ⟨D,hD,_HDweighted,HD⟩:=manuscript_lemma23
  refine ⟨D*A^2,by positivity,fun j K hj hK g hg U L hL ℓ B=>?_⟩
  calc
    _≤∑k:Fin (sectorCount j),ENNReal.ofReal D*ENNReal.ofReal ((K:ℝ)^(1-2/r))*
        (∫⁻x,finiteVariation0Sq (meshValues j) r (fun u=>P (sectorInput j k g) u x)):=
      sum_le_sum (fun k _=>sector_weighted_blocks hr hK U L hL _ ℓ B _ (HD j))
    _≤∑k:Fin (sectorCount j),ENNReal.ofReal (D*A^2*(K:ℝ)^(1-2/r))*energy volume (sectorInput j k g):=by
      apply sum_le_sum
      intro k hk
      have h:=HA j hj k (sectorInput j k g) (sectorInput_supported j k hg)
      refine (mul_le_mul_left' h _).trans_eq ?_
      rw [←mul_assoc,←ENNReal.ofReal_mul hD.le,←ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    _=_:=by rw [←mul_sum,sectorInput_energy]

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationSelectedPieces -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators FourierTransform RealInnerProductSpace
noncomputable section

def L2piece (h:ActualL2)(A:Set E)(hA:MeasurableSet A):ActualL2:=
  ((Lp.memLp h).indicator hA).toLp _

lemma L2piece_ae (h:ActualL2)(A:Set E)(hA:MeasurableSet A):
    L2piece h A hA=ᵐ[volume]A.indicator (fun x=>h x):=
  ((Lp.memLp h).indicator hA).coeFn_toLp

def usedBlockSet (j:ℕ)(n:E→ℕ)(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ):Set E:=
  gridSquare j q∩n ⁻¹' {m:ℕ|m.testBit ℓ=true∧m/2^(ℓ+1)*2=b}

lemma usedBlockSet_measurable (j:ℕ)(n:E→ℕ)(hn:Measurable n)(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ):
    MeasurableSet (usedBlockSet j n ℓ q b):=
  (gridSquare_measurable j q).inter (hn (Set.to_countable _).measurableSet)

lemma usedBlockSet_mem (j:ℕ)(n:E→ℕ)(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ)(x:E):
    x∈usedBlockSet j n ℓ q b ↔
      gridLabel j x=q ∧ (n x).testBit ℓ=true ∧ n x/2^(ℓ+1)*2=b:=by
  simp [usedBlockSet,gridSquare_label]

lemma usedBlockSet_disjoint (j:ℕ)(n:E→ℕ)(ℓ:ℕ):
    Pairwise (fun a b:(ℤ×ℤ)×ℕ=>Disjoint (usedBlockSet j n ℓ a.1 a.2) (usedBlockSet j n ℓ b.1 b.2)):=by
  intro p q hp
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [usedBlockSet_mem] at hx hy
  exact hp (Prod.ext (hx.1.symm.trans hy.1) (hx.2.2.symm.trans hy.2.2))

def usedBlockPiece (h:ActualL2)(j:ℕ)(n:E→ℕ)(hn:Measurable n)(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ):ActualL2:=
  L2piece h (usedBlockSet j n ℓ q b) (usedBlockSet_measurable j n hn ℓ q b)

lemma usedBlockPiece_gridSupported (h:ActualL2)(j:ℕ)(n:E→ℕ)(hn:Measurable n)(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ):
    gridSupported j q (usedBlockPiece h j n hn ℓ q b):=by
  filter_upwards [L2piece_ae h _ (usedBlockSet_measurable j n hn ℓ q b)] with x hx
  intro hq
  rw [usedBlockPiece] at *
  rw [hx,indicator_of_notMem (fun h=>hq h.1)]

lemma usedBlockPiece_energy (h:ActualL2)(j:ℕ)(n:E→ℕ)(hn:Measurable n)(ℓ B:ℕ)(U:Finset (ℤ×ℤ)):
    ∑q∈U,∑b∈range B,energy volume (usedBlockPiece h j n hn ℓ q b)≤energy volume h:=by
  let S:=U×ˢ(range B)
  let f(p:(ℤ×ℤ)×ℕ):ActualL2:=usedBlockPiece h j n hn ℓ p.1 p.2
  have hF:∀ᵐ x∂(volume:Measure E),∀p:(ℤ×ℤ)×ℕ,
    f p x=(usedBlockSet j n ℓ p.1 p.2).indicator (fun x=>h x) x:=
    ae_all_iff.mpr (fun p=>L2piece_ae h _ (usedBlockSet_measurable j n hn ℓ p.1 p.2))
  have he:(∑p∈S,energy volume (f p))=∑q∈U,∑b∈range B,energy volume (usedBlockPiece h j n hn ℓ q b):=by
    unfold S f
    rw [Finset.sum_product]
  rw [←he]
  unfold energy
  rw [←lintegral_finset_sum' S (fun p _=>((Lp.aestronglyMeasurable (f p)).norm.aemeasurable.pow_const 2).ennreal_ofReal)]
  apply lintegral_mono_ae
  filter_upwards [hF] with x hx
  by_cases hxS:∃p∈S,x∈usedBlockSet j n ℓ p.1 p.2
  · obtain ⟨p,hp,hpx⟩:=hxS
    rw [←add_sum_erase _ _ hp,hx p,indicator_of_mem hpx]
    rw [sum_eq_zero,add_zero]
    intro q hq
    have hnq:x∉usedBlockSet j n ℓ q.1 q.2:=fun hq'=>Set.disjoint_left.mp (usedBlockSet_disjoint j n ℓ (ne_of_mem_erase hq)) hq' hpx
    rw [hx q,indicator_of_notMem hnq]
    simp
  · apply le_trans (le_of_eq (sum_eq_zero (fun p hp=>by rw [hx p,indicator_of_notMem (fun h=>hxS ⟨p,hp,h⟩)];simp))) (zero_le _)

lemma selected_angular_test_bound (h:ActualL2)(j:ℕ)(n:E→ℕ)(hn:Measurable n)(ℓ B:ℕ)(U:Finset (ℤ×ℤ))
    (C:ℝ)(hC:0<C)
    (H:∀q:ℤ×ℤ,∀f:ActualL2,gridSupported j q f→
      ∑k:Fin (sectorCount j),weightedEnergy (gridWeight j q) (angularProject j k f)≤ENNReal.ofReal C*energy volume f):
    ∑q∈U,∑b∈range B,∑k:Fin (sectorCount j),
      weightedEnergy (gridWeight j q) (angularProject j k (usedBlockPiece h j n hn ℓ q b))
      ≤ENNReal.ofReal C*energy volume h:=by
  calc
    _≤∑q∈U,∑b∈range B,ENNReal.ofReal C*energy volume (usedBlockPiece h j n hn ℓ q b):=
      sum_le_sum (fun q _=>sum_le_sum (fun b _=>H q _ (usedBlockPiece_gridSupported h j n hn ℓ q b)))
    _=ENNReal.ofReal C*(∑q∈U,∑b∈range B,energy volume (usedBlockPiece h j n hn ℓ q b)):=by simp_rw [←mul_sum]
    _≤_:=mul_le_mul_left' (usedBlockPiece_energy h j n hn ℓ B U) _

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationScalePair -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators FourierTransform RealInnerProductSpace
noncomputable section

def scalePair (g h:ActualL2)(j:ℕ)(L:(ℤ×ℤ)→Finset ℕ)
    (n:E→ℕ)(hn:Measurable n)(ℓ B:ℕ)(U:Finset (ℤ×ℤ)):ℂ:=
  ∑q∈U,∑b∈range B,∑k:Fin (sectorCount j),
    inner ℂ (usedBlockPiece h j n hn ℓ q b)
      (actualBlockVector j (L q) (sectorInput j k g) ℓ b)

theorem actual_scale_pair_bound {r:ℝ}(hr:2<r)(h22:ManuscriptLemma22):
    ∃ C:ℝ,0<C∧∀j K:ℕ,1≤j→1≤K→∀g h:ActualL2,AnnularInput g→
      ∀U:Finset (ℤ×ℤ),∀L:(ℤ×ℤ)→Finset ℕ,
      (∀q,L q⊆meshIndex j∧(L q).card≤K)→∀n:E→ℕ,∀hn:Measurable n,∀ℓ B:ℕ,
        ENNReal.ofReal ‖scalePair g h j L n hn ℓ B U‖≤
          (ENNReal.ofReal (C*(K:ℝ)^(1-2/r))*energy volume g)^(1/2:ℝ)*
          (energy volume h)^(1/2:ℝ):=by
  obtain ⟨A,hA,HA⟩:=sector_block_family_weighted_bound hr h22
  obtain ⟨D,hD,HD⟩:=actual_angular_weighted_L2
  refine ⟨A*D,by positivity,fun j K hj hK g h hg U L hL n hn ℓ B=>?_⟩
  let S:= U×ˢ((range B)×ˢ (univ:Finset (Fin (sectorCount j))))
  let u(p:(ℤ×ℤ)×ℕ×Fin (sectorCount j)):ActualL2:=actualBlockVector j (L p.1) (sectorInput j p.2.2 g) ℓ p.2.1
  let v(p:(ℤ×ℤ)×ℕ×Fin (sectorCount j)):ActualL2:=angularProject j p.2.2 (usedBlockPiece h j n hn ℓ p.1 p.2.1)
  let w(p:(ℤ×ℤ)×ℕ×Fin (sectorCount j)):E→ℝ:=gridWeight j p.1
  have he:scalePair g h j L n hn ℓ B U=∑p∈S,inner ℂ (v p) (u p):=by
    unfold scalePair S
    simp only [Finset.sum_product]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro k hk
    exact actual_angular_block_pairing (sectorInput_supported j k hg) (L q) ℓ b _
  have h1:∑p∈S,weightedEnergy (fun x=>(w p x)⁻¹) (u p)
      ≤ ENNReal.ofReal (A*(K:ℝ)^(1-2/r))*energy volume g:=by
    unfold S u w
    simp only [Finset.sum_product]
    refine (le_of_eq ?_).trans (HA j K hj hK g hg U L hL ℓ B)
    calc
      _=∑q∈U,∑k:Fin (sectorCount j),∑b∈range B,
        weightedEnergy (fun x=>(gridWeight j q x)⁻¹) (actualBlockVector j (L q) (sectorInput j k g) ℓ b):=by
          apply sum_congr rfl
          intro q hq
          exact Finset.sum_comm
      _=_:=Finset.sum_comm
  have h2:∑p∈S,weightedEnergy (w p) (v p)≤ENNReal.ofReal D*energy volume h:=by
    unfold S v w
    simp only [Finset.sum_product]
    exact selected_angular_test_bound h j n hn ℓ B U D hD (HD j)
  rw [he]
  refine (finite_weighted_inner_CS S u v w (fun p _=>gridWeight_measurable j p.1)
    (fun p _=>gridWeight_pos j p.1)).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num))).trans_eq ?_
  rw [←ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),←ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ))]
  congr 1
  have heCoeff:ENNReal.ofReal (A*D*(K:ℝ)^(1-2/r))=
      ENNReal.ofReal A*ENNReal.ofReal D*ENNReal.ofReal ((K:ℝ)^(1-2/r)):=by
    rw [ENNReal.ofReal_mul (mul_nonneg hA.le hD.le),ENNReal.ofReal_mul hA.le]
  rw [heCoeff,ENNReal.ofReal_mul hA.le]
  ac_rfl

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationBinaryPair -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators FourierTransform RealInnerProductSpace
noncomputable section

def cellUnion (j:ℕ)(U:Finset (ℤ×ℤ)):Set E:=⋃q∈U,gridSquare j q

lemma cellUnion_measurable (j:ℕ)(U:Finset (ℤ×ℤ)):MeasurableSet (cellUnion j U):=
  MeasurableSet.biUnion U.countable_toSet (fun q _=>gridSquare_measurable j q)
lemma cellUnion_mem (j:ℕ)(U:Finset (ℤ×ℤ))(x:E):x∈cellUnion j U↔gridLabel j x∈U:=by
  simp only [cellUnion,mem_iUnion,gridSquare_label]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  · intro h
    exact ⟨gridLabel j x,h,rfl⟩

lemma blockIndex_lt {m p ℓ:ℕ}(hm:m<2^p):m/2^(ℓ+1)*2<2^p:=by
  have d:2≤2^(ℓ+1):=by
    rw [pow_succ]
    have h:1≤(2:ℕ)^ℓ:=Nat.succ_le_of_lt (pow_pos (by decide:0<(2:ℕ)) ℓ)
    simpa using Nat.mul_le_mul_right 2 h
  have h:=Nat.div_mul_le_self m (2^(ℓ+1))
  exact (mul_le_mul_left' d (m/2^(ℓ+1))).trans h |>.trans_lt hm

lemma block_sector_sum_ae (g:ActualL2)(j:ℕ)(A:Finset ℕ)(ℓ b:ℕ):
    (fun x:E=>∑k:Fin (sectorCount j),actualBlockVector j A (sectorInput j k g) ℓ b x)
    =ᵐ[volume] fun x=>R210.blockInc (fun n=>P g (mesh j (localRadiusIndex A n)) x) ℓ b:=by
  filter_upwards [ae_all_iff.mpr (fun k:Fin (sectorCount j)=>actualBlockVector_ae j A (sectorInput j k g) ℓ b),
    P_sector_sum_ae j g (mesh j (localRadiusIndex A ((b+1)*2^ℓ))),
    P_sector_sum_ae j g (mesh j (localRadiusIndex A (b*2^ℓ)))] with x hx h1 h2
  simp_rw [hx,R210.blockInc,Finset.sum_sub_distrib,h1,h2]

/-- Exact binary prefix in a true Hilbert pairing: finite selected pieces
are disjoint at each scale and zero outside the chosen cell union. -/
theorem selected_binary_pair (g h:ActualL2)(j K p:ℕ)(L:(ℤ×ℤ)→Finset ℕ)
    (hL:∀q,L q⊆meshIndex j)(hK:K<2^p)(U:Finset (ℤ×ℤ))
    (hSupp:∀ᵐ x∂(volume:Measure E),x∉cellUnion j U→h x=0):
    inner ℂ h (selectedVector g j K L hL)=
      ∑ℓ∈range p,scalePair g h j L (selectedIndex g j L K) (selectedIndex_measurable g j L K) ℓ (2^p) U:=by
  let n:=selectedIndex g j L K
  let hn:=selectedIndex_measurable g j L K
  let Y:=selectedVector g j K L hL
  let V(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ):ActualL2:=usedBlockPiece h j n hn ℓ q b
  let F(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ)(k:Fin (sectorCount j)):ActualL2:=
    actualBlockVector j (L q) (sectorInput j k g) ℓ b
  have hY:Y=ᵐ[volume]selectedValue g j L K:=(selectedValue_memLp g j K L hL).coeFn_toLp
  have hV:∀ᵐ x∂(volume:Measure E),∀ℓ:ℕ,∀q:ℤ×ℤ,∀b:ℕ,
      V ℓ q b x=(usedBlockSet j n ℓ q b).indicator (fun x=>h x) x:=
    ae_all_iff.mpr (fun ℓ=>ae_all_iff.mpr (fun q=>ae_all_iff.mpr (fun b=>L2piece_ae h _ (usedBlockSet_measurable j n hn ℓ q b))))
  have hF:∀ᵐ x∂(volume:Measure E),∀ℓ:ℕ,∀q:ℤ×ℤ,∀b:ℕ,
      ∑k:Fin (sectorCount j),F ℓ q b k x=R210.blockInc (fun m=>P g (mesh j (localRadiusIndex (L q) m)) x) ℓ b:=
    ae_all_iff.mpr (fun ℓ=>ae_all_iff.mpr (fun q=>ae_all_iff.mpr (fun b=>block_sector_sum_ae g j (L q) ℓ b)))
  change inner ℂ h Y=∑ℓ∈range p,∑q∈U,∑b∈range (2^p),∑k:Fin (sectorCount j),inner ℂ (V ℓ q b) (F ℓ q b k)
  simp only [MeasureTheory.L2.inner_def]
  let G(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ)(k:Fin (sectorCount j))(x:E):ℂ:=
    inner ℂ (V ℓ q b x) (F ℓ q b k x)
  change (∫x,inner ℂ (h x) (Y x))=∑ℓ∈range p,∑q∈U,∑b∈range (2^p),∑k:Fin (sectorCount j),∫x,G ℓ q b k x
  have hG(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ)(k:Fin (sectorCount j)):Integrable (G ℓ q b k):=
    MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (V ℓ q b) (F ℓ q b k)
  have hIntB(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ):Integrable (fun x=>∑k:Fin (sectorCount j),G ℓ q b k x):=
    integrable_finset_sum _ (fun k _=>hG ℓ q b k)
  have hIntQ(ℓ:ℕ)(q:ℤ×ℤ):Integrable (fun x=>∑b∈range (2^p),∑k:Fin (sectorCount j),G ℓ q b k x):=
    integrable_finset_sum _ (fun b _=>hIntB ℓ q b)
  have hIntL(ℓ:ℕ):Integrable (fun x=>∑q∈U,∑b∈range (2^p),∑k:Fin (sectorCount j),G ℓ q b k x):=
    integrable_finset_sum _ (fun q _=>hIntQ ℓ q)
  have hEqB(ℓ:ℕ)(q:ℤ×ℤ)(b:ℕ):(∑k:Fin (sectorCount j),∫x,G ℓ q b k x)=
      ∫x,∑k:Fin (sectorCount j),G ℓ q b k x:=
    (integral_finset_sum _ (fun k _=>hG ℓ q b k)).symm
  have hEqQ(ℓ:ℕ)(q:ℤ×ℤ):(∑b∈range (2^p),∫x,∑k:Fin (sectorCount j),G ℓ q b k x)=
      ∫x,∑b∈range (2^p),∑k:Fin (sectorCount j),G ℓ q b k x:=
    (integral_finset_sum _ (fun b _=>hIntB ℓ q b)).symm
  have hEqL(ℓ:ℕ):(∑q∈U,∫x,∑b∈range (2^p),∑k:Fin (sectorCount j),G ℓ q b k x)=
      ∫x,∑q∈U,∑b∈range (2^p),∑k:Fin (sectorCount j),G ℓ q b k x:=
    (integral_finset_sum _ (fun q _=>hIntQ ℓ q)).symm
  simp_rw [hEqB,hEqQ,hEqL]
  rw [←integral_finset_sum (range p) (fun ℓ _=>hIntL ℓ)]
  unfold G
  apply integral_congr_ae
  filter_upwards [hY,hV,hF,hSupp] with x hy hv hf hs
  let q:=gridLabel j x
  have hm:n x<2^p:=(pickIndex_le _ K x).trans_lt hK
  rw [hy]
  by_cases hq:q∈U
  · have H:=R210.binary_block_telescope p (fun m=>P g (mesh j (localRadiusIndex (L q) m)) x) (n x) hm
    have h0:P g (mesh j (localRadiusIndex (L q) 0)) x=0:=by simp [localRadiusIndex_zero,mesh,P_zero]
    dsimp only at H
    rw [h0,sub_zero] at H
    change inner ℂ (h x) (P g (mesh j (localRadiusIndex (L q) (n x))) x)=_
    rw [H,inner_sum]
    apply sum_congr rfl
    intro ℓ hℓ
    rw [←add_sum_erase _ _ hq]
    have hOther:∑q'∈U.erase q,∑b∈range (2^p),∑k:Fin (sectorCount j),
        inner ℂ (V ℓ q' b x) (F ℓ q' b k x)=0:=by
      apply sum_eq_zero
      intro q' hq'
      apply sum_eq_zero
      intro b hb
      apply sum_eq_zero
      intro k hk
      rw [hv,indicator_of_notMem (by
        intro hh
        have hEq: q=q':=(usedBlockSet_mem j n ℓ q' b x).mp hh |>.1
        exact ne_of_mem_erase hq' hEq.symm),inner_zero_left]
    rw [hOther,add_zero]
    by_cases hbit:(n x).testBit ℓ=true
    · let b:=n x/2^(ℓ+1)*2
      have hb:b∈range (2^p):=mem_range.mpr (blockIndex_lt hm)
      have hmem:x∈usedBlockSet j n ℓ q b:=(usedBlockSet_mem j n ℓ q b x).mpr ⟨rfl,hbit,rfl⟩
      rw [if_pos hbit,←add_sum_erase _ _ hb]
      have hzero:∑b'∈(range (2^p)).erase b,∑k:Fin (sectorCount j),inner ℂ (V ℓ q b' x) (F ℓ q b' k x)=0:=by
        apply sum_eq_zero
        intro b' hb'
        apply sum_eq_zero
        intro k hk
        rw [hv,indicator_of_notMem (fun hh=>ne_of_mem_erase hb' ((usedBlockSet_mem j n ℓ q b' x).mp hh).2.2.symm),inner_zero_left]
      rw [hzero,add_zero]
      simp_rw [hv,indicator_of_mem hmem,←inner_sum,hf]
      rfl
    · rw [if_neg hbit,inner_zero_right]
      symm
      apply sum_eq_zero
      intro b hb
      apply sum_eq_zero
      intro k hk
      rw [hv,indicator_of_notMem (fun hh=>hbit ((usedBlockSet_mem j n ℓ q b x).mp hh).2.1),inner_zero_left]
  · have h0:h x=0:=hs (fun hx=>hq ((cellUnion_mem j U x).mp hx))
    rw [h0,inner_zero_left]
    symm
    apply sum_eq_zero
    intro ℓ hℓ
    apply sum_eq_zero
    intro q' hq'
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro k hk
    rw [hv,indicator_of_notMem (by
      intro hh
      have he:q=q':=(usedBlockSet_mem j n ℓ q' b x).mp hh |>.1
      exact hq (by rw [he];exact hq')),inner_zero_left]

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationProp21 -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Real
open scoped Classical ENNReal BigOperators FourierTransform RealInnerProductSpace
noncomputable section

lemma L2piece_support (h:ActualL2)(A:Set E)(hA:MeasurableSet A):
    ∀ᵐ x∂(volume:Measure E),x∉A→L2piece h A hA x=0:=by
  filter_upwards [L2piece_ae h A hA] with x hx
  intro hn
  rw [hx,indicator_of_not_mem hn]

lemma L2piece_energy (h:ActualL2)(A:Set E)(hA:MeasurableSet A):
    energy volume (L2piece h A hA)=∫⁻x in A,ENNReal.ofReal (‖h x‖^2):=by
  unfold energy
  rw [←lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [L2piece_ae h A hA] with x hx
  rw [hx]
  by_cases hh:x∈A <;> simp [hh]

lemma L2piece_inner (h:ActualL2)(A:Set E)(hA:MeasurableSet A):
    inner ℂ (L2piece h A hA) h=inner ℂ (L2piece h A hA) (L2piece h A hA):=by
  simp only [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L2piece_ae h A hA] with x hx
  rw [hx]
  by_cases hh:x∈A <;> simp [hh]

lemma ofReal_sqrt_energy (h:ActualL2):
    (energy volume h)^(1/2:ℝ)=ENNReal.ofReal ‖h‖:=by
  rw [energy_l2,ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),←Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]

theorem selected_finite_cell_energy {r:ℝ}(hr:2<r)(h22:ManuscriptLemma22):
    ∃ C:ℝ,0<C∧∀j K p:ℕ,1≤j→1≤K→K<2^p→∀g:ActualL2,AnnularInput g→
      ∀L:(ℤ×ℤ)→Finset ℕ,∀hL:∀q,L q⊆meshIndex j∧(L q).card≤K,∀U:Finset (ℤ×ℤ),
        (∫⁻x in cellUnion j U,ENNReal.ofReal (‖selectedVector g j K L (fun q=>(hL q).1) x‖^2))
          ≤ENNReal.ofReal (C*(p:ℝ)^2*(K:ℝ)^(1-2/r))*energy volume g:=by
  obtain ⟨C,hC,HC⟩:=actual_scale_pair_bound hr h22
  refine ⟨C,hC,fun j K p hj hK hP g hg L hL U=>?_⟩
  let Y:=selectedVector g j K L (fun q=>(hL q).1)
  let h:=L2piece Y (cellUnion j U) (cellUnion_measurable j U)
  let n:=selectedIndex g j L K
  let hn:=selectedIndex_measurable g j L K
  have he:inner ℂ h Y=inner ℂ h h:=L2piece_inner Y _ _
  have hTel:=selected_binary_pair g h j K p L (fun q=>(hL q).1) hP U (L2piece_support Y _ _)
  change inner ℂ h Y=∑ℓ∈range p,scalePair g h j L n hn ℓ (2^p) U at hTel
  let D:=C*(K:ℝ)^(1-2/r)
  have hD:0≤D:=by unfold D;positivity
  have hNorm:
      ‖h‖^2≤(p:ℝ)*Real.sqrt D*‖g‖*‖h‖:=by
    have h0:ENNReal.ofReal ‖inner ℂ h Y‖≤
        ∑ℓ∈range p,ENNReal.ofReal ‖scalePair g h j L n hn ℓ (2^p) U‖:=by
      rw [hTel,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    have h1:ENNReal.ofReal ‖inner ℂ h Y‖≤
        ∑ℓ∈range p,(ENNReal.ofReal D*energy volume g)^(1/2:ℝ)*(energy volume h)^(1/2:ℝ):=
      h0.trans (sum_le_sum (fun ℓ _=>HC j K hj hK g h hg U L hL n hn ℓ (2^p)))
    rw [he,←inner_self_re_eq_norm,inner_self_eq_norm_sq,
        Finset.sum_const,card_range,nsmul_eq_mul,ofReal_sqrt_energy h] at h1
    have hs:(ENNReal.ofReal D*energy volume g)^(1/2:ℝ)=ENNReal.ofReal (Real.sqrt D*‖g‖):=by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),←Real.sqrt_eq_rpow,
        ofReal_sqrt_energy,←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [hs,←ENNReal.ofReal_mul (by positivity)] at h1
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa [mul_assoc] using h1)
  have hNorm2:‖h‖≤(p:ℝ)*Real.sqrt D*‖g‖:=by
    by_cases hz:‖h‖=0
    · rw [hz]
      positivity
    · have hp:0<‖h‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      exact le_of_mul_le_mul_right (by simpa only [pow_two] using hNorm) hp
  have hSq:‖h‖^2≤C*(p:ℝ)^2*(K:ℝ)^(1-2/r)*‖g‖^2:=by
    refine (pow_le_pow_left₀ (norm_nonneg _) hNorm2 2).trans_eq ?_
    simp only [mul_pow,Real.sq_sqrt hD,D]
    ring
  rw [←L2piece_energy Y _ (cellUnion_measurable j U)]
  change energy volume h≤_
  rw [energy_l2,energy_l2,←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hSq

lemma pow_count_bound {a:ℝ}(ha:1<a)(n:ℕ):
    1+(n:ℝ)*(a-1)≤a^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,Nat.cast_succ]
    have h:=mul_le_mul_of_nonneg_right ih (by linarith:a≥0)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (a-1))]

lemma binary_depth_bound (δ:ℝ)(hδ:0<δ):
    ∃ D:ℝ,0<D∧∀K:ℕ,1≤K→
      K<2^(Nat.log 2 K+1)∧((Nat.log 2 K+1:ℕ):ℝ)≤D*(K:ℝ)^δ:=by
  let a:ℝ:=(2:ℝ)^δ
  have ha:1<a:=Real.one_lt_rpow (by norm_num) hδ
  let D:=1+(a-1)⁻¹
  have hD:0<D:=by
    unfold D
    exact add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr (sub_nonneg.mpr ha.le))
  refine ⟨D,hD,fun K hK=>⟨Nat.lt_pow_succ_log_self (by norm_num) K,?_⟩⟩
  let n:=Nat.log 2 K
  have hp:0<a-1:=by linarith
  have hb:=pow_count_bound ha n
  have h1:1≤a^n:=one_le_pow₀ ha.le
  have hn:(n:ℝ)≤(a-1)⁻¹*a^n:=by
    rw [mul_comm,←div_eq_mul_inv]
    apply (le_div_iff₀ hp).mpr
    linarith
  have hsum:(n:ℝ)+1≤D*a^n:=by
    unfold D
    rw [add_mul,one_mul]
    linarith
  have hpow:a^n≤(K:ℝ)^δ:=by
    have hnk:(2:ℝ)^n≤(K:ℝ):=by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega:K≠0)
    have he:a^n=((2:ℝ)^n)^δ:=by
      unfold a
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),
        ←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 1;ring
    rw [he]
    exact Real.rpow_le_rpow (by positivity) hnk hδ.le
  push_cast
  exact hsum.trans (mul_le_mul_of_nonneg_left hpow hD.le)

/-- Literal Proposition 2.1 from the literal (proved-sector) variation
lemma. The source covers arbitrary independent local finite lists on all
ordinary physical squares, not a fixed mesh list or finitely many cells. -/
theorem manuscript_prop21_of_lemma22 (h22:ManuscriptLemma22):ManuscriptProp21:=by
  intro σ hσ
  let r:=2+σ
  have hr:2<r:=by unfold r;linarith
  obtain ⟨C,hC,HC⟩:=selected_finite_cell_energy hr h22
  obtain ⟨D,hD,HD⟩:=binary_depth_bound (σ/2) (by linarith)
  refine ⟨Real.sqrt C*D,by positivity,fun j K hj hK g hg L hL=>?_⟩
  let p:=Nat.log 2 K+1
  let Y:=selectedVector g j K L (fun q=>(hL q).1)
  have hP:=HD K hK
  have hP2:(p:ℝ)^2≤D^2*(K:ℝ)^σ:=by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hP.2 2).trans_eq ?_
    have he:((K:ℝ)^(σ/2))^2=(K:ℝ)^σ:=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg K)]
      congr 1;ring
    rw [mul_pow,he]
  have hβ:1-2/r≤σ:=by
    have h1:0<r:=by linarith
    have h2:1-2/r=σ/r:=by unfold r;field_simp [show 2+σ≠0 by linarith] <;> ring
    rw [h2]
    exact (div_le_iff₀ h1).mpr (by nlinarith [mul_nonneg hσ.le (show 0≤r-1 by linarith)])
  have hKpow:(K:ℝ)^(1-2/r)≤(K:ℝ)^σ:=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) hβ
  have hCoeff:C*(p:ℝ)^2*(K:ℝ)^(1-2/r)
      ≤(Real.sqrt C*D)^2*(K:ℝ)^(2*σ):=by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hP2 hC.le) hKpow
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hC.le,show 2*σ=σ+σ by ring,Real.rpow_add (by positivity:(0:ℝ)<K)]
    ring
  have hYeq:(∫⁻x,localListEnergy g j L x)=energy volume Y:=by
    unfold energy
    apply lintegral_congr_ae
    filter_upwards [(selectedValue_memLp g j K L (fun q=>(hL q).1)).coeFn_toLp] with x hx
    change localListEnergy g j L x=ENNReal.ofReal (‖Y x‖^2)
    rw [show Y x=selectedValue g j L K x from hx,selectedValue_square_eq g j K L (fun q=>(hL q).2)]
  rw [hYeq]
  let B:=ENNReal.ofReal ((Real.sqrt C*D)^2*(K:ℝ)^(2*σ))*energy volume g
  have hBound(U:Finset (ℤ×ℤ)):
      (∫⁻x in cellUnion j U,ENNReal.ofReal (‖Y x‖^2))≤B:=
    (HC j K p hj hK hP.1 g hg L hL U).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hCoeff) le_rfl)
  change (∫⁻x,ENNReal.ofReal (‖Y x‖^2))≤B
  have hAll:=lintegral_iUnion (μ:=volume) (gridSquare_measurable j) (gridSquare_pairwise j)
    (fun x:E=>ENNReal.ofReal (‖Y x‖^2))
  rw [gridSquare_cover j,Measure.restrict_univ] at hAll
  rw [hAll,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro U
  have hEq:∑q∈U,∫⁻x in gridSquare j q,ENNReal.ofReal (‖Y x‖^2)
      =∫⁻x in cellUnion j U,ENNReal.ofReal (‖Y x‖^2):=by
    unfold cellUnion
    exact (lintegral_biUnion_finset ((gridSquare_pairwise j).set_pairwise (U:Set (ℤ×ℤ))) (fun q _=>gridSquare_measurable j q) _).symm
  rw [hEq]
  exact hBound U

theorem manuscript_prop21_of_OST (hOST:VariationCarlesonInput):ManuscriptProp21:=
  manuscript_prop21_of_lemma22 (manuscript_lemma22_of_OST hOST)

end
end PlanarFourier

