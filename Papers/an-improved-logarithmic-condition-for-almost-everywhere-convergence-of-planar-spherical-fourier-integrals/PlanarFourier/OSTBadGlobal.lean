import PlanarFourier.OSTBadCoefficients
import PlanarFourier.OSTStageOutput
import Mathlib.Analysis.MeanInequalities

/- Exact recovered source body: PlanarFourier.OSTBadLocal -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Actual finite interpolation between the pointwise and quadratic
coefficient estimates, normalized by the true time length square root. -/
lemma normalized_coefficient_rpower {α:Type*}(S:Finset α)(v:α→ℝ)
    (r A B δ:ℝ)(hr:2<r)(hA:0<A)(hB:0<B)(hδ:0<δ)
    (hv:∀ i∈S,0≤v i)(hmax:∀ i∈S,v i≤B*δ)
    (h2:∑ i∈S,(v i)^2≤A*δ):
    (∑ i∈S,(v i)^r)^(1/r)≤(A*B^(r-2))^(1/r)*δ^(1-1/r):=by
  have hr0:0<r:=by linarith
  have hterm:∀ i∈S,(v i)^r≤(B*δ)^(r-2)*(v i)^2:=by
    intro i hi
    by_cases hz:v i=0
    · rw [hz,Real.zero_rpow (by linarith: r≠0),zero_pow (by decide:2≠0),mul_zero]
    · have hp:0<v i:=lt_of_le_of_ne (hv i hi) (Ne.symm hz)
      calc
        (v i)^r=(v i)^(r-2)*(v i)^2:=by
          rw [←Real.rpow_two,←Real.rpow_add hp]
          congr 1;ring
        _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hv i hi) (hmax i hi) (by linarith)) (sq_nonneg _)
  have hsum:∑ i∈S,(v i)^r≤(B*δ)^(r-2)*(A*δ):=by
    calc
      _≤∑ i∈S,(B*δ)^(r-2)*(v i)^2:=sum_le_sum hterm
      _=(B*δ)^(r-2)*(∑ i∈S,(v i)^2):=(Finset.mul_sum _ _ _).symm
      _≤_:=mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) _)
  refine (Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi=>Real.rpow_nonneg (hv i hi) _)) hsum (by positivity)).trans_eq ?_
  have hδexp:(r-2)+1=r-1:=by ring
  have hpow: (B*δ)^(r-2)*(A*δ)=(A*B^(r-2))*δ^(r-1):=by
    rw [Real.mul_rpow hB.le hδ.le]
    have hd:δ^(r-2)*δ=δ^(r-1):=by
      calc
        _=δ^(r-2)*δ^(1:ℝ):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hδ,hδexp]
    calc
      _=(A*B^(r-2))*(δ^(r-2)*δ):=by ring
      _=_:=by rw [hd]
  rw [hpow,Real.mul_rpow (by positivity:0≤A*B^(r-2)) (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le]
  have hexp:(r-1)*(1/r)=1-1/r:=by field_simp [hr0.ne'] <;> ring
  rw [hexp]

lemma sum_normalized_coefficients {ρ:TreeClass}(S:Finset (MultiTile ρ))(I:Dyadic)
    (hTime:∀ P∈S,P.time=I)(f:TimeL2)(A B δ r:ℝ)
    (hA:0<A)(hB:0<B)(hδ:0<δ)(hr:2<r)
    (h2:∑ P∈S,‖packetCoefficient f P‖^2≤A*δ*I.len)
    (hSup:∀ P∈S,‖packetCoefficient f P‖≤B*δ*Real.sqrt I.len):
    (∑ P∈S,(‖packetCoefficient f P‖/Real.sqrt I.len)^r)^(1/r)
       ≤(A*B^(r-2))^(1/r)*δ^(1-1/r):=by
  have hL:=Real.sqrt_pos.mpr I.len_pos
  apply normalized_coefficient_rpower S _ r A B δ hr hA hB hδ
  · intro P hP; positivity
  · intro P hP; exact (div_le_iff₀ hL).2 (hSup P hP)
  · simp_rw [div_pow]
    rw [←Finset.sum_div,Real.sq_sqrt I.len_pos.le]
    exact (div_le_iff₀ I.len_pos).2 h2

/-- Pointwise estimate for each actual time group in the bad collection.
The genuine cutoff ℓ^q budget is used only after the actual independent
coefficient estimates, so no arbitrary disjoint-spectrum proxy enters. -/
theorem bad_same_time_pointwise (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀I:Dyadic,
      separated S→(∀ P∈S,P.time=I)→∀ F:Set ℝ,MeasurableSet F→∀ lam>0,∀ℓ:ℕ,
      badLayer F lam ℓ I→∀f:TimeL2,restrictedInput f F→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ),
      StrictMono (fun i=>ξ i x)→(∑ i:Fin N,‖a i x‖^q≤1)→
        ‖stageOutput S ξ a (packetCoefficient f) x‖≤
          C*(lam*(2:ℝ)^ℓ)^(1-1/r)*packetWeight 8 I.len I.center x:=by
  obtain ⟨A,hA,HA⟩:=actual_bad_coefficient_l2
  obtain ⟨B,hB,HB⟩:=actual_bad_coefficient_linf
  obtain ⟨K,hK,HK⟩:=uniform_modelPacket_decay 8
  refine ⟨K*(A*B^(r-2))^(1/r),by positivity,
    fun ρ S I hSep hTime F hF lam hlam ℓ hI f hf N ξ a x hInc hBudget=>?_⟩
  let δ:=lam*(2:ℝ)^ℓ
  let v (P:MultiTile ρ):ℝ:=‖packetCoefficient f P‖/Real.sqrt I.len
  let w (P:MultiTile ρ):ℝ:=‖tileJumpFactor P ξ a x‖
  have hδ:0<δ:=by unfold δ;positivity
  have h2:∑ P∈S,‖packetCoefficient f P‖^2≤A*δ*I.len:=by
    have h:=HA ρ S I hSep hTime F hF lam hlam ℓ hI f hf
    simpa [δ,mul_assoc] using h
  have hSup (P:MultiTile ρ)(hP:P∈S):‖packetCoefficient f P‖≤B*δ*Real.sqrt I.len:=by
    have h:=HB ρ P F hF lam hlam ℓ (by rw [hTime P hP];exact hI) f hf
    rw [hTime P hP] at h
    simpa [δ,mul_assoc] using h
  have hv:=sum_normalized_coefficients S I hTime f A B δ r hA hB hδ hr h2 hSup
  have hw:=same_time_tileJumpFactor_budget S I hTime hInc hqr.symm.pos hBudget
  have hH : ∑ P∈S,v P*w P≤(A*B^(r-2))^(1/r)*δ^(1-1/r):=by
    refine (Real.inner_le_Lp_mul_Lq_of_nonneg (s:=S) (f:=v) (g:=w) hqr
      (fun P hP=>by unfold v;positivity) (fun P hP=>norm_nonneg _)).trans ?_
    have hh : (∑ P∈S,w P^q)^(1/q)≤1:=by
      have hnn:0≤∑ P∈S,w P^q:=sum_nonneg (fun P hP=>Real.rpow_nonneg (norm_nonneg _) _)
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hnn hw (div_nonneg zero_le_one hqr.symm.pos.le)
    calc
      _≤(∑ P∈S,v P^r)^(1/r)*1:=mul_le_mul_of_nonneg_left hh (by positivity)
      _≤_:=by rw [mul_one];exact hv
  unfold stageOutput
  calc
    _≤∑ P∈S,‖packetCoefficient f P*tilePhysical P x*tileJumpFactor P ξ a x‖:=norm_sum_le _ _
    _≤∑ P∈S,K*packetWeight 8 I.len I.center x*(v P*w P):=by
      apply sum_le_sum
      intro P hP
      simp only [norm_mul]
      have h:=HK ρ P x
      rw [hTime P hP] at h
      have he:K/(Real.sqrt I.len*(1+|x-I.center|/I.len)^8)=
          K*packetWeight 8 I.len I.center x/Real.sqrt I.len:=by
        simp only [packetWeight,div_eq_mul_inv,mul_inv_rev]
        ring
      rw [he] at h
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
      unfold v w
      ring
    _=K*packetWeight 8 I.len I.center x*(∑ P∈S,v P*w P):=(Finset.mul_sum _ _ _).symm
    _≤_:=by
      refine (mul_le_mul_of_nonneg_left hH (mul_nonneg hK.le (packetWeight_nonneg _ I.len_pos _ _))).trans_eq ?_
      unfold δ
      ring

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTBadGlobal -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Filter
open scoped Classical ENNReal BigOperators
noncomputable section

lemma badLayer_outside_distance {F:Set ℝ}{lam:ℝ}{I:Dyadic}{ℓ:ℕ}
    (hI:badLayer F lam ℓ I){x:ℝ}(hx:x∉fullMaxBad F lam):
    (2:ℝ)^ℓ/2≤|x-I.center|/I.len:=by
  have hx':x∉I.dilate ((2:ℝ)^ℓ):=fun h=>hx (hI.1 h)
  by_contra! h
  have hab:|x-I.center|<(2:ℝ)^ℓ*I.len/2:=by
    have hh:|x-I.center|<((2:ℝ)^ℓ/2)*I.len:=(div_lt_iff₀ I.len_pos).mp h
    rwa [show ((2:ℝ)^ℓ/2)*I.len=(2:ℝ)^ℓ*I.len/2 by ring] at hh
  apply hx'
  change I.center-(2:ℝ)^ℓ*I.len/2≤x∧x<I.center+(2:ℝ)^ℓ*I.len/2
  have hh:=abs_lt.mp hab
  constructor <;> linarith [hh.1,hh.2]

lemma badLayer_packet_tail {F:Set ℝ}{lam:ℝ}{I:Dyadic}{ℓ:ℕ}
    (hI:badLayer F lam ℓ I):
    (∫⁻ x in (fullMaxBad F lam)ᶜ,ENNReal.ofReal (packetWeight 8 I.len I.center x))
      ≤ENNReal.ofReal (8192*I.len*(1/16:ℝ)^ℓ):=by
  have hG:MeasurableSet (fullMaxBad F lam)ᶜ:=(fullMaxBad_open F lam).measurableSet.compl
  have hTail:=timeWeight8_tail I ((2:ℝ)^ℓ/2) (by positivity) _ (fun x hx=>badLayer_outside_distance hI hx) hG
  have hdec:(1+(2:ℝ)^ℓ/2)^(-4:ℝ)≤16*(1/16:ℝ)^ℓ:=by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity:0<(2:ℝ)^ℓ/2)
      (by linarith: (2:ℝ)^ℓ/2≤1+(2:ℝ)^ℓ/2) (by norm_num)).trans_eq ?_
    let t:ℝ:=(2:ℝ)^ℓ
    have ht:0<t:=by unfold t;positivity
    have ht4:t^4=(16:ℝ)^ℓ:=by
      unfold t
      rw [←pow_mul,Nat.mul_comm ℓ 4,pow_mul]
      norm_num
    have hr4:(t/2)^(4:ℝ)=(t/2)^(4:ℕ):=Real.rpow_natCast _ _
    change (t/2)^(-4:ℝ)=16*(1/16:ℝ)^ℓ
    rw [Real.rpow_neg (div_nonneg ht.le (by norm_num)),hr4,div_pow,inv_div,ht4]
    norm_num only [show (2:ℝ)^4=16 by norm_num]
    rw [div_eq_mul_inv,←inv_pow]
    norm_num
  have hEq (x:ℝ):ENNReal.ofReal (packetWeight 8 I.len I.center x)=ENNReal.ofReal I.len*timeWeight I 8 x:=by
    rw [packetWeight_as_normalized,timeWeight,ENNReal.ofReal_mul I.len_pos.le]
  simp_rw [hEq]
  rw [lintegral_const_mul _ (timeWeight_measurable _ _)]
  calc
    _≤ENNReal.ofReal I.len*(512*ENNReal.ofReal ((1+(2:ℝ)^ℓ/2)^(-4:ℝ))):=mul_le_mul_left' hTail _
    _≤ENNReal.ofReal I.len*(512*ENNReal.ofReal (16*(1/16:ℝ)^ℓ)):=mul_le_mul_left' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hdec) _) _
    _=_:=by
      have h512:(512:ℝ≥0∞)=ENNReal.ofReal (512:ℝ):=by norm_num
      rw [h512,←ENNReal.ofReal_mul (by norm_num:0≤(512:ℝ)),←ENNReal.ofReal_mul I.len_pos.le]
      congr 1;ring

/-- Actual same-time group L¹ estimate outside the genuine all-interval
maximal set, with the ℓ layer attenuation kept in the conclusion. -/
theorem bad_same_time_L1 (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀I:Dyadic,
      separated S→(∀ P∈S,P.time=I)→∀ F:Set ℝ,MeasurableSet F→∀ lam>0,∀ℓ:ℕ,
      badLayer F lam ℓ I→∀f:TimeL2,restrictedInput f F→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀ x,StrictMono (fun i=>ξ i x))→(∀ x,∑ i:Fin N,‖a i x‖^q≤1)→
        (∫⁻ x in (fullMaxBad F lam)ᶜ,ENNReal.ofReal ‖stageOutput S ξ a (packetCoefficient f) x‖)≤
        ENNReal.ofReal (C*lam^(1-1/r)*(1/8:ℝ)^ℓ*I.len):=by
  obtain ⟨C,hC,H⟩:=bad_same_time_pointwise q r hqr hr
  refine ⟨8192*C,by positivity,
    fun ρ S I hSep hTime F hF lam hlam ℓ hI f hf N ξ a hInc hBudget=>?_⟩
  let α:=1-1/r
  have hr0:0<r:=by linarith
  have hα:0<α:=sub_pos.mpr ((div_lt_one hr0).mpr (by linarith))
  have hα1:α≤1:=sub_le_self _ (div_nonneg zero_le_one hr0.le)
  have hpow:((2:ℝ)^ℓ)^α≤(2:ℝ)^ℓ:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num:(1:ℝ)≤2)) hα1
  have hpoint (x:ℝ):ENNReal.ofReal ‖stageOutput S ξ a (packetCoefficient f) x‖≤
      ENNReal.ofReal (C*lam^α*(2:ℝ)^ℓ)*ENNReal.ofReal (packetWeight 8 I.len I.center x):=by
    have h:=H ρ S I hSep hTime F hF lam hlam ℓ hI f hf ξ a x (hInc x) (hBudget x)
    change ‖stageOutput S ξ a (packetCoefficient f) x‖≤C*(lam*(2:ℝ)^ℓ)^α*packetWeight 8 I.len I.center x at h
    rw [Real.mul_rpow hlam.le (by positivity),←mul_assoc] at h
    rw [←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
      (packetWeight_nonneg _ I.len_pos _ _)))
  calc
    _≤∫⁻ x in (fullMaxBad F lam)ᶜ,ENNReal.ofReal (C*lam^α*(2:ℝ)^ℓ)*
        ENNReal.ofReal (packetWeight 8 I.len I.center x):=lintegral_mono hpoint
    _≤_:=by
      have hMeas:Measurable (fun x:ℝ=>ENNReal.ofReal (packetWeight 8 I.len I.center x)):=
        ENNReal.measurable_ofReal.comp (by unfold packetWeight;fun_prop)
      rw [lintegral_const_mul _ hMeas]
      refine (mul_le_mul_left' (badLayer_packet_tail hI) _).trans_eq ?_
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (1/8:ℝ)=2*(1/16) by norm_num,mul_pow]
      ring

/-- Decompose the actual bad packet collection by its time fibers,
then each finite family of dyadic times by its genuine stopping depth. -/
theorem actual_bad_collection_L1 (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),
      separated S→∀ F:Set ℝ,MeasurableSet F→volume F≠∞→∀lam>0,
      (∀ P∈S,P.time.cell⊆fullMaxBad F lam)→∀ f:TimeL2,restrictedInput f F→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀ i,Measurable (ξ i))→(∀ i,Measurable (a i))→
      (∀ x,StrictMono (fun i=>ξ i x))→(∀ x,∑ i:Fin N,‖a i x‖^q≤1)→
      (∫⁻ x in (fullMaxBad F lam)ᶜ,ENNReal.ofReal ‖stageOutput S ξ a (packetCoefficient f) x‖)
        ≤ENNReal.ofReal (C*lam^(-1/r))*volume F:=by
  classical
  obtain ⟨C,hC,H⟩:=bad_same_time_L1 q r hqr hr
  refine ⟨40*C,by positivity,fun ρ S hSep F hF hFfin lam hlam hAll f hf N ξ a hξ ha hInc hBudget=>?_⟩
  let D:=S.image MultiTile.time
  let V (I:Dyadic):Finset (MultiTile ρ):=S.filter (fun P=>P.time=I)
  let G:=fullMaxBad F lam
  have hG:=fullMaxBad_measure hFfin hlam
  have hGfin:volume G≠∞:=ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFfin) hG
  have hD (I:Dyadic)(hI:I∈D):I.cell⊆G:=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hI
    exact hAll P hP
  let depth (I:Dyadic):ℕ:=if hI:I∈D then Classical.choose (exists_badLayer hGfin (hD I hI)) else 0
  have hdepth (I:Dyadic)(hI:I∈D):badLayer F lam (depth I) I:=by
    unfold depth
    rw [dif_pos hI]
    exact Classical.choose_spec (exists_badLayer hGfin (hD I hI))
  have hOut(x:ℝ):stageOutput S ξ a (packetCoefficient f) x=
      ∑ I∈D,stageOutput (V I) ξ a (packetCoefficient f) x:=by
    unfold stageOutput D V
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun P hP=>mem_image_of_mem _ hP) _
  let α:=1-1/r
  have hpoint(x:ℝ):ENNReal.ofReal ‖stageOutput S ξ a (packetCoefficient f) x‖≤
      ∑ I∈D,ENNReal.ofReal ‖stageOutput (V I) ξ a (packetCoefficient f) x‖:=by
    rw [hOut,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  have hloc (I:Dyadic)(hI:I∈D):
      (∫⁻ x in Gᶜ,ENNReal.ofReal ‖stageOutput (V I) ξ a (packetCoefficient f) x‖)≤
      ENNReal.ofReal (C*lam^α*(1/8:ℝ)^(depth I)*I.len):=
    H ρ (V I) I (fun P hP Q hQ=>hSep P (mem_filter.mp hP).1 Q (mem_filter.mp hQ).1)
      (fun P hP=>(mem_filter.mp hP).2) F hF lam hlam _ (hdepth I hI) f hf ξ a hInc hBudget
  let K:=D.image depth
  let Dk(k:ℕ):Finset Dyadic:=D.filter (fun I=>depth I=k)
  have hS: (∑ I∈D,ENNReal.ofReal (C*lam^α*(1/8:ℝ)^(depth I)*I.len))≤
      ENNReal.ofReal (C*lam^α)*8*volume G:=by
    calc
      _=∑ k∈K,∑ I∈Dk k,ENNReal.ofReal (C*lam^α*(1/8:ℝ)^(depth I)*I.len):=by
        symm
        unfold K Dk
        exact Finset.sum_fiberwise_of_maps_to (fun I hI=>mem_image_of_mem _ hI) _
      _≤∑ k∈K,ENNReal.ofReal (C*lam^α*(1/8:ℝ)^k)*4*volume G:=by
        apply sum_le_sum
        intro k hk
        have hh (I:Dyadic)(hI:I∈Dk k):depth I=k:=(mem_filter.mp hI).2
        calc
          _=ENNReal.ofReal (C*lam^α*(1/8:ℝ)^k)*(∑ I∈Dk k,ENNReal.ofReal I.len):=by
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro I hI
            rw [hh I hI,ENNReal.ofReal_mul (by positivity)]
          _≤_:=by
            have hL:=badLayer_length_measure (F:=F) (lam:=lam) (ℓ:=k) (Dk k) (fun I hI=>by rw [←hh I hI];exact hdepth I (mem_filter.mp hI).1)
            exact (mul_le_mul_left' hL _).trans_eq (by ring)
      _≤_:=by
        have hfrac:(1/8:ℝ≥0∞)≤1/2:=by
          rw [one_div,one_div]
          exact ENNReal.inv_le_inv.mpr (by norm_num)
        have hgeom:(1-(1/8:ℝ≥0∞))⁻¹≤2:=by
          have h:=ENNReal.inv_le_inv.mpr (tsub_le_tsub_left hfrac (1:ℝ≥0∞))
          simpa only [one_div,ENNReal.one_sub_inv_two,inv_inv] using h
        have hfinite:(∑ k∈K,(1/8:ℝ≥0∞)^k)≤2:=by
          refine (ENNReal.sum_le_tsum _).trans ?_
          rw [ENNReal.tsum_geometric]
          exact hgeom
        have hcast:ENNReal.ofReal (1/8:ℝ)=(1/8:ℝ≥0∞):=by
          rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(8:ℝ)),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
        simp_rw [ENNReal.ofReal_mul (by positivity:0≤C*lam^α),ENNReal.ofReal_pow (by norm_num:0≤(1/8:ℝ)),hcast]
        rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum]
        refine (mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' hfinite _) _) _).trans_eq ?_
        ring
  calc
    _≤∫⁻ x in Gᶜ,∑ I∈D,ENNReal.ofReal ‖stageOutput (V I) ξ a (packetCoefficient f) x‖:=lintegral_mono hpoint
    _≤∑ I∈D,ENNReal.ofReal (C*lam^α*(1/8:ℝ)^(depth I)*I.len):=by
      rw [lintegral_finset_sum]
      · exact sum_le_sum hloc
      · intro I hI
        exact ENNReal.measurable_ofReal.comp ((stageOutput_measurable (V I) ξ a _ hξ ha).norm)
    _≤_:=hS.trans ((mul_le_mul_left' hG _).trans_eq (by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by positivity),←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      apply congrArg (fun z:ℝ=>ENNReal.ofReal z*volume F)
      have he:lam^α/lam=lam^(-1/r):=by
        calc
          _=lam^α/lam^(1:ℝ):=by rw [Real.rpow_one]
          _=lam^(α-1):=(Real.rpow_sub hlam α 1).symm
          _=_:=by congr 1;unfold α;ring
      calc
        C*lam^α*8*(5/lam)=40*C*(lam^α/lam):=by ring
        _=_:=by rw [he]))

end
end PlanarFourier.OST

