import PlanarFourier.OSTOverlapBlocks
import PlanarFourier.OSTSpectralBlockBounds

/- Canonical consolidated source component: PlanarFourier.OSTDemodulatedBlocks -/


namespace PlanarFourier.OST
open MeasureTheory Set Complex
open scoped Classical ENNReal SchwartzMap FourierTransform RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000

/-- Finite Schwartz sums evaluate pointwise; the pinned version's
    Schwartz API has only addition and scalar evaluation, so derive this. -/
lemma ost_realSchwartz_sum_apply {ι:Type*}(S:Finset ι)(f:ι→𝓢(ℝ,ℂ))(x:ℝ):
    (∑i∈S,f i) x=∑i∈S,f i x:=by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>simp only [Finset.sum_insert hi,SchwartzMap.add_apply,ih]

def demodTileRaw {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop)(u:ℝ):ℂ:=
  tileFourier P (u+T.freq)
lemma demodTile_support {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}(h:lOverlaps P T)
    {u:ℝ}(hu:demodTileRaw P T u≠0): 2/5*P.freq.len≤u∧u≤6*P.freq.len:=by
  have H:=mode_overlap_freq h
  have hEq:=P.lowerCenter_eq
  have hm:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
  have hM:(classM ρ:ℝ)≤3:=by exact_mod_cast (classM_bounds ρ).2
  have hS:|u+T.freq-P.freq.center|<13/25*P.freq.len:=by
    by_contra! hh
    exact hu (by simp [demodTileRaw,tileFourier,tileRoot_outside P hh])
  have hh:=abs_lt.mp hS
  constructor <;>nlinarith [hh.1,hh.2,H.1,H.2,hEq,
    mul_nonneg (sub_nonneg.mpr hm) P.freq.len_pos.le,mul_nonneg (sub_nonneg.mpr hM) P.freq.len_pos.le]
lemma demodTile_compact {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):
    HasCompactSupport (demodTileRaw P T):=by
  apply HasCompactSupport.intro (isCompact_Icc (a:=P.freq.center-T.freq-13/25*P.freq.len)
    (b:=P.freq.center-T.freq+13/25*P.freq.len))
  intro u hu
  have h:13/25*P.freq.len≤|u+T.freq-P.freq.center|:=by
    by_contra! hn
    apply hu
    have H:=abs_lt.mp hn
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  simp [demodTileRaw,tileFourier,tileRoot_outside P h]

def demodTileFrequency {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):𝓢(ℝ,ℂ):=
  schwartzCompactReal (demodTileRaw P T) ((tileFourier_smooth P).comp (by fun_prop)) (demodTile_compact P T)
lemma demodTileFrequency_apply {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop)(u:ℝ):
    demodTileFrequency P T u=tileFrequency P (u+T.freq):=rfl

lemma inverse_translate_real (s:𝓢(ℝ,ℂ))(T:ℝ)(x:ℝ):
    (𝓕⁻ (fun u=>s (u+T))) x=PlanarFourier.cis2pi (-T*x)*realInverseSchwartz s x:=by
  rw [realInverseSchwartz_coe,Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  change (∫u:ℝ,Complex.exp (↑ (2*Real.pi*⟪u,x⟫)*Complex.I) • s (u+T))=_
  let f:ℝ→ℂ:=fun u=>PlanarFourier.cis2pi (u*x)*s u
  have H:(fun u:ℝ=>Complex.exp (↑ (2*Real.pi*⟪u,x⟫)*Complex.I) • s (u+T))=
      fun u=>PlanarFourier.cis2pi (-T*x)*f (u+T):=by
    funext u
    have hi:inner ℝ u x=u*x:=by simp [RCLike.inner_apply,mul_comm]
    rw [hi,smul_eq_mul]
    change PlanarFourier.cis2pi (u*x)*s (u+T)=_
    unfold f
    rw [←mul_assoc,←PlanarFourier.cis2pi_add,show -T*x+(u+T)*x=u*x from by ring]
  rw [H,integral_const_mul,integral_add_right_eq_self]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  have hi:inner ℝ u x=u*x:=by simp [RCLike.inner_apply,mul_comm]
  rw [hi,smul_eq_mul]
  rfl

lemma demodTile_inverse {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop)(x:ℝ):
    realInverseSchwartz (demodTileFrequency P T) x=PlanarFourier.cis2pi (-T.freq*x)*tilePhysical P x:=by
  rw [realInverseSchwartz_coe]
  exact inverse_translate_real (tileFrequency P) T.freq x

def scaleTiles {ρ:TreeClass}(B:Finset (MultiTile ρ))(b:ℤ):Finset (MultiTile ρ):=
  B.filter (fun P=>P.freq.scale=b)

def demodBlock {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)
    (c:MultiTile ρ→ℂ)(b:ℤ):𝓢(ℝ,ℂ):=
  ∑P∈scaleTiles B b,c P • demodTileFrequency P T

lemma demodBlock_compact {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)
    (c:MultiTile ρ→ℂ)(b:ℤ):HasCompactSupport (⇑ (demodBlock B T c b)):=by
  unfold demodBlock
  induction scaleTiles B b using Finset.induction_on with
  | empty=>
      rw [Finset.sum_empty]
      change IsCompact (closure (Function.support (0:ℝ→ℂ)))
      have hs:Function.support (0:ℝ→ℂ)=∅:=by
        ext x
        simp [Function.mem_support]
      rw [hs,closure_empty]
      exact isCompact_empty
  | @insert P S hPS ih=>
      rw [Finset.sum_insert hPS]
      have ha:HasCompactSupport (fun x:ℝ=>c P • demodTileFrequency P T x):=
        (demodTile_compact P T).smul_left (f:=fun _:ℝ=>c P)
      change HasCompactSupport (fun x:ℝ=>c P • demodTileFrequency P T x+
        (∑Q∈S,c Q • demodTileFrequency Q T) x)
      exact ha.add ih
lemma demodBlock_support {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (ho:∀P∈B,lOverlaps P T)(c:MultiTile ρ→ℂ)(b:ℤ){u:ℝ}
    (hu:demodBlock B T c b u≠0):2/5*blockScale b≤u∧u≤6*blockScale b:=by
  by_contra h
  apply hu
  unfold demodBlock
  rw [ost_realSchwartz_sum_apply]
  apply Finset.sum_eq_zero
  intro P hP
  have hO:=ho P (Finset.mem_filter.mp hP).1
  have hLen:P.freq.len=blockScale b:=by unfold Dyadic.len blockScale;rw [(Finset.mem_filter.mp hP).2]
  have H:demodTileRaw P T u=0:=by
    by_contra H
    exact h (by simpa [hLen] using demodTile_support hO H)
  simp [demodTileFrequency_apply,show tileFrequency P (u+T.freq)=demodTileRaw P T u from rfl,H]
lemma demodBlock_low_support {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (ho:∀P∈B,lOverlaps P T)(c:MultiTile ρ→ℂ)(b:ℤ):
    ∀u,8*blockScale b< |u|→demodBlock B T c b u=0:=by
  intro u hu
  by_contra hn
  have H:=demodBlock_support ho c b hn
  rw [abs_of_nonneg (by linarith [blockScale_pos b,H.1])] at hu
  linarith [H.2,blockScale_pos b]
lemma demodBlock_high_support {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (ho:∀P∈B,lOverlaps P T)(c:MultiTile ρ→ℂ)(b:ℤ):
    ∀u,|u|<blockScale b/4→demodBlock B T c b u=0:=by
  intro u hu
  by_contra hn
  have H:=demodBlock_support ho c b hn
  rw [abs_of_nonneg (by linarith [blockScale_pos b,H.1])] at hu
  linarith [H.1,blockScale_pos b]

lemma demodBlock_inverse {ρ:TreeClass}(B:Finset (MultiTile ρ))(T:TreeTop)
    (c:MultiTile ρ→ℂ)(b:ℤ)(x:ℝ):
    realInverseSchwartz (demodBlock B T c b) x=
      PlanarFourier.cis2pi (-T.freq*x)*(∑P∈scaleTiles B b,c P*tilePhysical P x):=by
  unfold demodBlock realInverseSchwartz
  rw [map_sum,ost_realSchwartz_sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P hp=>?_ )
  rw [map_smul,SchwartzMap.smul_apply,smul_eq_mul]
  change c P*realInverseSchwartz (demodTileFrequency P T) x=_
  rw [demodTile_inverse];ring

lemma block_orthogonal_spectrum {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}
    (hsep:separated S)(hB:B⊆S)(ho:∀P∈B,lOverlaps P T)(c:MultiTile ρ→ℂ)
    {b d:ℤ}(hb:(scaleTiles B b).Nonempty)(hd:(scaleTiles B d).Nonempty)(hne:b≠d):
    Disjoint (Icc (2/5*blockScale b) (6*blockScale b))
      (Icc (2/5*blockScale d) (6*blockScale d)):=by
  obtain ⟨P,hP⟩:=hb
  obtain ⟨Q,hQ⟩:=hd
  have hP':P∈S:=hB (Finset.mem_filter.mp hP).1
  have hQ':Q∈S:=hB (Finset.mem_filter.mp hQ).1
  have hW:P.freq.len=blockScale b:=by simp [Dyadic.len,blockScale,(Finset.mem_filter.mp hP).2]
  have hV:Q.freq.len=blockScale d:=by simp [Dyadic.len,blockScale,(Finset.mem_filter.mp hQ).2]
  rw [←hW,←hV,Set.disjoint_left]
  intro u hu hv
  rcases lt_or_gt_of_ne hne with h|h
  · have hL:P.freq.len<Q.freq.len:=by rw [hW,hV,blockScale,blockScale];exact
      (zpow_lt_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr h
    have H: P.freq.len≤ (3/80:ℝ)*Q.freq.len:=(hsep Q hQ' P hP').1 hL
    linarith [H,hu.2,hv.1,Q.freq.len_pos]
  · have hL:Q.freq.len<P.freq.len:=by rw [hW,hV,blockScale,blockScale];exact
      (zpow_lt_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr h
    have H: Q.freq.len≤ (3/80:ℝ)*P.freq.len:=(hsep P hP' Q hQ').1 hL
    linarith [H,hv.2,hu.1,P.freq.len_pos]

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTBlockEnergy -/

namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal SchwartzMap FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2600000

lemma weighted_cauchy_real {α:Type}(F:Finset α)(u w:α→ℝ)(hw:∀i∈F,0≤w i):
    (∑i∈F,u i*w i)^2≤ (∑i∈F,w i)*(∑i∈F,u i^2*w i):=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq F (fun i=>Real.sqrt (w i)) (fun i=>u i*Real.sqrt (w i))
  calc
    _=(∑i∈F,Real.sqrt (w i)*(u i*Real.sqrt (w i)))^2:=by
      congr 1;refine Finset.sum_congr rfl (fun i hi=>?_)
      rw [show Real.sqrt (w i)*(u i*Real.sqrt (w i))=u i*(Real.sqrt (w i))^2 by ring,Real.sq_sqrt (hw i hi)]
    _≤_:=H.trans_eq (by
      congr 1
      · exact Finset.sum_congr rfl (fun i hi=>Real.sq_sqrt (hw i hi))
      · refine Finset.sum_congr rfl (fun i hi=>?_)
        rw [mul_pow,Real.sq_sqrt (hw i hi)])

lemma block_same_scale_time {ρ:TreeClass}{B:Finset (MultiTile ρ)}{b:ℤ}
    (P Q:MultiTile ρ)(hp:P∈scaleTiles B b)(hq:Q∈scaleTiles B b):P.time.scale=Q.time.scale:=by
  have hP: P.freq.scale=b:=(mem_filter.mp hp).2
  have hQ: Q.freq.scale=b:=(mem_filter.mp hq).2
  linarith [P.scale_eq,Q.scale_eq]

theorem actual_block_energy {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}
    (hsep:separated S)(hB:B⊆fullTree S T)(c:MultiTile ρ→ℂ)
    (A:ℝ)(hA:0<A)
    (hpacket:∀ρ:TreeClass,∀P:MultiTile ρ,∀x:ℝ,
      ‖tilePhysical P x‖≤A/(Real.sqrt P.time.len*(1+|x-P.time.center|/P.time.len)^4))
    (b:ℤ):
    realEnergy (realInverseSchwartz (demodBlock B T c b))≤
      16*A^2*(weightMass 4)^2*∑P∈scaleTiles B b,‖c P‖^2:=by
  let F:=scaleTiles B b
  let k:ℤ:= -1-b
  let L:ℝ:=(2:ℝ)^k
  have hL:0<L:=by unfold L;positivity
  have hS:=Real.sqrt_pos.2 hL
  have hscale:∀P∈F,P.time.scale=k:=by
    intro P hP
    have h:=P.scale_eq
    rw [(mem_filter.mp hP).2] at h
    unfold k;omega
  have hLen:∀P∈F,P.time.len=L:=fun P hP=>by rw [Dyadic.len,hscale P hP]
  have hFS:F⊆fullTree S T:=fun P hP=>hB (mem_filter.mp hP).1
  let w:=fun (P:MultiTile ρ) (x:ℝ)=>packetWeight 4 L P.time.center x
  have hw0:∀P x,0≤w P x:=fun P x=>packetWeight_nonneg 4 hL _ _
  have hRow:∀x:ℝ,∑P∈F,w P x≤16*weightMass 4:=by
    intro x
    have hEq:F.filter (fun P=>P.time.scale=k)=F:=Finset.filter_true_of_mem hscale
    have H:=tree_time_weight_row k x hsep hFS
    rw [hEq] at H
    unfold w
    norm_num [L,packetWeight,abs_sub_comm] at H ⊢
    exact H
  have hm:0≤weightMass 4:=weightMass_nonneg _
  let g:=realInverseSchwartz (demodBlock B T c b)
  have hpt:∀x:ℝ,‖g x‖^2≤ (A^2/L)*(16*weightMass 4)*∑P∈F,‖c P‖^2*w P x:=by
    intro x
    rw [show g x=PlanarFourier.cis2pi (-T.freq*x)*(∑P∈F,c P*tilePhysical P x) from demodBlock_inverse B T c b x,
      norm_mul,PlanarFourier.cis2pi_norm,one_mul]
    have H:‖∑P∈F,c P*tilePhysical P x‖≤ (A/Real.sqrt L)*(∑P∈F,‖c P‖*w P x):=by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun P hP=>?_ )
      rw [norm_mul]
      have H:=hpacket ρ P x
      rw [hLen P hP] at H
      have hh:=mul_le_mul_of_nonneg_left H (norm_nonneg (c P))
      refine hh.trans_eq ?_
      unfold w packetWeight
      field_simp [hS.ne',show 1+|x-P.time.center|/L≠0 by positivity];ring
    have H2:=pow_le_pow_left₀ (norm_nonneg _) H 2
    rw [mul_pow,div_pow,Real.sq_sqrt hL.le] at H2
    refine H2.trans ?_
    have HH:=weighted_cauchy_real F (fun P=>‖c P‖) (fun P=>w P x) (fun P _=>hw0 P x)
    have H3:=HH.trans (mul_le_mul_of_nonneg_right (hRow x)
      (Finset.sum_nonneg (fun P _=>mul_nonneg (sq_nonneg _) (hw0 P x))))
    exact (mul_le_mul_of_nonneg_left H3 (by positivity)).trans_eq (by ring)
  have hInt:Integrable (fun x:ℝ=>∑P∈F,‖c P‖^2*w P x) volume:=by
    apply integrable_finset_sum
    intro P hp
    exact (packetWeight_integrable (by norm_num) hL P.time.center).const_mul _
  have H:=integral_mono (schwartz_energy_int g) (hInt.const_mul ((A^2/L)*(16*weightMass 4))) hpt
  unfold realEnergy
  refine H.trans_eq ?_
  rw [integral_const_mul,integral_finset_sum _ (fun P _=>(packetWeight_integrable (by norm_num) hL P.time.center).const_mul _)]
  have hI (P:MultiTile ρ):(∫x:ℝ,‖c P‖^2*w P x)=‖c P‖^2*(L*weightMass 4):=by
    unfold w
    rw [integral_const_mul,packetWeight_integral 4 hL]
  simp_rw [hI]
  rw [←Finset.sum_mul]
  field_simp [hL.ne'];ring

lemma scale_partition_energy {ρ:TreeClass}(B:Finset (MultiTile ρ))(c:MultiTile ρ→ℂ):
    ∑b∈B.image (fun P=>P.freq.scale),∑P∈scaleTiles B b,‖c P‖^2=∑P∈B,‖c P‖^2:=
  Finset.sum_fiberwise_of_maps_to (fun P hP=>Finset.mem_image_of_mem (fun Q=>Q.freq.scale) hP) _

theorem overlap_blocks_energy_total {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{M:ℤ}
    (hsep:separated S)(hB:B⊆fullTree S T)(ho:∀P∈B,lOverlaps P T)(hT:T.admissible M)
    (c:MultiTile ρ→ℂ)(e:ℝ)(he:0≤e)(hC:energyBound S M (fun P=>‖c P‖^2) e):
    ∃ C:ℝ,0<C∧∑b∈B.image (fun P=>P.freq.scale),
      realEnergy (realInverseSchwartz (demodBlock B T c b))≤C*e^2*T.len:=by
  obtain ⟨A,hA,H⟩:=uniform_modelPacket_decay 4
  let K:ℝ:=16*A^2*(1+weightMass 4)^2
  have hK:0<K:=by unfold K;(have hw:=weightMass_nonneg 4; positivity)
  have hl:B⊆lTree S T:=fun P hp=>mem_lTree.mpr ⟨ (mem_fullTree.mp (hB hp)).1,
    (mem_fullTree.mp (hB hp)).2,ho P hp⟩
  have hsum:∑P∈B,‖c P‖^2≤e^2*T.len:=
    (Finset.sum_le_sum_of_subset_of_nonneg hl (fun _ _ _=>sq_nonneg _)).trans (hC _ hT)
  refine ⟨K,hK,?_⟩
  calc
    _≤∑b∈B.image (fun P=>P.freq.scale),K*∑P∈scaleTiles B b,‖c P‖^2:=by
      refine Finset.sum_le_sum (fun b hb=>?_ )
      refine (actual_block_energy hsep hB c A hA H b).trans ?_
      have HH:(weightMass 4)^2≤ (1+weightMass 4)^2:=by nlinarith [weightMass_nonneg 4]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HH (by positivity))
        (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    _=K*(∑P∈B,‖c P‖^2):=by rw [←Finset.mul_sum,scale_partition_energy]
    _≤_:=(mul_le_mul_of_nonneg_left hsum hK.le).trans_eq (by ring)

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTBlockSquareError -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2600000

def scaleDecay (n:ℤ):ℝ := (3/4:ℝ)^n.natAbs
lemma scaleDecay_pos (n:ℤ):0<scaleDecay n:=by unfold scaleDecay;positivity

lemma finiteScaleDecay_sum (F:Finset ℤ)(a:ℤ):∑k∈F,scaleDecay (k+a)≤8:=by
  let P:=F.filter (fun k=>0≤k+a)
  let N:=F.filter (fun k=>¬0≤k+a)
  let f:ℤ→ℕ:=fun k=>(k+a).natAbs
  have hinjP:Set.InjOn f P:=by
    intro k hk l hl h
    have hk':0≤k+a:=(mem_filter.mp hk).2
    have hl':0≤l+a:=(mem_filter.mp hl).2
    have H:=congrArg (fun n:ℕ=>(n:ℤ)) h
    simpa [f,Int.natAbs_of_nonneg hk',Int.natAbs_of_nonneg hl'] using H
  have hinjN:Set.InjOn f N:=by
    intro k hk l hl h
    have hk':k+a<0:=lt_of_not_ge (mem_filter.mp hk).2
    have hl':l+a<0:=lt_of_not_ge (mem_filter.mp hl).2
    have H:=congrArg (fun n:ℕ=>(n:ℤ)) h
    have Hk:((k+a).natAbs:ℤ)=-(k+a):=by omega
    have Hl:((l+a).natAbs:ℤ)=-(l+a):=by omega
    change ((k+a).natAbs:ℤ)=((l+a).natAbs:ℤ) at H
    rw [Hk,Hl] at H;omega
  have hsum (K:Finset ℤ)(hK:Set.InjOn f K):∑k∈K,scaleDecay (k+a)≤4:=by
    unfold scaleDecay
    change ∑ k∈K,(3/4:ℝ)^(f k)≤4
    rw [←Finset.sum_image hK]
    refine (Summable.sum_le_tsum (K.image f) (fun _ _=>by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num
  have H:=Finset.sum_filter_add_sum_filter_not F (fun k=>0≤k+a) (fun k=>scaleDecay (k+a))
  change (∑k∈P,scaleDecay (k+a))+(∑k∈N,scaleDecay (k+a))=_ at H
  linarith [hsum P hinjP,hsum N hinjN]

def spectralBlockError (s:𝓢(ℝ,ℂ))(k b:ℤ)(x:ℝ):ℂ:=
  (if k+b≤0 then realInverseSchwartz s x else 0)-dyadicMean k (realInverseSchwartz s) x

lemma spectralBlockError_meas (s:𝓢(ℝ,ℂ))(k b:ℤ):Measurable (spectralBlockError s k b):=by
  unfold spectralBlockError
  split_ifs <;> exact (by fun_prop : Measurable _).sub (dyadicMean_measurable k _)

lemma actual_spectral_error_energy (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s))(k b:ℤ)
    (hl:∀ξ,8*blockScale b< |ξ|→s ξ=0)
    (hh:∀ξ,|ξ|<blockScale b/4→s ξ=0):
    lineEnergy (spectralBlockError s k b)≤
      ENNReal.ofReal (((16*Real.pi)^2+80)*(scaleDecay (k+b))^2)*lineEnergy (realInverseSchwartz s):=by
  let m:=k+b
  let C:ℝ:=(16*Real.pi)^2+80
  have hC:0≤C:=by unfold C;positivity
  by_cases H:k+b≤0
  · have he:m=-(m.natAbs:ℤ):=by omega
    have hdec:(blockScale m)^2≤ (scaleDecay m)^2:=by
      unfold blockScale scaleDecay
      conv_lhs => rw [he,zpow_neg,zpow_natCast,←inv_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have heq:spectralBlockError s k b=(fun x=>realInverseSchwartz s x-dyadicMean k (realInverseSchwartz s) x):=by
      funext x
      simp only [spectralBlockError,if_pos H]
    rw [heq]
    change _≤ENNReal.ofReal (C*(scaleDecay m)^2)*_
    have hconst:(16*Real.pi)^2*(blockScale m)^2≤C*(scaleDecay m)^2:=
      (mul_le_mul_of_nonneg_left hdec (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity))
    exact (actual_block_low s hc k b hl).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hconst) _)
  · have he:m=(m.natAbs:ℤ):=by omega
    have hdec:(blockScale m)⁻¹≤ (scaleDecay m)^2:=by
      unfold blockScale scaleDecay
      conv_lhs=>rw [he,zpow_natCast,←inv_pow]
      have H':((1/2:ℝ)^m.natAbs)≤((3/4:ℝ)^2)^m.natAbs:=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [show ((3/4:ℝ)^m.natAbs)^2=((3/4:ℝ)^2)^m.natAbs by rw [←pow_mul,Nat.mul_comm,pow_mul]]
      simpa only [one_div] using H'
    have hHigh:=actual_block_high s hc k b ((lt_of_not_ge H).le) hh
    unfold lineEnergy at *
    simp_rw [spectralBlockError,if_neg H,zero_sub,norm_neg]
    refine hHigh.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
    exact (mul_le_mul_of_nonneg_left hdec (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (16*Real.pi)]) (by positivity))

lemma dyadicMean_sum_schwartz (F:Finset ℤ)(g:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(x:ℝ):
    dyadicMean k (fun y=>∑b∈F,g b y) x=∑b∈F,dyadicMean k (g b) x:=by
  unfold dyadicMean
  rw [integral_finset_sum _ (fun b _=>(g b).integrable.integrableOn),Finset.smul_sum]

def cutoffBlockSum (F:Finset ℤ)(g:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(x:ℝ):ℂ:=
  ∑ b∈F,if b+k≤0 then g b x else 0

def cutoffBlockError (F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(x:ℝ):ℂ:=
  cutoffBlockSum F (fun b=>realInverseSchwartz (s b)) k x-
    dyadicMean k (fun y=>∑ b∈F,realInverseSchwartz (s b) y) x
lemma cutoffBlockError_sum (F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(x:ℝ):
    cutoffBlockError F s k x=∑ b∈F,spectralBlockError (s b) k b x:=by
  unfold cutoffBlockError cutoffBlockSum spectralBlockError
  rw [dyadicMean_sum_schwartz,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun b _=>by rw [add_comm b k])

lemma squareError_weighted (F:Finset ℤ)(f:ℤ→ℂ)(k:ℤ):
    ‖∑b∈F,f b‖^2≤8*∑b∈F,‖f b‖^2/scaleDecay (k+b):=by
  let w:=fun b:ℤ=>scaleDecay (k+b)
  have hw:∀b,0<w b:=fun b=>scaleDecay_pos _
  have hC:=weighted_cauchy_real F (fun b=>‖f b‖/w b) w (fun b _=>(hw b).le)
  have hf:∀b∈F,(‖f b‖/w b)*w b=‖f b‖:=fun b _=>div_mul_cancel₀ _ (hw b).ne'
  have hg:∀b∈F,(‖f b‖/w b)^2*w b=‖f b‖^2/w b:=by
    intro b hb
    field_simp [(hw b).ne'] <;> ring
  rw [Finset.sum_congr rfl hf,Finset.sum_congr rfl hg] at hC
  have hW:(∑b∈F,w b)≤8:=by simpa [w,add_comm] using finiteScaleDecay_sum F k
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hC.trans (mul_le_mul_of_nonneg_right hW
      (Finset.sum_nonneg (fun b _=>div_nonneg (sq_nonneg _) (hw b).le))))

/-- Actual finite telescoping cutoffs versus genuine dyadic martingale
averages. The dyadic scale convolution is summable uniformly in both
finite index sets. -/
theorem actual_cutoff_square_error (F K:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))
    (hc:∀b∈F,HasCompactSupport (⇑ (s b)))
    (hl:∀b∈F,∀ξ,8*blockScale b< |ξ|→s b ξ=0)
    (hh:∀b∈F,∀ξ,|ξ|<blockScale b/4→s b ξ=0):
    ∑ k∈K,lineEnergy (cutoffBlockError F s k)≤
      ENNReal.ofReal (64*((16*Real.pi)^2+80))*
        ∑b∈F,lineEnergy (realInverseSchwartz (s b)):=by
  let C:ℝ:=(16*Real.pi)^2+80
  have hC:0≤C:=by unfold C;positivity
  let W:=fun k b:ℤ=>scaleDecay (k+b)
  let e:=fun b:ℤ=>lineEnergy (realInverseSchwartz (s b))
  have H (k:ℤ):lineEnergy (cutoffBlockError F s k)≤
      ENNReal.ofReal (8*C)*∑b∈F,ENNReal.ofReal (W k b)*e b:=by
    unfold lineEnergy
    have hpt:∀x,ENNReal.ofReal (‖cutoffBlockError F s k x‖^2)≤
      ENNReal.ofReal 8*∑b∈F,ENNReal.ofReal ((‖spectralBlockError (s b) k b x‖^2)/(W k b)):=by
      intro x
      rw [cutoffBlockError_sum,←ENNReal.ofReal_sum_of_nonneg (fun b _=>by (have hw:=scaleDecay_pos (k+b); positivity)),
        ←ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (squareError_weighted F (fun b=>spectralBlockError (s b) k b x) k)
    refine (lintegral_mono hpt).trans ?_
    let U:=fun b:ℤ=>fun x:ℝ=>ENNReal.ofReal (‖spectralBlockError (s b) k b x‖^2/W k b)
    have hUm:∀b:ℤ,Measurable (U b):=fun b=>ENNReal.measurable_ofReal.comp
      ((spectralBlockError_meas (s b) k b).norm.pow_const 2 |>.div_const (W k b))
    change (∫⁻x,ENNReal.ofReal 8*∑b∈F,U b x)≤_
    rw [lintegral_const_mul _ (Finset.measurable_sum F (fun b _=>hUm b)),
      lintegral_finset_sum F (fun b _=>hUm b)]
    have hB:∀b∈F,(∫⁻x,ENNReal.ofReal (‖spectralBlockError (s b) k b x‖^2/W k b))≤
        ENNReal.ofReal C*(ENNReal.ofReal (W k b)*e b):=by
      intro b hb
      have hw:0<W k b:=scaleDecay_pos _
      simp_rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hw.le)]
      have hm:Measurable (fun x:ℝ=>ENNReal.ofReal (‖spectralBlockError (s b) k b x‖^2)):=
        ENNReal.measurable_ofReal.comp ((spectralBlockError_meas (s b) k b).norm.pow_const 2)
      rw [lintegral_const_mul (μ:=(volume:Measure ℝ)) (ENNReal.ofReal ((W k b)⁻¹)) hm]
      have he:=actual_spectral_error_energy (s b) (hc b hb) k b (hl b hb) (hh b hb)
      change lineEnergy (spectralBlockError (s b) k b)≤ENNReal.ofReal (C*(W k b)^2)*e b at he
      refine (mul_le_mul_left' he _).trans_eq ?_
      calc
        _=ENNReal.ofReal ((W k b)⁻¹*(C*(W k b)^2))*e b:=by
          rw [←mul_assoc,←ENNReal.ofReal_mul (inv_nonneg.mpr hw.le)]
        _=ENNReal.ofReal (C*W k b)*e b:=by
          congr 2
          field_simp [hw.ne'] <;> ring
        _=_:=by rw [ENNReal.ofReal_mul hC,mul_assoc]
    refine (mul_le_mul_left' (Finset.sum_le_sum hB) _).trans_eq ?_
    rw [←Finset.mul_sum,←mul_assoc,←ENNReal.ofReal_mul (by norm_num)]
  calc
    _≤∑k∈K,ENNReal.ofReal (8*C)*∑b∈F,ENNReal.ofReal (W k b)*e b:=Finset.sum_le_sum (fun k _=>H k)
    _=ENNReal.ofReal (8*C)*∑b∈F,(∑k∈K,ENNReal.ofReal (W k b))*e b:=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1;refine Finset.sum_congr rfl (fun b hb=>?_);rw [Finset.sum_mul]
    _≤ENNReal.ofReal (8*C)*∑b∈F,ENNReal.ofReal 8*e b:=by
      apply mul_le_mul_left'
      refine Finset.sum_le_sum (fun b hb=>mul_le_mul_right' ?_ _)
      rw [←ENNReal.ofReal_sum_of_nonneg (fun k _=>(scaleDecay_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (finiteScaleDecay_sum K b)
    _=_:=by
      rw [←Finset.mul_sum,←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      congr 2
      unfold C
      ring

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTVariationError -/

namespace PlanarFourier.OST
open MeasureTheory Set Finset R256.Actual
open scoped Classical ENNReal SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2600000

lemma ordered_sample_sum_le {n N:ℕ}(π:Fin (n+1)→ℕ)(hπ:StrictMono π)
    (hN:∀i,π i≤N)(f:ℕ→ℝ)(hf:∀i,0≤f i):
    (∑i:Fin n,f (π i.castSucc))≤∑j∈Finset.range (N+1),f j:=by
  let F:Finset ℕ:=Finset.univ.image (fun i:Fin n=>π i.castSucc)
  have hinj:Function.Injective (fun i:Fin n=>π i.castSucc):=
    hπ.injective.comp (Fin.castSucc_injective n)
  have hsub:F⊆range (N+1):=by
    intro j hj
    obtain ⟨i,_,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hN i.castSucc))
  rw [←Finset.sum_image (fun _ _ _ _ h=>hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hf _)
lemma ordered_sample_succ_sum_le {n N:ℕ}(π:Fin (n+1)→ℕ)(hπ:StrictMono π)
    (hN:∀i,π i≤N)(f:ℕ→ℝ)(hf:∀i,0≤f i):
    (∑i:Fin n,f (π i.succ))≤∑j∈Finset.range (N+1),f j:=by
  let F:Finset ℕ:=Finset.univ.image (fun i:Fin n=>π i.succ)
  have hinj:Function.Injective (fun i:Fin n=>π i.succ):=
    hπ.injective.comp (Fin.succ_injective n)
  have hsub:F⊆range (N+1):=by
    intro j hj
    obtain ⟨i,_,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hN i.succ))
  rw [←Finset.sum_image (fun _ _ _ _ h=>hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hf _)

lemma partition_square_sum_error (r:ℝ)(hr:2<r)(e:ℕ→ℂ){N n:ℕ}
    (π:Fin (n+1)→ℕ)(hπ:StrictMono π)(hN:∀i,π i≤N):
    (rPartition r e π)^2≤ENNReal.ofReal (4*∑j∈range (N+1),‖e j‖^2):=by
  refine (pow_le_pow_left' (rPartition_antitone e π (by norm_num:0<(2:ℝ)) hr.le) 2).trans ?_
  let H:=∑i:Fin n,increment e π i ^(2:ℝ)
  have hH:0≤H:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  change (ENNReal.ofReal (H^(1/(2:ℝ))))^2≤_
  rw [←ENNReal.ofReal_pow (Real.rpow_nonneg hH _),←Real.rpow_natCast,←Real.rpow_mul hH,
    show (1/(2:ℝ))*(2:ℕ)=1 by norm_num,Real.rpow_one]
  apply ENNReal.ofReal_le_ofReal
  unfold H
  simp only [Real.rpow_two]
  have H1:∀i:Fin n,(increment e π i)^2≤2*(‖e (π i.succ)‖^2+‖e (π i.castSucc)‖^2):=by
    intro i
    unfold increment
    have H:=pow_le_pow_left₀ (norm_nonneg (e (π i.succ)-e (π i.castSucc)))
      (norm_sub_le (e (π i.succ)) (e (π i.castSucc))) 2
    exact H.trans (by nlinarith [sq_nonneg (‖e (π i.succ)‖-‖e (π i.castSucc)‖)])
  have h1:=ordered_sample_sum_le π hπ hN (fun j=>‖e j‖^2) (fun _=>sq_nonneg _)
  have h2:=ordered_sample_succ_sum_le π hπ hN (fun j=>‖e j‖^2) (fun _=>sq_nonneg _)
  calc
    _≤∑i:Fin n,2*(‖e (π i.succ)‖^2+‖e (π i.castSucc)‖^2):=Finset.sum_le_sum (fun i _=>H1 i)
    _≤_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib];linarith

lemma rpow_two_partition (r:ℝ)(hr:0<r)(m:ℕ→ℂ){n:ℕ}(π:Fin (n+1)→ℕ):
    (rPartition r m π)^2=ENNReal.ofReal ((∑i:Fin n,increment m π i^r)^(2/r)):=by
  let A:=∑i:Fin n,increment m π i^r
  have hA:0≤A:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  unfold rPartition
  rw [←ENNReal.ofReal_pow (Real.rpow_nonneg hA _),←Real.rpow_natCast,←Real.rpow_mul hA]
  congr 2;push_cast;ring

lemma rPartition_square_add (r:ℝ)(hr:2<r)(m e:ℕ→ℂ){n:ℕ}(π:Fin (n+1)→ℕ):
    (rPartition r (fun j=>m j+e j) π)^2≤
      8*((rPartition r m π)^2+(rPartition r e π)^2):=by
  let A:ℝ:=∑i:Fin n,increment m π i^r
  let B:ℝ:=∑i:Fin n,increment e π i^r
  let C:ℝ:=∑i:Fin n,increment (fun j=>m j+e j) π i^r
  have hA:0≤A:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  have hB:0≤B:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  have hr0:0<r:=by linarith
  have H:C≤ (2:ℝ)^r*(A+B):=by
    unfold C A B
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _=>?_ )
    let a:=increment m π i
    let b:=increment e π i
    have ha:0≤a:=norm_nonneg _
    have hb:0≤b:=norm_nonneg _
    have hinc:increment (fun j=>m j+e j) π i≤2*max a b:=by
      unfold increment
      rw [show m (π i.succ)+e (π i.succ)-(m (π i.castSucc)+e (π i.castSucc))=
        (m (π i.succ)-m (π i.castSucc))+(e (π i.succ)-e (π i.castSucc)) from by abel]
      refine (norm_add_le _ _).trans ?_
      change a+b≤2*max a b
      linarith [le_max_left a b,le_max_right a b]
    refine (Real.rpow_le_rpow (norm_nonneg _) hinc hr0.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
    rcases le_total a b with h|h
    · rw [max_eq_right h];linarith [Real.rpow_nonneg ha r]
    · rw [max_eq_left h];linarith [Real.rpow_nonneg hb r]
  simp_rw [rpow_two_partition r hr0]
  rw [←ENNReal.ofReal_add (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
    show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  change C^(2/r)≤8*(A^(2/r)+B^(2/r))
  have hs:0≤2/r:=by positivity
  have hs1:2/r≤1:=(div_le_one₀ hr0).mpr hr.le
  refine (Real.rpow_le_rpow hC H hs).trans ?_
  rw [Real.mul_rpow (by positivity) (add_nonneg hA hB),←Real.rpow_mul (by norm_num:0≤ (2:ℝ)),
    show r*(2/r)=2 by field_simp [hr0.ne'],Real.rpow_two]
  have HH:A+B≤2*max A B:=by linarith [le_max_left A B,le_max_right A B]
  have HK: (A+B)^(2/r)≤2*(A^(2/r)+B^(2/r)):=by
    refine (Real.rpow_le_rpow (add_nonneg hA hB) HH hs).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hA)]
    have H2:(2:ℝ)^(2/r)≤2:=(Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1).trans_eq (Real.rpow_one _)
    refine (mul_le_mul_of_nonneg_right H2 (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases le_total A B with h|h
    · rw [max_eq_right h];linarith [Real.rpow_nonneg hA (2/r)]
    · rw [max_eq_left h];linarith [Real.rpow_nonneg hB (2/r)]
  linarith

lemma finite_actual_variation_error (r:ℝ)(hr:2<r)(m e:ℕ→ℂ)(N:ℕ):
    (variationRUpTo r (fun j=>m j+e j) N)^2≤
      8*(variationRUpTo r m N)^2+ENNReal.ofReal (32*∑j∈range (N+1),‖e j‖^2):=by
  have HP:∀n:ℕ,∀π:Fin (n+1)→ℕ,StrictMono π→ (∀i,π i≤N)→
      rPartition r (fun j=>m j+e j) π ^2≤
      8*(variationRUpTo r m N)^2+ENNReal.ofReal (32*∑j∈range (N+1),‖e j‖^2):=by
    intro n π hπ hN
    have hm:rPartition r m π≤variationRUpTo r m N:=by
      unfold variationRUpTo
      exact le_iSup_of_le n (le_iSup_of_le π (by simp [hπ,hN]))
    have he:=partition_square_sum_error r hr e π hπ hN
    refine (rPartition_square_add r hr m e π).trans ?_
    refine (mul_le_mul_left' (add_le_add (pow_le_pow_left' hm 2) he) 8).trans_eq ?_
    rw [mul_add,show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    congr 1;ring
  have hroot:variationRUpTo r (fun j=>m j+e j) N≤
      (8*(variationRUpTo r m N)^2+ENNReal.ofReal (32*∑j∈range (N+1),‖e j‖^2))^(1/(2:ℝ)):=by
    unfold variationRUpTo
    refine iSup_le (fun n=>iSup_le (fun π=>?_))
    split_ifs with h
    · have H:=ENNReal.rpow_le_rpow (HP n π h.1 h.2) (by norm_num:0≤1/(2:ℝ))
      have hleft (z:ℝ≥0∞):(z^(2:ℕ))^(1/(2:ℝ))=z:=by
        rw [←ENNReal.rpow_natCast_mul]
        have he:((2:ℕ):ℝ)*(1/(2:ℝ))=1:=by norm_num
        rw [he,ENNReal.rpow_one]
      rw [hleft] at H
      exact H
    · exact zero_le _
  have H:=pow_le_pow_left' hroot 2
  have hright (z:ℝ≥0∞):(z^(1/(2:ℝ)))^(2:ℕ)=z:=by
    rw [←ENNReal.rpow_mul_natCast]
    have he:(1/(2:ℝ))*((2:ℕ):ℝ)=1:=by norm_num
    rw [he,ENNReal.rpow_one]
  rw [hright] at H
  exact H

lemma finite_variation_integrable_bound (r:ℝ)(hr:2<r)(m:ℕ→ℂ)(N:ℕ):
    variationRUpTo r m N≤ENNReal.ofReal (2*∑j∈range (N+1),‖m j‖):=by
  unfold variationRUpTo
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with h
  · refine (rPartition_antitone m π (by norm_num:0<(1:ℝ)) (by linarith)).trans ?_
    unfold rPartition
    simp only [Real.rpow_one,div_one]
    apply ENNReal.ofReal_le_ofReal
    have h1:=ordered_sample_sum_le π h.1 h.2 (fun j=>‖m j‖) (fun _=>norm_nonneg _)
    have h2:=ordered_sample_succ_sum_le π h.1 h.2 (fun j=>‖m j‖) (fun _=>norm_nonneg _)
    refine (Finset.sum_le_sum (fun i _=>norm_sub_le (m (π i.succ)) (m (π i.castSucc)))).trans ?_
    rw [Finset.sum_add_distrib];linarith
  · exact zero_le _

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTCutoffVariationL2 -/

namespace PlanarFourier.OST
open MeasureTheory Set Finset R256.Actual
open scoped Classical ENNReal SchwartzMap BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 8000000

def finiteCutoffVariation (r:ℝ)(F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(N:ℕ)(x:ℝ):ℝ≥0∞:=
  variationRUpTo r (fun j=>cutoffBlockSum F (fun b=>realInverseSchwartz (s b)) (k-j) x) N
def cutoffVariationReal (r:ℝ)(F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(N:ℕ)(x:ℝ):ℝ:=
  (finiteCutoffVariation r F s k N x).toReal
lemma cutoffVariationReal_nonneg (r:ℝ)(F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(N:ℕ)(x:ℝ):
    0≤cutoffVariationReal r F s k N x:=ENNReal.toReal_nonneg
lemma cutoffBlockSum_measurable (F:Finset ℤ)(g:ℤ→𝓢(ℝ,ℂ))(k:ℤ):Measurable (cutoffBlockSum F g k):=by
  unfold cutoffBlockSum
  apply Finset.measurable_sum
  intro b hb
  split_ifs <;> [exact (g b).continuous.measurable;exact measurable_const]
lemma finiteCutoffVariation_measurable (r:ℝ)(F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(N:ℕ):
    Measurable (finiteCutoffVariation r F s k N):=by
  unfold finiteCutoffVariation
  exact measurable_variationRUpTo r
    (fun j=>cutoffBlockSum F (fun b=>realInverseSchwartz (s b)) (k-(j:ℤ)))
    (fun j=>cutoffBlockSum_measurable F _ (k-(j:ℤ))) N
lemma cutoffVariationReal_measurable (r:ℝ)(F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(N:ℕ):
    Measurable (cutoffVariationReal r F s k N):=
  ENNReal.measurable_toReal.comp (finiteCutoffVariation_measurable r F s k N)
lemma finiteCutoffVariation_ne_top {r:ℝ}(hr:2<r)(F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(N:ℕ)(x:ℝ):
    finiteCutoffVariation r F s k N x≠∞:=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (finite_variation_integrable_bound r hr _ N)
lemma cutoffVariationReal_integrable {r:ℝ}(hr:2<r)(F:Finset ℤ)(s:ℤ→𝓢(ℝ,ℂ))(k:ℤ)(N:ℕ):
    Integrable (cutoffVariationReal r F s k N) volume:=by
  let g:=fun b=>realInverseSchwartz (s b)
  let f:=fun x:ℝ=>2*∑j∈range (N+1),‖cutoffBlockSum F g (k-(j:ℤ)) x‖
  have hg:∀l:ℤ,Integrable (cutoffBlockSum F g l) volume:=by
    intro l
    unfold cutoffBlockSum
    apply integrable_finset_sum
    intro b hb
    split_ifs <;> [exact (g b).integrable;exact integrable_zero _ _ _]
  have hf:Integrable f volume:=by
    unfold f
    exact (integrable_finset_sum (range (N+1)) (fun (j:ℕ) _=>(hg (k-(j:ℤ))).norm)).const_mul 2
  have hpt:∀x,‖cutoffVariationReal r F s k N x‖≤f x:=by
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (cutoffVariationReal_nonneg ..)]
    have hpt':finiteCutoffVariation r F s k N x≤ENNReal.ofReal (f x):=
      finite_variation_integrable_bound r hr (fun j=>cutoffBlockSum F g (k-j) x) N
    have HH:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hpt'
    rw [ENNReal.toReal_ofReal (by unfold f;positivity)] at HH
    exact HH
  exact hf.mono' (cutoffVariationReal_measurable r F s k N).aestronglyMeasurable (Eventually.of_forall hpt)

lemma totalSpectrum_energy {F:Finset ℤ}(s:ℤ→𝓢(ℝ,ℂ))
    (hsep:∀b∈F,∀d∈F,b≠d→∀ξ,s b ξ=0∨s d ξ=0):
    realEnergy (∑b∈F,realInverseSchwartz (s b))=
      ∑b∈F,realEnergy (realInverseSchwartz (s b)):=by
  let S:𝓢(ℝ,ℂ):=∑b∈F,s b
  have h0:realInverseSchwartz S=∑b∈F,realInverseSchwartz (s b):=by unfold realInverseSchwartz S;rw [map_sum]
  have hF:(∑b∈F,(⇑(realInverseSchwartz (s b)):ℝ→ℂ))=⇑(realInverseSchwartz S):=by
    funext x
    rw [h0,ost_realSchwartz_sum_apply,Finset.sum_apply]
  unfold realEnergy
  rw [hF,realSchwartz_inverse_energy]
  simp_rw [realSchwartz_inverse_energy]
  rw [←integral_finset_sum _ (fun b _=>schwartz_energy_int (s b))]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold S
  rw [ost_realSchwartz_sum_apply]
  by_cases h:∃b∈F,s b ξ≠0
  · obtain ⟨b,hb,hbn⟩:=h
    have hzero:∀d∈F,d≠b→s d ξ=0:=fun d hd hn=>(hsep d hd b hb hn ξ).resolve_right hbn
    rw [Finset.sum_eq_single b (fun d hd hn=>hzero d hd hn) (fun h=>False.elim (h hb)),
        Finset.sum_eq_single b (fun d hd hn=>by rw [hzero d hd hn,norm_zero,zero_pow (by norm_num:2≠0)])
          (fun h=>False.elim (h hb))]
  · have hzero:∀b∈F,s b ξ=0:=fun b hb=>by by_contra hn;exact h ⟨b,hb,hn⟩
    rw [Finset.sum_eq_zero hzero,Finset.sum_eq_zero (fun b hb=>by simp [hzero b hb])]
    norm_num

/-- Actual L² variation for finite genuine frequency cutoffs via
a direct dyadic averaging comparison and R256's proved martingale bound. -/
theorem actual_finite_cutoff_variation_L2 (r:ℝ)(hr:2<r):
    ∃ C:ℝ,0<C∧∀F:Finset ℤ,∀s:ℤ→𝓢(ℝ,ℂ),∀k:ℤ,∀N:ℕ,
    (∀b∈F,HasCompactSupport (⇑ (s b)))→
    (∀b∈F,∀ξ,8*blockScale b< |ξ|→s b ξ=0)→
    (∀b∈F,∀ξ,|ξ|<blockScale b/4→s b ξ=0)→
    (∀b∈F,∀d∈F,b≠d→∀ξ,s b ξ=0∨s d ξ=0)→
    (∫⁻x,ENNReal.ofReal ((cutoffVariationReal r F s k N x)^2))≤
      ENNReal.ofReal C*∑b∈F,lineEnergy (realInverseSchwartz (s b)):=by
  let C1:ℝ:=(atomVariationConstant r)^2*binaryCriticalD
  let C2:ℝ:=64*((16*Real.pi)^2+80)
  let C:ℝ:=8*C1+32*C2
  have hC1:0≤C1:=by unfold C1;(have hpos0:=binaryCriticalD_nonneg; positivity)
  have hC2:0<C2:=by unfold C2;positivity
  refine ⟨C,by unfold C;positivity,?_⟩
  intro F s k N hc hl hh hsep
  let G:𝓢(ℝ,ℂ):=∑b∈F,realInverseSchwartz (s b)
  have hG:(⇑G:ℝ→ℂ)=fun x=>∑b∈F,realInverseSchwartz (s b) x:=by
    funext x;unfold G;rw [ost_realSchwartz_sum_apply]
  let m:=fun (j:ℕ)(x:ℝ)=>dyadicMean (k-j) G x
  let e:=fun (j:ℕ)(x:ℝ)=>cutoffBlockError F s (k-j) x
  have hEq:∀(j:ℕ)(x:ℝ),cutoffBlockSum F (fun b=>realInverseSchwartz (s b)) (k-(j:ℤ)) x=m j x+e j x:=by
    intro j x
    unfold m e cutoffBlockError
    rw [hG];abel
  have H:∀x,ENNReal.ofReal ((cutoffVariationReal r F s k N x)^2)≤
      8*dyadicVariationSq r k N G x+ENNReal.ofReal (32*∑j∈range (N+1),‖e j x‖^2):=by
    intro x
    unfold cutoffVariationReal
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (finiteCutoffVariation_ne_top hr F s k N x)]
    unfold finiteCutoffVariation
    simp_rw [hEq]
    exact finite_actual_variation_error r hr (fun j=>m j x) (fun j=>e j x) N
  have h1:=actual_dyadic_variation r hr k N G (G.memLp 2 volume)
  have hGEn:lineEnergy G=∑b∈F,lineEnergy (realInverseSchwartz (s b)):=by
    rw [lineEnergy_schwartz G]
    have hEn:=totalSpectrum_energy (F:=F) s hsep
    have hsumG:(∑b∈F,(⇑(realInverseSchwartz (s b)):ℝ→ℂ))=⇑G:=by
      funext x
      rw [Finset.sum_apply,hG]
    rw [hsumG] at hEn
    rw [hEn,ENNReal.ofReal_sum_of_nonneg
      (fun b _=>schwartz_energy_nonneg (realInverseSchwartz (s b)))]
    exact Finset.sum_congr rfl (fun b _=>(lineEnergy_schwartz (realInverseSchwartz (s b))).symm)
  let K:Finset ℤ:=(range (N+1)).image (fun j:ℕ=>k-(j:ℤ))
  have hinj:Function.Injective (fun j:ℕ=>k-(j:ℤ)):=by
    intro i j hij
    change k-(i:ℤ)=k-(j:ℤ) at hij
    have he:(i:ℤ)=(j:ℤ):=by linarith
    exact_mod_cast he
  have h2:=actual_cutoff_square_error F K s hc hl hh
  rw [Finset.sum_image (fun i _ j _ hij=>hinj hij)] at h2
  calc
    _≤∫⁻x,8*dyadicVariationSq r k N G x+ENNReal.ofReal (32*∑j∈range (N+1),‖e j x‖^2):=lintegral_mono H
    _=8*(∫⁻x,dyadicVariationSq r k N G x)+ENNReal.ofReal 32*
        ∑j∈range (N+1),lineEnergy (e j):=by
      rw [lintegral_add_left ((dyadicVariationSq_measurable r k N G).const_mul _) _,lintegral_const_mul _ (dyadicVariationSq_measurable r k N G)]
      have hme:∀j:ℕ,Measurable (e j):=by
        intro j
        have heq:e j=(fun x=>∑b∈F,spectralBlockError (s b) (k-(j:ℤ)) b x):=by
          funext x
          exact cutoffBlockError_sum F s (k-(j:ℤ)) x
        rw [heq]
        exact Finset.measurable_sum _ (fun b _=>spectralBlockError_meas (s b) _ _)
      simp_rw [ENNReal.ofReal_mul (by norm_num:0≤ (32:ℝ)),ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
      have hu:∀j:ℕ,Measurable (fun x:ℝ=>ENNReal.ofReal (‖e j x‖^2)):=fun j=>
        ENNReal.measurable_ofReal.comp ((hme j).norm.pow_const 2)
      rw [lintegral_const_mul _ (Finset.measurable_sum (range (N+1)) (fun j _=>hu j)),
        lintegral_finset_sum _ (fun j _=>hu j)] <;> rfl
    _≤8*(ENNReal.ofReal C1*∑b∈F,lineEnergy (realInverseSchwartz (s b)))+
        ENNReal.ofReal 32*(ENNReal.ofReal C2*∑b∈F,lineEnergy (realInverseSchwartz (s b))):=by
      apply add_le_add
      · exact mul_le_mul_left' (h1.trans_eq (by rw [←hGEn];rfl)) _
      · exact mul_le_mul_left' h2 _
    _=_:=by
      rw [←mul_assoc,←mul_assoc,←add_mul,show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num,
        ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by norm_num),
        ←ENNReal.ofReal_add (mul_nonneg (by norm_num) hC1) (mul_nonneg (by norm_num) hC2.le)]

end
end PlanarFourier.OST

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.OST.ost_realSchwartz_sum_apply
#print axioms PlanarFourier.OST.demodTile_support
#print axioms PlanarFourier.OST.demodTile_compact
#print axioms PlanarFourier.OST.demodTileFrequency_apply
#print axioms PlanarFourier.OST.inverse_translate_real
#print axioms PlanarFourier.OST.demodTile_inverse
#print axioms PlanarFourier.OST.demodBlock_compact
#print axioms PlanarFourier.OST.demodBlock_support
#print axioms PlanarFourier.OST.demodBlock_low_support
#print axioms PlanarFourier.OST.demodBlock_high_support
#print axioms PlanarFourier.OST.demodBlock_inverse
#print axioms PlanarFourier.OST.block_orthogonal_spectrum
#print axioms PlanarFourier.OST.weighted_cauchy_real
#print axioms PlanarFourier.OST.block_same_scale_time
#print axioms PlanarFourier.OST.actual_block_energy
#print axioms PlanarFourier.OST.scale_partition_energy
#print axioms PlanarFourier.OST.overlap_blocks_energy_total
#print axioms PlanarFourier.OST.scaleDecay_pos
#print axioms PlanarFourier.OST.finiteScaleDecay_sum
#print axioms PlanarFourier.OST.spectralBlockError_meas
#print axioms PlanarFourier.OST.actual_spectral_error_energy
#print axioms PlanarFourier.OST.dyadicMean_sum_schwartz
#print axioms PlanarFourier.OST.cutoffBlockError_sum
#print axioms PlanarFourier.OST.squareError_weighted
#print axioms PlanarFourier.OST.actual_cutoff_square_error
#print axioms PlanarFourier.OST.ordered_sample_sum_le
#print axioms PlanarFourier.OST.ordered_sample_succ_sum_le
#print axioms PlanarFourier.OST.partition_square_sum_error
#print axioms PlanarFourier.OST.rpow_two_partition
#print axioms PlanarFourier.OST.rPartition_square_add
#print axioms PlanarFourier.OST.finite_actual_variation_error
#print axioms PlanarFourier.OST.finite_variation_integrable_bound
#print axioms PlanarFourier.OST.cutoffVariationReal_nonneg
#print axioms PlanarFourier.OST.cutoffBlockSum_measurable
#print axioms PlanarFourier.OST.finiteCutoffVariation_measurable
#print axioms PlanarFourier.OST.cutoffVariationReal_measurable
#print axioms PlanarFourier.OST.finiteCutoffVariation_ne_top
#print axioms PlanarFourier.OST.cutoffVariationReal_integrable
#print axioms PlanarFourier.OST.totalSpectrum_energy
#print axioms PlanarFourier.OST.actual_finite_cutoff_variation_L2
