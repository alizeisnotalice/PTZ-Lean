import R339.CSWZBSGAsymptotic
import R339.CSWZTranslateFurstCount
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Strict half-open variant of the actual critical theorem. It is
equivalent to the original closed unit cube version, since the
boundary portions can be selected and translated by integer unit
vectors before applying the estimate. -/
def StrictCriticalFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0 < ρ→∃ε:ℝ,∃J:ℕ,0 < ε∧
    ∀N ≥ J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i < 1)→GridPoints (baseScale B N) P→
    LiteralGridFrostman (baseScale B N) (k:ℝ) ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η+ρ-(k:ℝ))*(M:ℝ) ≤ (affineCellCount (B:=B) (N:=N) F P S).card

lemma critical_to_strict {B k m:ℕ}{s η:ℝ}(h:CriticalFurst B k m s η):StrictCriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J,hε,H⟩:=h ρ hρ
  refine ⟨ε,J,hε,?_⟩
  intro N hN F hF hFC P hP hHalf hPg hPF M hM S hS
  exact H N hN F hF hFC P hP (fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩) hPg hPF M hM S hS

/-- A large selected strict unit cube, normalized by an actual
integer translation. The Frostman constant changes only by 5^d,
and every physical dyadic grid count transfers exactly. -/
theorem actual_strict_cube_frostman {d J:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)
    (hPg:GridPoints (dyScale J) P)(hBox:∀p∈P,∀i,0 ≤ p i∧p i < 2)
    {t C:ℝ}(hC:0 ≤ C)(hF:LiteralGridFrostman (dyScale J) t C J P):
    ∃u:Lattice d,let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
      Q.Nonempty ∧ (∀q∈Q,∀i,0 ≤ q i∧q i < 1) ∧ GridPoints (dyScale J) Q ∧
      (P.card:ℝ) ≤ (5:ℝ)^d*Q.card ∧
      LiteralGridFrostman (dyScale J) t ((5:ℝ)^d*C) J Q ∧
      (∀q∈Q,q+unitOrigin u∈P):=by
  obtain ⟨u,hu⟩:=large_unit_cell hP hBox
  let W:=P.filter fun p=>p∈gridCell 1 u
  let Q:=W.image (fun p=>p-unitOrigin u)
  have hInj:Function.Injective (fun p:Param d=>p-unitOrigin u):=fun a b h=>by
    have H:=congrArg (fun z:Param d=>z+unitOrigin u) h
    simpa only [sub_add_cancel] using H
  have hCard:Q.card=W.card:=Finset.card_image_of_injective _ hInj
  have hCardP:(P.card:ℝ) ≤ (5:ℝ)^d*Q.card:=by rw [hCard];exact_mod_cast hu
  have hQN:Q.Nonempty:=Finset.card_pos.mp (by
    by_contra! H
    rw [show Q.card=0 by omega,Nat.cast_zero,mul_zero] at hCardP
    exact (not_le_of_gt (show 0 < (P.card:ℝ) by exact_mod_cast hP.card_pos)) hCardP)
  have hQG:GridPoints (dyScale J) Q:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact unitShift_gridPoint J u (hPg p (Finset.mem_filter.mp hp).1)
  refine ⟨u,hQN,?_,hQG,hCardP,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact unitShift_half u (Finset.mem_filter.mp hp).2
  · intro i hi v
    have HSub:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆
        (P.filter (fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u))).image (fun p=>p-unitOrigin u):=by
      intro q hq
      obtain ⟨hqQ,hqC⟩:=Finset.mem_filter.mp hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hqQ
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(unitShift_grid_iff i u v p).mp hqC⟩,rfl⟩
    have H:=hF i hi (v+unitShiftCode i u)
    rw [gridPoint_card (dyScale_pos J) hPg,gridPoint_card (dyScale_pos J) (gridPoint_subset hPg (Finset.filter_subset _ _))] at H
    rw [gridPoint_card (dyScale_pos J) hQG,gridPoint_card (dyScale_pos J) (gridPoint_subset hQG (Finset.filter_subset _ _))]
    exact (show ((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ) ≤ _ by exact_mod_cast (Finset.card_le_card HSub).trans_eq (Finset.card_image_of_injective _ hInj)).trans
      (H.trans ((mul_le_mul_of_nonneg_left hCardP (mul_nonneg hC (Real.rpow_nonneg (dyScale_pos i).le _))).trans_eq (by ring)))
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    rw [sub_add_cancel]
    exact (Finset.mem_filter.mp hp).1

/-- True boundary removal, preserving all original critical
quantifiers and incurring only fixed dimensional loss. -/
theorem strict_to_critical {B k m:ℕ}(hB:0 < B){s η:ℝ}
    (h:StrictCriticalFurst B k m s η):CriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨e0,J0,he0,H⟩:=h (ρ/2) (by linarith)
  let ε:=e0/2
  let K:ℝ:=max ((5:ℝ)^(k+m)) ((5:ℝ)^k)
  have hK:0 < K:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let a:=min ε (ρ/2)
  have ha:0 < a:=lt_min (by unfold ε;positivity) (by positivity)
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp ((baseScale_positive_power_tendsto hB ha).eventually (gt_mem_nhds (inv_pos.mpr hK)))
  refine ⟨ε,max J0 J1,by unfold ε;positivity,?_⟩
  intro N hN F hF hFC P hP hBox hPg hPF M hM S hS
  let δ:=baseScale B N
  have hδ:=baseScale_pos B N
  have hδ1:=dyScale_le_one (B*N)
  have hSmall:K*δ^a ≤ 1:=by
    have hh:=mul_lt_mul_of_pos_left (hJ1 N ((le_max_right _ _).trans hN)) hK
    change K*δ^a < K*K⁻¹ at hh
    rw [mul_inv_cancel₀ hK.ne'] at hh
    exact hh.le
  have hAbs:(5:ℝ)^(k+m) ≤ δ^(-ε):=by
    rw [Real.rpow_neg hδ.le,←one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hδ ε)).mpr
    exact (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_left _ _)) (by positivity) hK.le).trans hSmall
  obtain ⟨u,hQn,hQhalf,hQG,hQD,hQF,hQrep⟩:=
    actual_strict_cube_frostman hP hPg (fun p hp i=>⟨(hBox p hp i).1,lt_of_le_of_lt (hBox p hp i).2 (by norm_num)⟩)
      (by positivity) hPF
  let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  let S':=fun q=>S (q+unitOrigin u)
  have hF':LiteralGridFrostman δ (k:ℝ) (δ^(-e0)) (B*N) Q:=by
    apply literalFrostman_mono _ hQF
    exact (mul_le_mul_of_nonneg_right hAbs (by positivity)).trans_eq (by
      rw [←Real.rpow_add hδ]
      congr 1
      unfold ε;ring)
  have hS':∀q∈Q,S' q⊆F∧(S' q).card=M∧LiteralSpread B N (S' q) s (δ^(-e0)):=by
    intro q hq
    have HH:=hS _ (hQrep q hq)
    refine ⟨HH.1,HH.2.1,?_⟩
    intro T hT l hSing
    exact (HH.2.2 T hT l hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith)) (by positivity)) (Nat.cast_nonneg _))
  have hLow:=H N ((le_max_left _ _).trans hN) F hF hFC Q hQn hQhalf hQG hF' M hM S' hS'
  let ω:Fin 1→ShiftGrid (k+m) (B*N):=fun _ _=>⟨0,pow_pos (by norm_num) _⟩
  have hShift:∀l:Fin 1,shiftPoint (ω l)=0:=by intro l;funext i;simp [ω,shiftPoint,gridCenter]
  have hRep:∀q∈Q,q+unitOrigin u∈P∧q=(q+unitOrigin u)+shiftPoint (ω 0)-unitOrigin u:=
    fun q hq=>⟨hQrep q hq,by rw [hShift 0,add_zero,add_sub_cancel_right]⟩
  have hHigh:((affineCellCount (B:=B) (N:=N) F Q S').card:ℝ) ≤ (5:ℝ)^k*(affineCellCount (B:=B) (N:=N) F P S).card:=by
    exact_mod_cast (show _ ≤ _ from (translated_affine_count_bound F P Q ω u (fun q=>q+unitOrigin u) (fun _=>0) hRep S).trans_eq (by simp))
  have hAbs':(5:ℝ)^k*δ^(ρ/2) ≤ 1:=
    (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_right _ _)) (by positivity) hK.le).trans hSmall
  have hFinal:(5:ℝ)^k*(δ^(η+ρ-(k:ℝ))*(M:ℝ)) ≤ δ^(η+ρ/2-(k:ℝ))*(M:ℝ):=by
    rw [show δ^(η+ρ-(k:ℝ))=δ^(ρ/2)*δ^(η+ρ/2-(k:ℝ)) by rw [←Real.rpow_add hδ];congr 1;ring]
    calc
      _=((5:ℝ)^k*δ^(ρ/2))*(δ^(η+ρ/2-(k:ℝ))*(M:ℝ)):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity) hAbs'
  exact le_of_mul_le_mul_left (hFinal.trans (hLow.trans hHigh)) (by positivity:0 < (5:ℝ)^k)
end
end R339.CSWZ
