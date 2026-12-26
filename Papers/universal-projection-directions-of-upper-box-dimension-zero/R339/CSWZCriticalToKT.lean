import R339.CSWZTranslateFurstCount
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Katz–Tao version of the affine Furstenberg estimate, including the
actual all-dyadic-scale small-cube hypothesis and point-count factor.
The half-open source cube convention is imposed here to avoid a
spurious duplication at integer cube boundaries. -/
def KTFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0<ρ→∃ε:ℝ,∃J:ℕ,0<ε∧
    ∀N≥J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0≤p i∧p i<1)→GridPoints (baseScale B N) P→
    LiteralGridKatzTao (baseScale B N) (k:ℝ) ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η+ρ)*(P.card:ℝ)*(M:ℝ)≤(affineCellCount (B:=B) (N:=N) F P S).card

/-- Actual CSWZ II Lemma 3.2: critical Frostman Furstenberg implies
Katz–Tao Furstenberg with the point-count gain. Both random-shift
selection and the affine graph-cover transfer have genuine proofs. -/
theorem critical_to_KT {B k m:ℕ}(hB:0<B)(hk:0<k)(hm:0 < m){s η:ℝ}
    (hCrit:CriticalFurst B k m s η):KTFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε0,J0,he0,hCrit⟩:=hCrit (ρ/2) (by linarith)
  let ε:=min (ε0/4) (min (ρ/4) ((m:ℝ)/2))
  have he:0<ε:=lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hE:3*ε≤ε0:=by linarith [min_le_left (ε0/4) (min (ρ/4) ((m:ℝ)/2))]
  have hρE:2*ε≤ρ/2:=by have H:ε≤ρ/4:=(min_le_right _ _).trans (min_le_left _ _);linarith
  have hεM:ε≤(m:ℝ)/2:=(min_le_right _ _).trans (min_le_right _ _)
  have hgap:0<((k+m:ℕ):ℝ)-(k:ℝ)-ε:=by push_cast;have H:0<(m:ℝ):=Nat.cast_pos.mpr hm;linarith
  obtain ⟨J1,hEnrich⟩:=katzTao_translate_enrich (k+m) (t:=(k:ℝ)) (by exact_mod_cast hk) he hgap
  let K:ℝ:=max (2*(5:ℝ)^(2*(k+m))) (2*(5:ℝ)^k)
  have hK:0<K:=lt_of_lt_of_le (by positivity:0<2*(5:ℝ)^(2*(k+m))) (le_max_left _ _)
  have hK_D:2*(5:ℝ)^(2*(k+m))≤K:=le_max_left _ _
  have hK_k:2*(5:ℝ)^k≤K:=le_max_right _ _
  have hTail:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<K⁻¹:=(baseScale_positive_power_tendsto hB he).eventually (gt_mem_nhds (inv_pos.mpr hK))
  obtain ⟨J2,hJ2⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max (max J0 J1) (max J2 1),he,?_⟩
  intro N hN F hF hCube P hP hHalf hPg hKT M hM S hS
  let δ:=baseScale B N
  have hδ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB (by omega))
  have hδE:0<δ^ε:=Real.rpow_pos_of_pos hδ _
  have hSmall:K*δ^ε<1:=by
    have H:=hJ2 N (by omega:J2≤N)
    change δ^ε<K⁻¹ at H
    rwa [←one_div,lt_div_iff₀ hK,mul_comm] at H
  have hSmallD:2*(5:ℝ)^(2*(k+m))*δ^ε≤1:=(mul_le_mul_of_nonneg_right hK_D hδE.le).trans hSmall.le
  have hSmallk:2*(5:ℝ)^k*δ^ε≤1:=(mul_le_mul_of_nonneg_right hK_k hδE.le).trans hSmall.le
  have hFrostBudget:2*(5:ℝ)^(2*(k+m))*δ^(-2*ε)≤δ^(-ε0):=by
    have H:δ^(-(3*ε))≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    have hD:2*(5:ℝ)^(2*(k+m))≤δ^(-ε):=by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ hδE]
      exact hSmallD
    refine (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hδ.le _)).trans ?_
    rw [←Real.rpow_add hδ,show -ε+ -2*ε = -(3*ε) by ring]
    exact H
  have hSpreadBudget:δ^(-ε)≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  have hJ1:J1≤B*N:= (show J1≤N by omega).trans (Nat.le_mul_of_pos_left N hB)
  obtain ⟨R,hR,ω,hVlow,hVup,hXlow,hXg,hXup⟩:=hEnrich (B*N) hJ1 P hP hPg hHalf hKT
  let X:=translateUnion P R shiftPoint ω
  have hXpos:0<(X.card:ℝ):=(div_pos (Real.rpow_pos_of_pos hδ _) (by norm_num)).trans_le hXlow
  have hXN:X.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hXpos)
  obtain ⟨u,hYu⟩:=normalize_enriched_union hXN hXg (translateUnion_box hHalf ω) hXlow hXup
  let Y:=(X.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  obtain ⟨hYN,hYhalf,hYg,hYlow,hYF⟩:=hYu
  have hYunit:∀p∈Y,p∈unitCube (k+m):=fun p hp i=>⟨(hYhalf p hp i).1,(hYhalf p hp i).2.le⟩
  have hYF':LiteralGridFrostman δ (k:ℝ) (δ^(-ε0)) (B*N) Y:=literalFrostman_mono hFrostBudget hYF
  have hRep:∀y:Param (k+m),∃p:Param (k+m),∃l:Fin R,y∈Y→p∈P∧y=p+shiftPoint (ω l)-unitOrigin u:=by
    intro y
    by_cases hy:y∈Y
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      exact ⟨v.2.val,v.1,fun _=>⟨v.2.property,rfl⟩⟩
    · exact ⟨0,⟨0,hR⟩,fun h=>(hy h).elim⟩
  choose p0 ℓ hRep using hRep
  let S':=fun y=>S (p0 y)
  have hS':∀y∈Y,S' y⊆F∧(S' y).card=M∧LiteralSpread B N (S' y) s (δ^(-ε0)):=by
    intro y hy
    obtain ⟨h1,h2,h3⟩:=hS (p0 y) (hRep y hy).1
    refine ⟨h1,h2,?_⟩
    intro T hT l hSing
    exact (h3 T hT l hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSpreadBudget (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
  have hLower:=hCrit N (by omega) F hF hCube Y hYN hYunit hYg hYF' M hM S' hS'
  have hUpper:((affineCellCount (B:=B) (N:=N) F Y S').card:ℝ)≤(R:ℝ)*(5:ℝ)^k*((affineCellCount (B:=B) (N:=N) F P S).card:ℝ):=by
    exact_mod_cast translated_affine_count_bound F P Y ω u p0 ℓ hRep S
  let Acount:ℝ:=(affineCellCount (B:=B) (N:=N) F P S).card
  have hRpos:0<(R:ℝ):=by exact_mod_cast hR
  have hAbsorb:2*(5:ℝ)^k*δ^(ρ/2-ε)≤1:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity)).trans hSmallk
  have hVupR:(R:ℝ)*(P.card:ℝ)≤2*δ^(-ε)*δ^(-(k:ℝ)):=by exact_mod_cast hVup
  have hFinal:(R:ℝ)*(5:ℝ)^k*(δ^(η+ρ)*(P.card:ℝ)*(M:ℝ))≤δ^(η+ρ/2-(k:ℝ))*(M:ℝ):=by
    calc
      _=((R:ℝ)*(P.card:ℝ))*((5:ℝ)^k*δ^(η+ρ)*(M:ℝ)):=by ring
      _≤(2*δ^(-ε)*δ^(-(k:ℝ)))*((5:ℝ)^k*δ^(η+ρ)*(M:ℝ)):=mul_le_mul_of_nonneg_right hVupR (by positivity)
      _=(2*(5:ℝ)^k*δ^(ρ/2-ε))*(δ^(η+ρ/2-(k:ℝ))*(M:ℝ)):=by
        have he:δ^(-ε)*δ^(-(k:ℝ))*δ^(η+ρ)=δ^(ρ/2-ε)*δ^(η+ρ/2-(k:ℝ)):=by
          rw [←Real.rpow_add hδ,←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
        calc
          _=2*(5:ℝ)^k*(δ^(-ε)*δ^(-(k:ℝ))*δ^(η+ρ))*(M:ℝ):=by ring
          _=_:=by rw [he];ring
      _≤_:=mul_le_of_le_one_left (by positivity) hAbsorb
  exact le_of_mul_le_mul_left (hFinal.trans (hLower.trans hUpper)) (by positivity:0<(R:ℝ)*(5:ℝ)^k)
end
end R339.CSWZ
