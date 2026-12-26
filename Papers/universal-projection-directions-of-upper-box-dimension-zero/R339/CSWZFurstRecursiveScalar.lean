import R339.CSWZFurstMultiscaleSplit
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma directionParent_nested {d j n a:ℕ}(ha:a≤n)(g:Lattice d):
    directionParent n a (directionParent j n g)=directionParent j a g:=by
  exact gridCenter_injective (dyScale_pos a) (snap_nested ha (gridCenter (dyScale j) g))

lemma directionGridSpread_mono_constant {k m j:ℕ}{T:Finset (Lattice (k*m))}{γ C C':ℝ}
    (h:C≤C')(hSp:directionGridSpread j T γ C):directionGridSpread j T γ C':=by
  intro U hU l hSing
  exact (hSp U hU l hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))

lemma direction_uniform_parent_count {d n a:ℕ}(S:Finset (Lattice d))(L:ℕ)
    (h:∀g∈S.image (directionParent n a),(S.filter fun v=>directionParent n a v=g).card=L):
    S.card=L*(S.image (directionParent n a)).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (fun v hv=>Finset.mem_image_of_mem (directionParent n a) hv)]
  calc
    _=∑_g∈S.image (directionParent n a),L:=Finset.sum_congr rfl h
    _=_:=by simp;ring

lemma direction_uniform_parent_spread {k m n a:ℕ}(ha:a≤n)(S:Finset (Lattice (k*m)))(L:ℕ)(hL:0<L)(γ C:ℝ)(hC:0≤C)
    (h:∀g∈S.image (directionParent n a),(S.filter fun v=>directionParent n a v=g).card=L)
    (hSp:directionGridSpread n S γ C):
    directionGridSpread a (S.image (directionParent n a)) γ C:=by
  let B:Finset Unit:={()}
  have hRet:(1:ℝ)*(∑_p∈B,S.card:ℝ)≤(L:ℝ)*(S.image (directionParent n a)).card:=by
    simp only [B,Finset.sum_singleton,one_mul]
    exact_mod_cast (direction_uniform_parent_count S L h).le
  have H:=direction_almost_cover_spread ha B (fun _=>S) (S.image (directionParent n a)) L hL γ C 1 (by norm_num) hC
    (fun _ _=>hSp) (fun g hg=>by simpa [B] using (h g hg).ge) hRet
  simpa using H

/-- Actual direction nesting and almost-cover inheritance for the
zoomed shadings of a multiscale split when the consecutive
intermediate scale and spatial zoom scale agree. -/
theorem split_common_direction_family {k m j n M N:ℕ}{P:Finset (Param (k+m))}
    {S:Param (k+m)→Finset (Lattice (k*m))}{γ C:ℝ}(hn:j-n≤n)(hC:0≤C)
    (D:FurstSplitData k m j n (j-n) M N P S γ C)(q:Param (k+m))(hq:q∈D.Q):
    let U:=(D.T q).image (directionParent n (j-n))
    (U.card:ℕ)*D.L=D.Mc∧directionGridSpread (j-n) U γ ((furstLoss N:ℝ)*C)∧
    ∀p∈D.W q,D.Z q p⊆U:=by
  let U:=(D.T q).image (directionParent n (j-n))
  refine ⟨?_,direction_uniform_parent_spread hn (D.T q) D.L D.L_pos γ ((furstLoss N:ℝ)*C) (mul_nonneg (by positivity) hC)
    (D.T_uniform q hq) (D.T_spread q hq),?_⟩
  · exact (Nat.mul_comm _ _).trans ((direction_uniform_parent_count (D.T q) D.L (D.T_uniform q hq)).symm.trans (D.T_card q hq))
  · intro p hp g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hg)
    rw [←directionParent_nested hn v]
    exact Finset.mem_image_of_mem _ (D.fine_parent q hq p hp v hv)

/-- A subsequent zoom multiplicity H is bounded by the preceding
coarse uniform child count, so the common direction family sizes
telescope. All labels refer to actual direction cells. -/
theorem split_next_direction_bound {k m j n M N:ℕ}{P:Finset (Param (k+m))}
    {S:Param (k+m)→Finset (Lattice (k*m))}{γ C:ℝ}(hn:j-n≤n)(hC:0≤C)
    (D:FurstSplitData k m j n (j-n) M N P S γ C)(q:Param (k+m))(hq:q∈D.Q)
    (g:Lattice (k*m))(H Mnext Kdir:ℕ)(hH:0<H)
    (hF:H≤((D.T q).filter fun v=>directionParent n (j-n) v=g).card)
    (hSize:D.Mc≤Kdir*H*Mnext):
    ((D.T q).image (directionParent n (j-n))).card≤Kdir*Mnext:=by
  have hg:g∈(D.T q).image (directionParent n (j-n)):=by
    have H0:0<((D.T q).filter fun v=>directionParent n (j-n) v=g).card:=hH.trans_le hF
    obtain ⟨v,hv⟩:=Finset.card_pos.mp H0
    exact Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩
  have hHL:H≤D.L:=hF.trans_eq (D.T_uniform q hq g hg)
  have hC':=((split_common_direction_family hn hC D q hq).1)
  apply Nat.le_of_mul_le_mul_right _ D.L_pos
  rw [hC']
  exact hSize.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHL)).trans_eq (by ring))

/-- Scalar telescoping local gain. If the common family is not
large compared to the local shading, use the actual regular
projection estimate. Otherwise the genuine ratio of consecutive
direction cardinalities pays for the missing block. -/
theorem telescoping_projection_gain {δ b u κ M Mnext K D F:ℝ}
    (hδ:0<δ)(hδ1:δ≤1)(hb:0<b)(hu:0≤u)(hκ:0≤κ)(hκu:u≤b*κ)
    (hM:0<M)(hNext:0<Mnext)(hK:0<K)(hD:M≤D)(hDN:D≤K*Mnext)(hTriv:M≤F)
    (hGood:δ^b*D≤M→M*δ^(-u)/2≤F):
    δ^(-u)*(M/Mnext)^κ ≤ 2*K^κ*(F/M):=by
  have hRatio:M/Mnext≤K:=(div_le_iff₀ hNext).mpr (hD.trans hDN)
  have hRpos:0<M/Mnext:=div_pos hM hNext
  by_cases hSmall:δ^b*D≤M
  · have H:=hGood hSmall
    have H1:δ^(-u)/2≤F/M:=(le_div_iff₀ hM).mpr (by convert H using 1 <;> ring)
    have H2:=Real.rpow_le_rpow hRpos.le hRatio hκ
    calc
      _ ≤ δ^(-u)*K^κ:=mul_le_mul_of_nonneg_left H2 (Real.rpow_nonneg hδ.le _)
      _=2*K^κ*(δ^(-u)/2):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left H1 (by positivity)
  · have H:M/Mnext≤K*δ^b:= (div_le_iff₀ hNext).mpr ((lt_of_not_ge hSmall).le.trans
      ((mul_le_mul_of_nonneg_left hDN (Real.rpow_nonneg hδ.le _)).trans_eq (by ring)))
    have H1:1≤F/M:=(le_div_iff₀ hM).mpr (by simpa using hTriv)
    have H2:δ^(b*κ)≤δ^u:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hκu
    calc
      _ ≤ δ^(-u)*(K*δ^b)^κ:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRpos.le H hκ) (Real.rpow_nonneg hδ.le _)
      _=K^κ*(δ^(-u)*δ^(b*κ)):=by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le];ring
      _ ≤ K^κ*(δ^(-u)*δ^u):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H2 (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hK.le _)
      _=K^κ:=by rw [←Real.rpow_add hδ,neg_add_cancel,Real.rpow_zero,mul_one]
      _ ≤ _:=by nlinarith only [H1,Real.rpow_nonneg hK.le κ,mul_nonneg (sub_nonneg.mpr H1) (Real.rpow_nonneg hK.le κ)]

end
end R339.CSWZ
