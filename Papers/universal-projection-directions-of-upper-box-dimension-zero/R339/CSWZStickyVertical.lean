import R339.CSWZStickyHeavyRectangles
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma snap_coarse_index {d l n:ℕ}(hn:n ≤ l)(p:Param d):
    gridIndex (dyScale n) (snap (dyScale l) p)=gridIndex (dyScale n) p:=
  gridCenter_injective (dyScale_pos n) (snap_nested hn p)

lemma fine_grid_count_from_coarse {d:ℕ}{s Δ:ℝ}(hs:0 < s)(hD:s ≤ Δ)(hDs:Δ ≤ 2*s)(Y:Finset (Param d))(hY:GridPoints s Y):
    Y.card ≤ (projectionCoverCount Δ Y)*7^d:=by
  have H:=finite_cover_from_code s hs Y (gridIndex Δ) 2 (fun p hp q hq he=> (same_gridIndex_dist_sharp (hs.trans_le hD) he).trans (by simpa using hDs))
  rw [gridPoint_card hs hY] at H
  have hDE:(fun a b:Actual.Lattice d=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Actual.Lattice d)):=Subsingleton.elim _ _
  rw [hDE] at H
  simpa [projectionCoverCount] using H

/-- Every selected vertical fine code comes from a true point in
one reference coarse projection slab. Local low multiplicity bounds
all such codes in a physical ball, after explicit bounded grid
comparisons. Works with actual Y subset, even if nonuniform. -/
theorem vertical_codes_from_low {k m:ℕ}(P Q0:Finset (Param (k+m)))(θ:Param (k*m))
    (hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q0⊆P)
    (n l:ℕ)(hn:n ≤ l)(hDs:dyScale n ≤ 2*dyScale l)
    (u:Actual.Lattice k)(Y:Finset (Param m))(hY:GridPoints (dyScale l) Y)
    (hW:∀y∈Y,∃p∈Q0,snap (dyScale l) (rightCoord p:Param m)=y∧gridIndex (dyScale n) (coordinateProjection θ p)=u)
    (Z:Finset (Param m))(hZ:Z⊆Y)(ρ R L:ℝ)(hρ:0 ≤ ρ)(hL:0 ≤ L)
    (hRad:1 ≤ R∨2*ρ+2*dyScale l ≤ R)(hDiam:∀y∈Z,∀z∈Z,dist y z ≤ 2*ρ)
    (hLow:∀p∈Q0,(fiberCount P θ p (dyScale n) R:ℝ) ≤ L):
    (Z.card:ℝ) ≤ (7:ℝ)^m*L:=by
  let δ:=dyScale l
  let Δ:=dyScale n
  have hδ:=dyScale_pos l
  have hΔ:=dyScale_pos n
  by_cases hZN:Z.Nonempty
  · obtain ⟨y0,hy0⟩:=hZN
    obtain ⟨p0,hp0,hY0,hU0⟩:=hW y0 (hZ hy0)
    have hSub:Z.image (gridIndex Δ)⊆fiberCode P θ p0 Δ R:=by
      intro v hv
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
      obtain ⟨p,hp,hYp,hUp⟩:=hW y (hZ hy)
      have hProj:=same_gridIndex_dist_sharp hΔ (hUp.trans hU0.symm)
      have hRdist:dist (rightCoord p:Param m) (rightCoord p0) ≤ R:=by
        rcases hRad with h1|h2
        · exact (unit_right_dist hBox (hQ hp) (hQ hp0)).trans h1
        · have H1:=dist_triangle (rightCoord p:Param m) y (rightCoord p0)
          have H2:=dist_triangle y y0 (rightCoord p0)
          have Hd1:dist (rightCoord p:Param m) y ≤ δ:=by rw [←hYp];exact snap_dist hδ _
          have Hd2:dist y0 (rightCoord p0:Param m) ≤ δ:=by rw [←hY0,dist_comm];exact snap_dist hδ _
          exact H1.trans (by linarith only [H2,Hd1,Hd2,hDiam y hy y0 hy0,h2])
      have H:({p}:Finset (Param (k+m)))⊆fiberCandidate P θ p0 Δ R:=by
        intro q hq
        have he:q=p:=Finset.mem_singleton.mp hq
        subst q
        exact fiberCandidate_mem.mpr ⟨hQ hp,hProj,hRdist⟩
      refine Finset.mem_image.mpr ⟨p,H (Finset.mem_singleton_self _),?_⟩
      change gridIndex Δ (rightCoord p:Param m)=gridIndex Δ y
      rw [←hYp,snap_coarse_index hn]
    have hCount:(projectionCoverCount Δ Z:ℝ) ≤ L:=
      (by exact_mod_cast Finset.card_le_card hSub : (projectionCoverCount Δ Z:ℝ) ≤ fiberCount P θ p0 Δ R).trans (hLow p0 hp0)
    have H:=fine_grid_count_from_coarse hδ (dyScale_le _ _ hn) hDs Z (gridPoint_subset hY hZ)
    exact (by exact_mod_cast H : (Z.card:ℝ) ≤ (projectionCoverCount Δ Z:ℝ)*7^m).trans
      ((mul_le_mul_of_nonneg_right hCount (by positivity)).trans_eq (mul_comm _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZN]
    simp
    positivity

lemma grid_ball_count {d:ℕ}{Y:Finset (Param d)}{s ρ:ℝ}(hs:0 < s)(hρ:s ≤ ρ)(hY:GridPoints s Y)(x:Param d):
    ((Y.filter fun y=> y∈ball x ρ).card:ℝ) ≤ (7:ℝ)^d*(ρ/s)^(d:ℝ):=by
  let N:=Nat.ceil (ρ/s)
  have hR:0 < ρ/s:=div_pos (hs.trans_le hρ) hs
  have hR1:1 ≤ ρ/s:=(le_div_iff₀ hs).mpr (by simpa using hρ)
  let U:=gridNeighbors ((N:ℤ)+1) (gridIndex s x)
  let Z:=Y.filter fun y=> y∈ball x ρ
  have hSub:Z.image (gridIndex s)⊆U:=by
    intro v hv
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
    have hD:dist y x ≤ (N:ℝ)*s:=(Metric.mem_ball.mp (Finset.mem_filter.mp hy).2).le.trans
      ((div_le_iff₀ hs).mp (Nat.le_ceil _))
    exact gridNeighbors_mem (gridIndex_near hs _ _ N hD)
  have hCard:Z.card ≤ (2*N+3)^d:=by
    rw [←gridPoint_card hs (gridPoint_subset hY (Finset.filter_subset _ _))]
    refine (Finset.card_le_card hSub).trans_eq ?_
    unfold U
    rw [gridNeighbors_card (by positivity)]
    congr 1
  have hN:(N:ℝ) ≤ ρ/s+1:=(Nat.ceil_lt_add_one hR.le).le
  have H:(2*N+3:ℝ) ≤ 7*(ρ/s):=by linarith only [hN,hR1]
  change (Z.card:ℝ) ≤ _
  calc
    _ ≤ (2*N+3:ℝ)^d:=by exact_mod_cast hCard
    _ ≤ (7*(ρ/s))^d:=pow_le_pow_left₀ (by positivity) H _
    _=_:=by rw [mul_pow,Real.rpow_natCast]

lemma low_local_of_good {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))(hp:p∈P)
    (j a b:ℕ)(η σ:ℝ)(hGood:p∉stickyLocalBad P θ j σ η)(ha:a ≤ j)(hb:b ≤ a)
    (hRatio:dyScale a/dyScale b ≤ (dyScale j)^η):
    (fiberCount P θ p (dyScale a) (dyScale b):ℝ) ≤ stickyLocalC m*(dyScale b/dyScale a)^σ:=by
  apply le_of_lt
  by_contra! h
  exact hGood (Finset.mem_biUnion.mpr ⟨(a,b),localScalePairs_mem.mpr ⟨ha,hb.trans ha,hb,hRatio⟩,highFiberSet_mem.mpr ⟨hp,h⟩⟩)

def verticalFrostConstant (m:ℕ):ℝ:=max ((7:ℝ)^m*stickyLocalC m*(8:ℝ)^m) ((14:ℝ)^m)

/-- Actual local all-radii vertical Frostman numerator, for selected
slab codes. Small radii are charged by the full lattice exponent,
larger radii by the actual local low-fiber exponent σ. -/
theorem vertical_codes_frostman_numerator {k m:ℕ}(P Q0:Finset (Param (k+m)))(θ:Param (k*m))
    (hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q0⊆P)
    (j n l:ℕ)(hn:n ≤ l)(hl:l ≤ j)(hDs:dyScale n ≤ 2*dyScale l)
    (η σ:ℝ)(hη:0 ≤ η)(hσ:0 ≤ σ)(hσm:σ ≤ m)(hRatio:dyScale n ≤ (dyScale j)^η)
    (hGood:∀p∈Q0,p∉stickyLocalBad P θ j σ η)
    (u:Actual.Lattice k)(Y:Finset (Param m))(hY:GridPoints (dyScale l) Y)
    (hW:∀y∈Y,∃p∈Q0,snap (dyScale l) (rightCoord p:Param m)=y∧gridIndex (dyScale n) (coordinateProjection θ p)=u)
    (x:Param m)(ρ:ℝ)(hρ:dyScale l ≤ ρ):
    ((Y.filter fun y=> y∈ball x ρ).card:ℝ) ≤ verticalFrostConstant m*(ρ/dyScale l)^σ*(dyScale j)^(-η*(m:ℝ)):=by
  let δ:=dyScale j
  let s:=dyScale l
  let Δ:=dyScale n
  let Z:=Y.filter fun y=> y∈ball x ρ
  have hδ:=dyScale_pos j
  have hs:=dyScale_pos l
  have hΔ:=dyScale_pos n
  have hρ0:=hs.trans_le hρ
  have hR1:1 ≤ ρ/s:=(le_div_iff₀ hs).mpr (by simpa using hρ)
  have hScale:s ≤ Δ:=dyScale_le _ _ hn
  have hE:=Real.rpow_pos_of_pos hδ η
  have hInv:1 ≤ δ^(-η*(m:ℝ)):=by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (show -η*(m:ℝ)≤0 by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (Nat.cast_nonneg _))
  have hRs:0≤ρ/s:=div_nonneg hρ0.le hs.le
  have hCL:0≤stickyLocalC m:=by unfold stickyLocalC stickyWindowK stickyWindowL;positivity
  by_cases hLarge:Δ ≤ ρ*δ^η
  · obtain ⟨q,hq,hR,hRq,hRq2⟩:∃q:ℕ,q ≤ n∧Δ/dyScale q ≤ δ^η∧dyScale q ≤ 8*ρ∧(1 ≤ dyScale q∨2*ρ+2*s ≤ dyScale q):=by
      by_cases hρ8:1/8 ≤ ρ
      · refine ⟨0,Nat.zero_le _,?_,?_,Or.inl (by simp [dyScale])⟩
        · change Δ/dyScale 0≤δ^η;rw [show dyScale 0=1 by simp [dyScale],div_one];exact hRatio
        · simp [dyScale];linarith
      · have h4:4*ρ ≤ 1:=by linarith
        obtain ⟨q,hq,h4q,hq8⟩:=choose_coarse_dyadic (j:=n) (by linarith only [hρ,hDs,hρ0]) h4
        have hρq:ρ ≤ dyScale q:=by linarith
        have hL:Δ/dyScale q ≤ δ^η:=(div_le_iff₀ (dyScale_pos q)).mpr (hLarge.trans ((mul_le_mul_of_nonneg_right hρq hE.le).trans_eq (mul_comm _ _)))
        exact ⟨q,hq,hL,by linarith,Or.inr (by linarith)⟩
    have H:=vertical_codes_from_low P Q0 θ hBox hQ n l hn hDs u Y hY hW Z (Finset.filter_subset _ _) ρ (dyScale q)
      (stickyLocalC m*(dyScale q/Δ)^σ) hρ0.le (mul_nonneg hCL (Real.rpow_nonneg (div_nonneg (dyScale_pos q).le hΔ.le) _)) hRq2
      (fun y hy z hz=> by have H:=dist_triangle y x z;rw [dist_comm x z] at H;linarith only [H,Metric.mem_ball.mp (Finset.mem_filter.mp hy).2,Metric.mem_ball.mp (Finset.mem_filter.mp hz).2])
      (fun p hp=> low_local_of_good P θ p (hQ hp) j n q η σ (hGood p hp) (hn.trans hl) hq hR)
    have hRR:dyScale q/Δ ≤ 8*(ρ/s):=by
      apply (div_le_iff₀ hΔ).mpr
      calc
        _ ≤ 8*ρ:=hRq
        _=(8*(ρ/s))*s:=by field_simp [hs.ne']  <;>  ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hScale (mul_nonneg (by norm_num) hRs)
    have hPow: (dyScale q/Δ)^σ ≤ (8:ℝ)^m*(ρ/s)^σ:=by
      calc
        _ ≤ (8*(ρ/s))^σ:=Real.rpow_le_rpow (div_nonneg (dyScale_pos q).le hΔ.le) hRR hσ
        _=8^σ*(ρ/s)^σ:=Real.mul_rpow (by norm_num) hRs
        _ ≤ _:=mul_le_mul_of_nonneg_right (by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hσm) (Real.rpow_nonneg hRs _)
    change (Z.card:ℝ) ≤ _
    calc
      _ ≤ (7:ℝ)^m*(stickyLocalC m*(dyScale q/Δ)^σ):=H
      _ ≤ ((7:ℝ)^m*stickyLocalC m*(8:ℝ)^m)*(ρ/s)^σ:=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hCL) (by positivity)).trans_eq (by ring)
      _ ≤ verticalFrostConstant m*(ρ/s)^σ:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hRs _)
      _ ≤ _:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hInv (mul_nonneg (le_max_of_le_right (by positivity)) (Real.rpow_nonneg hRs _))
  · have hSmall:ρ/s ≤ 2*δ^(-η):=by
      have H:ρ*δ^η ≤ 2*s:=(le_of_not_ge hLarge).trans hDs
      apply (div_le_iff₀ hs).mpr
      rw [Real.rpow_neg hδ.le]
      have HH:ρ ≤ (2*s)/(δ^η):=(le_div_iff₀ hE).mpr H
      rw [div_eq_mul_inv] at HH
      exact HH.trans_eq (by ring)
    have hK:1 ≤ 2*δ^(-η):=by
      have H:1 ≤ δ^(-η):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (show -η≤0 by linarith)
      linarith
    have hPow:(ρ/s)^(m:ℝ) ≤ (ρ/s)^σ*(2*δ^(-η))^(m:ℝ):=by
      rw [show (ρ/s)^(m:ℝ)=(ρ/s)^σ*(ρ/s)^((m:ℝ)-σ) by rw [←Real.rpow_add (div_pos hρ0 hs)];congr 1;ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hRs _)
      exact (Real.rpow_le_rpow hRs hSmall (sub_nonneg.mpr hσm)).trans (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
    have H:=grid_ball_count hs hρ hY x
    change (Z.card:ℝ) ≤ _
    calc
      _ ≤ (7:ℝ)^m*(ρ/s)^(m:ℝ):=H
      _ ≤ (7:ℝ)^m*((ρ/s)^σ*(2*δ^(-η))^(m:ℝ)):=mul_le_mul_of_nonneg_left hPow (by positivity)
      _=(14:ℝ)^m*(ρ/s)^σ*δ^(-η*(m:ℝ)):=by rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le,Real.rpow_natCast,show (14:ℝ)=7*2 by norm_num,mul_pow];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hRs _)) (Real.rpow_nonneg hδ.le _)

end
end R339.CSWZ
