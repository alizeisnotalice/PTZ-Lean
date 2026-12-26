import R339.CSWZStickyInduction
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def stickyLowCoeff (k m:ℕ):ℝ:=((4*m+11:ℕ):ℝ)^(k+m)*5^k

/-- Actual lower-multiplicity part of every large subset. The sum
over projected cells uses one common low point per occupied cell,
not a uniform projection grid assumption. -/
theorem low_projection_mass {k m:ℕ}(P W:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hBox:∀p∈P,p∈unitCube (k+m))(hW:W⊆P)(θ:Param (k*m))(hθ:∀a,|θ a| ≤ 1)
    {δ t C L:ℝ}(hδ:0 < δ)(hC:0 ≤ C)(hL:0 ≤ L)(hReg:FiniteStickyRegular P μ δ t C)
    (hLow:∀p∈W,(fiberCount P θ p δ 1:ℝ) ≤ L):
    finiteMass W μ ≤ (projectionCoverCount δ (W.image (coordinateProjection θ)):ℝ)*stickyLowCoeff k m*L*C^2*δ^t:=by
  let f:=fun p:Param (k+m)=>gridIndex δ (coordinateProjection θ p)
  let U:=W.image f
  have hBound:∀u∈U,finiteMass (W.filter fun p=>f p=u) μ ≤ stickyLowCoeff k m*L*C^2*δ^t:=by
    intro u hu
    obtain ⟨p,hp,hpu⟩:=Finset.mem_image.mp hu
    have H:=low_fiber_local_mass P (W.filter fun q=>f q=u) μ θ hθ p hδ le_rfl hC hL hReg (R:=1)
      (fun q hq=> by
        obtain ⟨hq,hqu⟩:=Finset.mem_filter.mp hq
        exact fiberCandidate_mem.mpr ⟨hW hq,same_gridIndex_dist_sharp hδ (hqu.trans hpu.symm),unit_right_dist hBox (hW hq) (hW hp)⟩) (hLow p hp)
    simpa only [div_self hδ.ne',Real.one_rpow,mul_one,stickyLowCoeff] using H
  rw [projection_cover_code]
  have hEq:finiteMass W μ=∑u∈U,finiteMass (W.filter fun p=>f p=u) μ:=
    (Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem f hp) μ).symm
  calc
    _=∑u∈U,finiteMass (W.filter fun p=>f p=u) μ:=hEq
    _ ≤ ∑_u∈U,stickyLowCoeff k m*L*C^2*δ^t:=Finset.sum_le_sum hBound
    _=_:=by simp [U,f];ring

theorem subset_mass_projection_bound {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q⊆P)(θ:Param (k*m))(hθ:∀a,|θ a| ≤ 1)
    {δ t C L:ℝ}(hδ:0 < δ)(hC:0 ≤ C)(hL:0 ≤ L)(hReg:FiniteStickyRegular P μ δ t C):
    finiteMass Q μ ≤ finiteMass (highFiberSet P θ δ 1 L) μ+
      (projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ)*stickyLowCoeff k m*L*C^2*δ^t:=by
  let G:=highFiberSet P θ δ 1 L
  let W:=Q\G
  have hG:G⊆P:=fun p hp=>(highFiberSet_mem.mp hp).1
  have hW:W⊆Q:=Finset.sdiff_subset
  have hL':∀p∈W,(fiberCount P θ p δ 1:ℝ) ≤ L:=by
    intro p hp
    have hW':=Finset.mem_sdiff.mp hp
    exact le_of_lt (lt_of_not_ge fun h=>hW'.2 (highFiberSet_mem.mpr ⟨hQ hW'.1,h⟩))
  have hMass:finiteMass Q μ-finiteMass G μ ≤ finiteMass W μ:=
    by
      have hDE:(fun a b:Param (k+m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Param (k+m))):=Subsingleton.elim _ _
      have H:=finiteMass_sdiff_lower (F:=Q) (G:=G) (w:=μ) (by
        intro p hp
        rw [hDE] at hp
        exact hReg.1 p ((Finset.mem_union.mp hp).elim (hQ ·) (hG ·)))
      rw [hDE] at H
      exact H
  have H:=low_projection_mass P W μ hBox (hW.trans hQ) θ hθ hδ hC hL hReg hL'
  have H1:(projectionCoverCount δ (W.image (coordinateProjection θ)):ℝ) ≤ projectionCoverCount δ (Q.image (coordinateProjection θ)):=by
    exact_mod_cast coverCount_mono δ (Finset.image_subset_image hW)
  have H2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H1 (by unfold stickyLowCoeff;positivity : 0 ≤ stickyLowCoeff k m)) hL) (sq_nonneg C)) (Real.rpow_nonneg hδ.le t)
  linarith only [hMass,H.trans H2]

/-- Finite regular-support projection theorem with every sufficiently
large subset; exceptional original weighted direction mass ≤δ^b.
All constants and radii are actual geometric quantities. -/
theorem actual_regular_projection_uniform {k m:ℕ}(hk:0 < k)(hm:0 < m)(t γ u:ℝ)
    (ht:0 ≤ t)(hγ:0 < γ)(hγ1:γ ≤ 1)(hu:0 ≤ u)(hut:u < t)(huk:u < k):
    ∃b:ℝ,0 < b∧∃J:ℕ,∀j≥J,∀(P:Finset (Param (k+m)))(μ:Param (k+m)→ℝ),
    (∀p∈P,p∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)) →
    ∀{I:Type}(center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)(ν:I→ℝ),
    F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → (∀i∈F,∀a,|center i a| ≤ 1) →
    (∀i∈F,(cells i).Nonempty) → (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) →
    WeightedIndexedLiteralSpread j cells F ν γ ((dyScale j)^(-b)) →
    ∃G⊆F,finiteMass (F\G) ν ≤ (dyScale j)^b∧
      ∀i∈G,∀Q⊆P,(dyScale j)^b ≤ finiteMass Q μ →
        (dyScale j)^(-u) ≤ (projectionCoverCount (dyScale j) (Q.image (coordinateProjection (center i))):ℝ):=by
  let τ:=(max (t-k) 0+t-u)/2
  have hτ:0 < τ:=by unfold τ;linarith only [hut,le_max_right (t-(k:ℝ)) 0]
  have hτgap:t-(k:ℝ) < τ:=by unfold τ;linarith only [huk,le_max_left (t-(k:ℝ)) 0]
  have hGap:u < t-τ:=by
    unfold τ
    rcases max_cases (t-(k:ℝ)) 0 with ⟨H,_⟩|⟨H,_⟩ <;> rw [H] <;> linarith
  obtain ⟨e,he,J0,hJ0⟩:=actual_sticky_projection hk hm t γ τ ht hγ hγ1 hτ hτgap
  let b:=min (e/4) ((t-τ-u)/8)
  have hb:0 < b:=lt_min (by linarith) (by linarith)
  have hb1:b ≤ e/4:=min_le_left _ _
  have hb2:b ≤ (t-τ-u)/8:=min_le_right _ _
  have hTail1:=scaleMono_eventually_lt (C:=2) (D:=1) (a:=e-b) (b:=b) (by norm_num) (by linarith)
  have hTail2:=scaleMono_eventually_lt (C:=stickyLowCoeff k m) (D:=1/2) (a:=t-τ-2*b-u) (b:=b) (by norm_num) (by linarith)
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp (hTail1.and hTail2)
  refine ⟨b,hb,max J0 J1,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  let a:=δ^b
  let C:=δ^(-b)
  let L:=δ^(-τ)
  have hδ:=dyScale_pos j
  have ha:=Real.rpow_pos_of_pos hδ b
  have hC:0 ≤ C:=(Real.rpow_nonneg hδ.le _)
  have hBudget:C ≤ δ^(-e):=Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (by linarith)
  have hSpread':WeightedIndexedLiteralSpread j cells F ν γ (δ^(-e)):=fun T hT l hl=>
    (hSpread T hT l hl).trans (mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg (by norm_num) _))
  have H:=hJ0 j (by omega:J0≤j) P μ hBox (finite_regular_mono_constant hδ hBudget hReg) center cells F ν hF hν hMass hCenter hCells hCell hSpread'
  let f:=fun i=>finiteMass (highFiberSet P (center i) δ 1 L) μ
  let G:=F.filter fun i=>f i ≤ a/2
  have hGF:G⊆F:=Finset.filter_subset _ _
  have hBad:F\G=F.filter (fun i=> a/2 < f i):=by ext i;simp [G];tauto
  have hTail:=weighted_tail_mass F ν f hν (fun i hi=>finiteMass_nonneg _ _ (fun p hp=>hReg.1 p (highFiberSet_mem.mp hp).1)) (a/2) (by positivity)
  have hMassBad:(a/2)*finiteMass (F\G) ν ≤ δ^e:=by rw [hBad];exact hTail.trans H
  refine ⟨G,hGF,?_,?_⟩
  · have hMassBad' : finiteMass (F\G) ν ≤ δ^e/(a/2):=(le_div_iff₀ (by positivity:0 < a/2)).mpr (by rw [mul_comm];exact hMassBad)
    have H':δ^e/(a/2) < a:=by
      unfold a δ
      rw [div_div_eq_mul_div]
      rw [show (dyScale j)^e*2/(dyScale j)^b=2*((dyScale j)^e/(dyScale j)^b) by ring,←Real.rpow_sub hδ]
      simpa [scaleMono] using (hJ1 j (by omega:J1≤j)).1
    exact hMassBad'.trans H'.le
  · intro i hi Q hQ hQmass
    have hGood:= (Finset.mem_filter.mp hi).2
    have hM:=subset_mass_projection_bound P Q μ hBox hQ (center i) (hCenter i (hGF hi)) hδ hC (Real.rpow_nonneg hδ.le (-τ)) hReg (L:=L)
    change finiteMass Q μ ≤ f i+ (projectionCoverCount δ (Q.image (coordinateProjection (center i))):ℝ)*stickyLowCoeff k m*L*C^2*δ^t at hM
    by_contra! hBad
    have h1:(projectionCoverCount δ (Q.image (coordinateProjection (center i))):ℝ)*stickyLowCoeff k m*L*C^2*δ^t ≤
        δ^(-u)*stickyLowCoeff k m*L*C^2*δ^t:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBad.le (by unfold stickyLowCoeff;positivity)) (Real.rpow_nonneg hδ.le _)) (sq_nonneg C)) (Real.rpow_nonneg hδ.le _)
    have h2:δ^(-u)*stickyLowCoeff k m*L*C^2*δ^t < a/2:=by
      unfold L C a δ
      rw [←Real.rpow_mul_natCast hδ.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (dyScale j)^(-u)*stickyLowCoeff k m*(dyScale j)^(-τ)*(dyScale j)^(-b*2)*(dyScale j)^t=
        stickyLowCoeff k m*((dyScale j)^(-u)*((dyScale j)^(-τ)*((dyScale j)^(-b*2)*(dyScale j)^t))) by ring]
      rw [←Real.rpow_add hδ,←Real.rpow_add hδ,←Real.rpow_add hδ,show -u+(-τ+(-b*2+t))=t-τ-2*b-u by ring]
      simpa [scaleMono,div_eq_mul_inv,mul_comm] using (hJ1 j (by omega:J1≤j)).2
    linarith only [hQmass,hM,hGood,h1,h2]

end
end R339.CSWZ
