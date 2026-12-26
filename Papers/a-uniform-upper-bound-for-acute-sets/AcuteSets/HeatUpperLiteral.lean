import AcuteSets.PackingLossBound

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace ENNReal
variable {n m : ℕ} {S : Finset (Point (n+1))}

/-- Complete original numbered Proposition 5.1, with H and J the actual
Gaussian translation integrals and endpoint mass of the genuine finite
acute packing. Surface normalization is actual, not an analytic premise
on heat curves. -/
theorem heat_upper_literal (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (hN : ∀ i,‖N i‖=1) (hb : ∀ i,0<b i) (hp : Function.Injective (fun i=>(N i,b i))) (hB : ∀ i,B i 0=N i)
    (hCeq : secondBody W lam S=halfspaceBody N b) (hpos : 0<volume.real (secondBody W lam S))
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {t : ℝ} (ht : 0<t) :
    packingRho S*heatEntry (secondBody W lam S) t-arrowHeat W lam S t≤
      2*(1-packingRho S)*(1+t/5)+t^2/16 := by
  let C := secondBody W lam S
  let H := heatEntry C
  let J := arrowHeat W lam S
  let ρ := packingRho S
  let δ := 1-ρ
  have hc : IsCompact (halfspaceBody N b) := hCeq ▸ secondBody_compact W lam
  have hp' : 0<volume.real (halfspaceBody N b) := hCeq ▸ hpos
  have hrho : ρ≤1 := by
    unfold ρ packingRho
    exact (div_le_one (by positivity)).mpr (packing_card_full hS (D_positive_of_hull_interior hfull))
  have hδ : 0≤δ := sub_nonneg.mpr hrho
  have h0 := packing_loss_identity W hlam hS hpos ht
  have h1 := packing_loss_upper W hlam hS hpos ht.le
  have hs := actual_heat_scale N b hN hb hp hc hp' B hB hA ht.le
  rw [←hCeq] at hs
  have h2 := h0.trans_le h1
  change ρ*H t-J t/2≤δ+H (t/2) at h2
  have h3 : H t≤2*t/5 := hs.1
  have h4 : H (t/2)-H t/2≤t^2/32 := hs.2
  have h5 := mul_le_mul_of_nonneg_left h3 hδ
  change ρ*H t-J t≤2*δ*(1+t/5)+t^2/16
  have he : ρ*H t-J t=2*(ρ*H t-J t/2)-H t+δ*H t := by dsimp only [δ];ring
  rw [he]
  linarith

/-- The body and its original normalization are genuinely constructed
for every finite full-dimensional acute set and every original
coordinate equivalence. The resulting estimate holds for all t>0. -/
theorem exists_area_normalized_heat_upper (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty) :
    ∃ lam : ℝ,0<lam ∧ ∃ m : ℕ,∃ N : Fin (m+1)→Point (n+1),∃ b : Fin (m+1)→ℝ,
      ∃ B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)),
      (∀ i,‖N i‖=1) ∧ (∀ i,0<b i) ∧ (∀ i,B i 0=N i) ∧ Function.Injective (fun i=>(N i,b i)) ∧
      secondBody W lam S=halfspaceBody N b ∧ 0<volume.real (secondBody W lam S) ∧
      facetArea N b B=volume.real (halfspaceBody N b) ∧
      ∀ t,0<t→packingRho S*heatEntry (secondBody W lam S) t-arrowHeat W lam S t≤
        2*(1-packingRho S)*(1+t/5)+t^2/16 := by
  obtain ⟨lam,hlam,m,N,b,B,hN,hB,hp,hC,hpos,hA⟩ := exists_area_normalized_secondBody (S:=S) W hfull
  obtain ⟨e,he,hball⟩ := secondBody_center_ball W hlam hfull
  rw [hC] at hball
  have hb := halfspace_threshold_positive N b hN he hball
  have hpos' : 0<volume.real (secondBody W lam S) := hC.symm ▸ hpos
  exact ⟨lam,hlam,m,N,b,B,hN,hb,hB,hp,hC,hpos',hA,
    fun t ht=>heat_upper_literal W hlam hS hfull N b B hN hb hp hB hC hpos' hA ht⟩

end AcuteSets
