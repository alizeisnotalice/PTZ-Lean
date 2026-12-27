import Caloric.ActualJWInitialPositive
/-! Genuine pre-replacement compact content estimate in physical
Euclidean coordinates, expressed by the actual chosen disk radius.
This is the exact Type I cost used after the finite stopping.
Source-only. -/
noncomputable section
open scoped Classical NNReal ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare
variable {N:ℕ}

theorem initialRadius_physical (ε:ℝ)(K:JWGridSquare N→Set (Fin 2→ℝ))
    (P:JWGridSquare N):
    physicalMesh N*initialRadius ε K P=
      jwReplacementRadius P.side (jwLogCapacity (P.normalizedPoint '' K P)) (1+ε):=by
  unfold initialRadius jwReplacementRadius side
  ring

def jwOriginalContentConstant (s p:ℝ):ℝ:=
  (jwEuclideanChartLipschitz 2:ℝ)^s*
    (Real.exp 1*(1+(7:ℝ)^2*(2:ℝ)^s))*(2:ℝ)^s*(4:ℝ)^p

theorem original_piece_content_cost (K:JWGridSquare N→Set (Fin 2→ℝ))
    (P:JWGridSquare N)(hK:IsCompact (K P))(hKN:(K P).Nonempty)
    (hSub:K P⊆P.closedSquare 0)(hSide:2*P.side≤1)
    {ε p:ℝ}(hε:0≤ε)(hp:0<p)(s:NNReal)(hs:0<s)(hsp:(1+ε)*p≤(s:ℝ)):
    (jwHausdorffContent (s:ℝ) (physicalPoint N '' K P)).toReal≤
      jwOriginalContentConstant s p*(physicalMesh N*initialRadius ε K P)^p:=by
  let L:=P.normalizedPoint '' K P
  have hLc:IsCompact L:=hK.image P.normalizedPoint_continuous
  have hLn:L.Nonempty:=hKN.image _
  have hHalf:∀z∈L,∀i,0≤z i∧z i≤1/2:=by
    rintro z ⟨x,hx,rfl⟩
    exact P.normalizedPoint_in_half_square (hSub hx)
  have hsP:0<2*P.side:=by positivity [P.side_pos]
  have hE:physicalPoint N '' K P=
      jwAffineHomeomorph (2*P.side) (physicalPoint N (P.lower 0)) hsP.ne' '' L:=by
    have h:=P.physicalCompact_eq_affine_normalized (K P)
    have hI:K P∩P.closedSquare 0=K P:=inter_eq_left.mpr hSub
    simpa [physicalCompact,normalizedCompact,hI,L] using h
  have hContent:=jw_scaled_square_capacity_content L hLc hLn hHalf
    (2*P.side) (physicalPoint N (P.lower 0)) hsP hSide s hs
  rw [←hE,physicalPiece_capacity_scale P hK hKN hSub hSide] at hContent
  let C:=jwLogCapacity L
  have hRadius:=jw_replacement_radius_power P.side_pos (by linarith)
    (jwLogCapacity_nonneg' L) (jwLogCapacity_le_one' L) (by linarith:1≤1+ε) hp hsp
  rw [←initialRadius_physical ε K P] at hRadius
  have hA:0≤(jwEuclideanChartLipschitz 2:ℝ)^(s:ℝ)*
    (Real.exp 1*(1+(7:ℝ)^2*(2:ℝ)^(s:ℝ))):=by positivity
  exact hContent.trans ((mul_le_mul_of_nonneg_left hRadius hA).trans_eq (by
    unfold jwOriginalContentConstant;ring))

end JWGridSquare
#print axioms JWGridSquare.original_piece_content_cost
end Caloric.Actual
