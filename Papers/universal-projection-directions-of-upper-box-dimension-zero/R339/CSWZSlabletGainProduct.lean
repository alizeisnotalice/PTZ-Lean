import R339.CSWZSlabletDoubleCount
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- Genuine fine-image counts partition exactly by a deterministic
parent label. This explicit equality eliminates all multiplicity
losses when multiplying a coarse affine gain by local fine gains. -/
theorem actual_parent_image_fiber_sum {I F C:Type*}[DecidableEq F][DecidableEq C]
    (T:Finset I)(Y:I→F)(p:F→C):
    (T.image Y).card=∑a∈T.image (p∘Y),(actualFiberImage T (p∘Y) Y a).card:=by
  let A:=T.image Y
  let B:=T.image (p∘Y)
  have hP:∀x∈A,p x∈B:=by
    intro x hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ hz
  have hE:∀a:C,A.filter (fun x=>p x=a)=actualFiberImage T (p∘Y) Y a:=by
    intro a
    ext x
    constructor
    · intro hx
      obtain ⟨hxA,hxa⟩:=Finset.mem_filter.mp hx
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hxA
      exact actualFiberImage_mem.mpr ⟨z,hz,hxa,rfl⟩
    · intro hx
      obtain ⟨z,hz,hza,rfl⟩:=actualFiberImage_mem.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,hza⟩
  have HE:A.card=∑a∈B,(A.filter fun x=>p x=a).card:=Finset.card_eq_sum_card_fiberwise hP
  simpa only [hE,A,B] using HE

/-- Exact two-scale count product for actual children and parents.
The two supplied bounds are separate genuine local geometric
estimates; the proof does not assume independence. -/
theorem actual_nested_two_gain {I F C:Type*}[DecidableEq F][DecidableEq C]
    (T:Finset I)(Y:I→F)(p:F→C)
    {G H Mc Mf M Kc Kf K:ℝ}
    (hG:0≤G)(hH:0≤H)(hMc:0≤Mc)(hMf:0≤Mf)(hKc:0≤Kc)(hKf:0≤Kf)(hK:0≤K)
    (hCoarse:G*Mc≤Kc*(T.image (p∘Y)).card)
    (hFine:∀a∈T.image (p∘Y),H*Mf≤Kf*(actualFiberImage T (p∘Y) Y a).card)
    (hMass:M≤K*Mc*Mf):
    G*H*M≤K*Kc*Kf*(T.image Y).card:=by
  have hSum:((T.image (p∘Y)).card:ℝ)*(H*Mf) ≤ Kf*((T.image Y).card:ℝ):=by
    have hU:=Finset.sum_le_sum hFine
    rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hU
    have HE:((T.image Y).card:ℝ)=∑a∈T.image (p∘Y),((actualFiberImage T (p∘Y) Y a).card:ℝ):=by exact_mod_cast actual_parent_image_fiber_sum T Y p
    rwa [←HE] at hU
  calc
    _≤G*H*(K*Mc*Mf):=mul_le_mul_of_nonneg_left hMass (mul_nonneg hG hH)
    _=K*(G*Mc)*(H*Mf):=by ring
    _≤K*(Kc*(T.image (p∘Y)).card)*(H*Mf):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoarse hK) (mul_nonneg hH hMf)
    _=K*Kc*(((T.image (p∘Y)).card:ℝ)*(H*Mf)):=by ring
    _≤K*Kc*(Kf*(T.image Y).card):=mul_le_mul_of_nonneg_left hSum (mul_nonneg hK hKc)
    _=_:=by ring

end
end R339.CSWZ
