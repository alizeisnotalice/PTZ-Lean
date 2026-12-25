import R163.ActualGenericFiber

namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem actual_generic_squarefree_open {k : ℕ} (q : Polynomial (CoordRing k))
    (hq : Irreducible q) (hd : q.natDegree≠0)
    {a : ℂ} (ha : a≠0) (hlc : q.leadingCoeff=MvPolynomial.C a) :
    ∃ G:CoordRing k,G≠0∧∀ y:ComplexCoords k,MvPolynomial.eval y G≠0→
      (q.map (MvPolynomial.eval y)).Separable∧(q.map (MvPolynomial.eval y)).natDegree=q.natDegree := by
  let A := CoordRing k
  letI : NormalizationMonoid A := UniqueFactorizationMonoid.normalizationMonoid
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let K := FractionRing A
  let f := algebraMap A K
  let Q := q.map f
  have hirr : Irreducible Q :=
    (hq.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hq
  have hsep := hirr.separable
  obtain ⟨u,v,huv⟩ := (Polynomial.separable_def Q).mp hsep
  obtain ⟨d,U,hd0,hU⟩ := fractionPoly_clear u
  obtain ⟨e,V,he,hV⟩ := fractionPoly_clear v
  have hde : d*e≠0 := mul_ne_zero hd0 he
  have hcleared : (Polynomial.C e*U)*q+(Polynomial.C d*V)*q.derivative=Polynomial.C (d*e) := by
    apply Polynomial.map_injective (f:=f) (IsFractionRing.injective A K)
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
    rw [show Polynomial.map f U=Polynomial.C (f d)*u from hU,show Polynomial.map f V=Polynomial.C (f e)*v from hV,←Polynomial.derivative_map]
    change (Polynomial.C (f e)*(Polynomial.C (f d)*u))*Q+
      (Polynomial.C (f d)*(Polynomial.C (f e)*v))*Q.derivative=Polynomial.C (f (d*e))
    rw [map_mul,Polynomial.C_mul]
    calc
      _=Polynomial.C (f d)*Polynomial.C (f e)*(u*Q+v*Q.derivative) := by ring
      _=_ := by rw [huv,mul_one]
  refine ⟨d*e,hde,?_⟩
  intro y hy
  let ev := MvPolynomial.eval y
  let Qy := q.map ev
  have H := congrArg (Polynomial.map ev) hcleared
  simp only [Polynomial.map_add,Polynomial.map_mul] at H
  rw [Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,←Polynomial.derivative_map] at H
  change (Polynomial.C (ev e)*U.map ev)*Qy+(Polynomial.C (ev d)*V.map ev)*Qy.derivative=Polynomial.C (ev (d*e)) at H
  have hsep' : Qy.Separable := by
    rw [Polynomial.separable_def Qy]
    refine ⟨Polynomial.C (ev (d*e))⁻¹*(Polynomial.C (ev e)*U.map ev),
      Polynomial.C (ev (d*e))⁻¹*(Polynomial.C (ev d)*V.map ev),?_⟩
    calc
      _=Polynomial.C (ev (d*e))⁻¹*((Polynomial.C (ev e)*U.map ev)*Qy+
        (Polynomial.C (ev d)*V.map ev)*Qy.derivative) := by ring
      _=1 := by rw [H,←Polynomial.C_mul,inv_mul_cancel₀ hy,Polynomial.C_1]
  have hdeg : Qy.natDegree=q.natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map,Polynomial.coeff_natDegree,hlc]
    simpa [ev] using ha
  exact ⟨hsep',hdeg⟩

theorem actual_hypersurface_generic_fiber_open {k : ℕ} {p : CoordRing (k+1)} (hp : Prime p)
    (c:RealCoords (k+1)) (hc:∀ i,c i≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0):
    ∃ G:CoordRing k,G≠0∧∀ y:ComplexCoords k,MvPolynomial.eval y G≠0→
      ({x | MvPolynomial.eval x p=0}∩(hypersurfaceFiberLine c) ⁻¹' {y}).Finite∧
      ({x | MvPolynomial.eval x p=0}∩(hypersurfaceFiberLine c) ⁻¹' {y}).ncard=p.totalDegree := by
  let q := linearElimHom c p
  have hdq : q.natDegree=p.totalDegree := (linearElim_top hc htop).1
  have hq : Irreducible q := by
    change Irreducible (linearElimEquiv c (hc 0) p)
    exact (MulEquiv.irreducible_iff (linearElimEquiv c (hc 0))).2 hp.irreducible
  have hdeg : p.totalDegree≠0 := by
    intro h
    have ha := totalDegree_eq_zero_iff_eq_C.mp h
    have ha0 : MvPolynomial.coeff 0 p≠0 := by intro h0; exact hp.ne_zero (by rw [ha,h0,map_zero])
    exact hp.not_unit (ha.symm ▸ ha0.isUnit.map MvPolynomial.C)
  have hqc := linearElim_leadingCoeff hc htop
  obtain ⟨G,hG,hgen⟩ := actual_generic_squarefree_open q hq (hdq.symm ▸ hdeg) htop hqc
  refine ⟨G,hG,?_⟩
  intro y hy
  obtain ⟨hy,hdy⟩:=hgen y hy
  let Q := q.map (MvPolynomial.eval y)
  let L := hypersurfaceFiberLine c
  let Z := {x | MvPolynomial.eval x p=0}∩L ⁻¹' {y}
  let W := {t : ℂ | Polynomial.IsRoot Q t}
  have hQ : Q≠0 := hy.ne_zero
  have hW : W.Finite := Polynomial.finite_setOf_isRoot hQ
  let φ : ℂ → ComplexCoords (k+1) := fun t=>Fin.cons ((c 0:ℂ)*t) (fun i=>y i+(c i.succ:ℂ)*t)
  have he : φ '' W=Z := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨?_,hypersurfaceFiberLine_param (hc 0) y t⟩
      change MvPolynomial.eval (φ t) p=0
      rw [←linearElim_eval_specialized p c y t]
      exact ht
    · intro hz
      have hrec := hypersurfaceFiberLine_reconstruct (hc 0) hz.2
      refine ⟨z 0/(c 0:ℂ),?_,hrec.symm⟩
      change Polynomial.IsRoot Q (z 0/(c 0:ℂ))
      rw [show Polynomial.IsRoot Q (z 0/(c 0:ℂ)) ↔ MvPolynomial.eval (φ (z 0/(c 0:ℂ))) p=0 from
        by unfold Polynomial.IsRoot Q q φ; rw [linearElim_eval_specialized]]
      change MvPolynomial.eval (Fin.cons ((c 0:ℂ)*(z 0/(c 0:ℂ))) (fun i=>y i+(c i.succ:ℂ)*(z 0/(c 0:ℂ)))) p=0
      rw [←hrec]
      exact hz.1
  have hinj : Function.Injective φ := by
    intro t u h
    have H := congrFun h 0
    change (c 0:ℂ)*t=(c 0:ℂ)*u at H
    exact mul_left_cancel₀ (by exact_mod_cast hc 0) H
  change Z.Finite∧Z.ncard=p.totalDegree
  rw [←he]
  refine ⟨hW.image φ,?_⟩
  rw [Set.ncard_image_of_injective _ hinj]
  rw [show W=↑Q.roots.toFinset from by ext t; simp [W,Polynomial.mem_roots hQ]]
  have hroots : Q.natDegree=Q.roots.card := by simpa using Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits Q)
  rw [Set.ncard_coe_Finset,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hy),←hroots,hdy,hdq]


end
end R163.Actual
