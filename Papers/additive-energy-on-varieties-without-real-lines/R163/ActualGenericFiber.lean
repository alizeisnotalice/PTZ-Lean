import R163.ActualHypersurface
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

/-! Generic simple-root fibers of a genuine complex hypersurface. The
separation/degree argument uses actual finite roots, not multiplicity
or a formal placeholder for generic transverse sections. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem fractionPoly_clear {A : Type*} [CommRing A] [IsDomain A]
    (p : Polynomial (FractionRing A)) :
    ∃ (d : A) (a : Polynomial A),d≠0∧
      a.map (algebraMap A (FractionRing A))=Polynomial.C (algebraMap A (FractionRing A) d)*p := by
  induction p using Polynomial.induction_on' with
  | monomial n b =>
    obtain ⟨⟨c,d⟩,hd⟩ := IsLocalization.surj (nonZeroDivisors A) b
    refine ⟨d,Polynomial.monomial n c,mem_nonZeroDivisors_iff_ne_zero.mp d.2,?_⟩
    rw [Polynomial.map_monomial,Polynomial.C_mul_monomial]
    congr 1
    rw [←hd,mul_comm]
  | add p q hp hq =>
    obtain ⟨d,a,hd,ha⟩ := hp
    obtain ⟨e,b,he,hb⟩ := hq
    refine ⟨d*e,Polynomial.C e*a+Polynomial.C d*b,mul_ne_zero hd he,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,ha,hb,map_mul,Polynomial.C_mul]
    ring

/-- Genuine squarefree specialization for an irreducible nonconstant
polynomial with a nonzero constant leading coefficient. -/
theorem actual_generic_squarefree {k : ℕ} (q : Polynomial (CoordRing k))
    (hq : Irreducible q) (hd : q.natDegree≠0)
    {a : ℂ} (ha : a≠0) (hlc : q.leadingCoeff=MvPolynomial.C a) :
    ∃ y : ComplexCoords k,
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
  obtain ⟨y,hy⟩ : ∃ y : ComplexCoords k,MvPolynomial.eval y (d*e)≠0 := by
    by_contra h
    apply hde
    apply MvPolynomial.funext
    intro y
    exact (by simpa using (show MvPolynomial.eval y (d*e)=0 from
      not_ne_iff.mp (fun hn=>h ⟨y,hn⟩)))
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
  exact ⟨y,hsep',hdeg⟩

theorem linearElim_eval_specialized {k : ℕ} (p : CoordRing (k+1)) (c : RealCoords (k+1))
    (y : ComplexCoords k) (t : ℂ) :
    Polynomial.eval t ((linearElimHom c p).map (MvPolynomial.eval y))=
      MvPolynomial.eval (Fin.cons ((c 0:ℂ)*t) (fun i=>y i+(c i.succ:ℂ)*t)) p := by
  rw [Polynomial.eval_map]
  have H : (Polynomial.eval₂RingHom (MvPolynomial.eval y) t).comp (linearElimHom c).toRingHom=
      MvPolynomial.eval (Fin.cons ((c 0:ℂ)*t) (fun i=>y i+(c i.succ:ℂ)*t)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change Polynomial.eval₂ (MvPolynomial.eval y) t (linearElimHom c (MvPolynomial.C z))=_
      simp [linearElimHom,linearSubst]
    · intro i
      change Polynomial.eval₂ (MvPolynomial.eval y) t (linearElimHom c (MvPolynomial.X i))=_
      cases i using Fin.cases
      · rw [linearElimHom_X_zero]
        simp
      · rw [linearElimHom_X_succ]
        simp
  exact congrArg (fun F : CoordRing (k+1)→+* ℂ=>F p) H

def hypersurfaceFiberLine {k : ℕ} (c : RealCoords (k+1)) : ComplexCoords (k+1)→ₗ[ℂ] ComplexCoords k :=
  {toFun := fun z i=>z i.succ-(c i.succ:ℂ)/(c 0:ℂ)*z 0
   map_add' := fun x y=>by funext i; simp [Pi.add_apply]; ring
   map_smul' := fun s x=>by funext i; simp [Pi.smul_apply,smul_eq_mul]; ring}

theorem hypersurfaceFiberLine_param {k : ℕ} {c : RealCoords (k+1)} (hc : c 0≠0)
    (y : ComplexCoords k) (t : ℂ) :
    hypersurfaceFiberLine c (Fin.cons ((c 0:ℂ)*t) (fun i=>y i+(c i.succ:ℂ)*t))=y := by
  have hc' : (c 0:ℂ)≠0 := by exact_mod_cast hc
  funext i
  change y i+(c i.succ:ℂ)*t-((c i.succ:ℂ)/(c 0:ℂ))*((c 0:ℂ)*t)=y i
  field_simp
  <;> ring

theorem hypersurfaceFiberLine_reconstruct {k : ℕ} {c : RealCoords (k+1)} (hc : c 0≠0)
    {y : ComplexCoords k} {z : ComplexCoords (k+1)} (h : hypersurfaceFiberLine c z=y) :
    z=Fin.cons ((c 0:ℂ)*(z 0/(c 0:ℂ))) (fun i=>y i+(c i.succ:ℂ)*(z 0/(c 0:ℂ))) := by
  have hc' : (c 0:ℂ)≠0 := by exact_mod_cast hc
  funext i
  cases i using Fin.cases with
  | zero => change z 0=(c 0:ℂ)*(z 0/(c 0:ℂ)); field_simp
  | succ i =>
    have H := congrFun h i
    change z i.succ-(c i.succ:ℂ)/(c 0:ℂ)*z 0=y i at H
    change z i.succ=y i+(c i.succ:ℂ)*(z 0/(c 0:ℂ))
    rw [←H]
    ring

/-- A hypersurface defined by a prime polynomial of total degree d has a
true finite affine fiber containing exactly d distinct complex points. -/
theorem actual_hypersurface_generic_fiber {k : ℕ} {p : CoordRing (k+1)} (hp : Prime p) :
    ∃ (L : ComplexCoords (k+1)→ₗ[ℂ] ComplexCoords k) (y : ComplexCoords k),
      ({x | MvPolynomial.eval x p=0}∩L ⁻¹' {y}).Finite∧
      ({x | MvPolynomial.eval x p=0}∩L ⁻¹' {y}).ncard=p.totalDegree := by
  obtain ⟨c,hc,htop⟩ := exists_real_linear_direction hp.ne_zero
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
  obtain ⟨y,hy,hdy⟩ := actual_generic_squarefree q hq (hdq.symm ▸ hdeg) htop hqc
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
  refine ⟨L,y,?_⟩
  change Z.Finite∧Z.ncard=p.totalDegree
  rw [←he]
  refine ⟨hW.image φ,?_⟩
  rw [Set.ncard_image_of_injective _ hinj]
  rw [show W=↑Q.roots.toFinset from by ext t; simp [W,Polynomial.mem_roots hQ]]
  have hroots : Q.natDegree=Q.roots.card := by simpa using Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits Q)
  rw [Set.ncard_coe_Finset,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hy),←hroots,hdy,hdq]

end
end R163.Actual
