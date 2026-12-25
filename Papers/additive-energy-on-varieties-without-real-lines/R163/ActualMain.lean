import R163.ActualDegree
import R163.ActualEquations
import R163.ActualPartition

/-! Real geometric inputs to R163, separated from the already-proven
multiplicity and induction arguments. All unproved external inputs are
ordinary named hypotheses, not new logical axioms. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def CurveBezout (n : ℕ) : Prop :=
  ∀ (B : ℕ) (V : Set (ComplexCoords n)), IrredBudget 1 B V →
    ∀ t : RealCoords n, t≠0 → (V∩translated V (realEmbed t)).Finite →
      (V∩translated V (realEmbed t)).ncard≤B^2

/-- Dimension-one base for a reducible actual affine algebraic locus.
Only the finite-intersection Bezout degree bound is an external premise.
The B⁴ union factor avoids applying the irreducible estimate to the whole
reducible locus. -/
theorem realVariety_dim_one_bound {n B : ℕ} {S : Set (RealCoords n)}
    (hBezout : CurveBezout n)
    (hS : RealVarietyBudget n 1 B S) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆S) :
    addEnergy A ≤ 2*B^6*A.card^2 := by
  classical
  obtain ⟨m,d,b,V,part,hm,hB,hAp,hpart,hVp⟩ := realVariety_decompose hS A hA
  have hb : ∀ i,b i≤B := fun i=>(Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans hB
  have hp : ∀ i, addEnergy (part i)≤(1+B^2)*A.card^2 := by
    intro i
    have hi := (hVp i).2.1
    have hN := Finset.card_le_card (hpart i).1
    have hdd := (hVp i).1
    by_cases hd : d i=0
    · rw [hd] at hi
      have hdim : complexDimension (V i)≤0 := hi.2.1.le
      have hcard := (card_le_complex_ncard _ (hpart i).2 (actual_zero_dim_finite hi.1.1 hdim)).trans
        (actual_zero_dim_card _ hi.1.1 hdim hi.2.2.2)
      have hc : b i≤1+B^2 := by
        have hbb : B≤B^2 := by
          by_cases h0 : B=0
          · simp [h0]
          · nlinarith
        exact (hb i).trans (hbb.trans (by omega))
      calc
        _ ≤ (part i).card^3 := addEnergy_le_card_cube _
        _ = (part i).card*(part i).card^2 := by ring
        _ ≤ (1+B^2)*A.card^2 := Nat.mul_le_mul (hcard.trans hc) (Nat.pow_le_pow_left hN _)
    · have hd1 : d i=1 := by omega
      rw [hd1] at hi
      by_cases h0 : part i=∅
      · simp [h0,addEnergy_empty]
      · have hne := Finset.nonempty_iff_ne_empty.mpr h0
        obtain ⟨x,hx⟩ := hne
        have hnon : (realPart (V i)).Nonempty := ⟨x,(hpart i).2 hx⟩
        have hcurve := actual_curve_energy (b i) (part i) (hpart i).2
          (fun t ht=> by
            have hf := curve_intersection_finite _ hi hnon (hVp i).2.2 ht
            exact ⟨hf,hBezout _ _ hi t ht hf⟩)
        exact hcurve.trans (Nat.mul_le_mul (Nat.add_le_add_left (Nat.pow_le_pow_left (hb i) _) _) (Nat.pow_le_pow_left hN _))
  have hs : (∑ i : Fin m,addEnergy (part i)) ≤ m * ((1+B^2)*A.card^2) := by
    calc
      _ ≤ ∑ _i : Fin m,((1+B^2)*A.card^2) := Finset.sum_le_sum (fun i _=>hp i)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hu := addEnergy_biUnion_le (Finset.univ : Finset (Fin m)) part
  rw [←hAp,Finset.card_univ,Fintype.card_fin] at hu
  have hCoeff : B^4*(1+B^2)≤2*B^6 := by
    by_cases h0 : B=0
    · simp [h0]
    · have hB2 : 1≤B^2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero h0)
      calc
        _ ≤ B^4*(2*B^2) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
  calc
    _ ≤ m^3*(m*((1+B^2)*A.card^2)) := hu.trans (Nat.mul_le_mul_left _ hs)
    _ = m^4*(1+B^2)*A.card^2 := by ring
    _ ≤ B^4*(1+B^2)*A.card^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _))
    _ ≤ _ := Nat.mul_le_mul_right _ hCoeff

/-- The honest finite-dimensional geometric projection theorem: actual real
and complex linear maps agree on real points, the restriction to V is onto
and all complex fibers are finite and degree bounded. -/
def RealProjectionBridge (n : ℕ) : Prop :=
  ∀ (k B : ℕ) (V : Set (ComplexCoords n)), IrredBudget k B V →
    (realPart V).Nonempty → ¬ContainsRealLine (realPart V) →
    ∃ (π : RealCoords n →L[ℝ] RealCoords k) (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k),
      (∀ x, πC (realEmbed x)=realEmbed (π x)) ∧ πC '' V=univ ∧
      ∀ z, (V∩πC ⁻¹' {z}).Finite ∧ (V∩πC ⁻¹' {z}).ncard≤B

/-- The actual Guth--Katz polynomial partition theorem in real coordinates,
restricted to the ambient dimensions considered in the proof. -/
def PolynomialPartitionBridge (n : ℕ) (C : ℝ) : Prop :=
  ∀ (k B D : ℕ) (V : Set (ComplexCoords n)), IrredBudget k B V →
    ∀ (A : Finset (RealCoords k)), 2≤k → 1≤D →
    ∃ q : MvPolynomial (Fin k) ℝ, q≠0 ∧ q.totalDegree≤D ∧
      ∀ z, MvPolynomial.eval z q≠0 →
        ((A.filter (fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y q≠0} z)).card:ℝ)≤
          C*(A.card:ℝ)/(D:ℝ)^k

/-- Genuine low-degree complex algebraic equations; the projective
separation argument of Section 2 is not yet formalized. -/
def LowDegreeEquationBridge (n : ℕ) : Prop :=
  ∀ (k B : ℕ) (V : Set (ComplexCoords n)), IrredBudget k B V →
    ∃ (m : ℕ) (P : Fin m → CoordRing n),
      V={z | ∀ i,MvPolynomial.eval z (P i)=0} ∧ ∀ i,(P i).totalDegree≤B

def actualWall {n k : ℕ} (V : Set (ComplexCoords n))
    (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k) (q : MvPolynomial (Fin k) ℝ) :
    Set (ComplexCoords n) := V ∩ {z | MvPolynomial.eval (πC z) (MvPolynomial.map Complex.ofRealHom q)=0}

/-- Actual wall degree theorem, which includes the geometric irreducible
decomposition/Bezout degree part not in Mathlib. -/
def WallDegreeBridge (n : ℕ) : Prop :=
  ∀ (k B D : ℕ) (V : Set (ComplexCoords n)), IrredBudget k B V →
    2≤k → 4*B≤D →
    ∀ (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k), πC '' V=univ →
      ∀ q : MvPolynomial (Fin k) ℝ, q≠0 → q.totalDegree≤D →
        VarietyBudget (k-1) (B*D) (actualWall V πC q)

/-- The Barone--Basu real-component theorem with its real-vs-complex
dimension comparison. Inputs are actual complex algebraic dimension, one
actual real bounded-degree zero polynomial, and two affine-pullback cuts.
No cell-pair cardinality or energy inequality is assumed. -/
def ComponentCountBridge (n : ℕ) (C : ℝ) : Prop :=
  ∀ (k B D : ℕ) (W : Set (ComplexCoords n)), 2≤k → 1≤B → 4*B≤D →
    IsAlgebraic W → complexDimension W+1≤(k:WithBot ℕ∞) →
    ∀ (F : MvPolynomial (Fin n) ℝ), F.totalDegree≤2*B →
      {x | MvPolynomial.eval x F=0}=realPart W →
      ∀ (π : RealCoords n →L[ℝ] RealCoords k) (q : MvPolynomial (Fin k) ℝ),
        q.totalDegree≤D → ∀ t : RealCoords n, 
          let U := {z | MvPolynomial.eval z q≠0}
          let Ccut := componentsOf (realPart W ∩ π ⁻¹' U ∩ (fun x=>π (x-t)) ⁻¹' U)
          Ccut.Finite ∧ (Ccut.ncard:ℝ)≤ C*(B:ℝ)^n*(D:ℝ)^(k-1)

structure GeometryBridges (n : ℕ) where
  C : ℝ
  C_pos : 0<C
  bezout : CurveBezout n
  projection : RealProjectionBridge n
  partition : PolynomialPartitionBridge n C
  equations : LowDegreeEquationBridge n
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

lemma realVariety_empty (n k B : ℕ) : RealVarietyBudget n k B ∅ := by
  refine ⟨∅,⟨0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_,?_,?_⟩,?_,?_⟩
  · ext x
    simp
  · intro i
    exact Fin.elim0 i
  · simp
  · simp [realPart]
  · rintro ⟨p,v,hv,h⟩
    exact h 0

lemma actualWall_realPart {n k : ℕ} {V : Set (ComplexCoords n)}
    (π : RealCoords n →L[ℝ] RealCoords k) (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k)
    (hπ : ∀ x,πC (realEmbed x)=realEmbed (π x)) (q : MvPolynomial (Fin k) ℝ) :
    realPart (actualWall V πC q)={x | x∈realPart V ∧ MvPolynomial.eval (π x) q=0} := by
  ext x
  change realEmbed x∈V ∧ MvPolynomial.eval (πC (realEmbed x)) (MvPolynomial.map Complex.ofRealHom q)=0 ↔
    realEmbed x∈V ∧ MvPolynomial.eval (π x) q=0
  rw [hπ,MvPolynomial.eval_map]
  have h := MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) (π x) q
  change (Complex.ofReal (MvPolynomial.eval (π x) q)) =
    MvPolynomial.eval₂ (Complex.ofRealHom.comp (RingHom.id ℝ)) (realEmbed (π x)) q at h
  rw [RingHom.comp_id] at h
  rw [←h,Complex.ofReal_eq_zero]

lemma projected_fiber_card {n k : ℕ} {V : Set (ComplexCoords n)}
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n))⊆realPart V)
    (π : RealCoords n →L[ℝ] RealCoords k) (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k)
    (hπ : ∀ x,πC (realEmbed x)=realEmbed (π x)) (B : ℕ)
    (hfib : ∀ z,(V∩πC ⁻¹' {z}).Finite ∧ (V∩πC ⁻¹' {z}).ncard≤B) :
    ∀ y, (A.filter (fun x=>π x=y)).card≤B := by
  intro y
  obtain ⟨hf,hB⟩ := hfib (realEmbed y)
  apply le_trans (card_le_complex_ncard _ ?_ hf) hB
  intro x hx
  obtain ⟨ha,hx⟩ := Finset.mem_filter.mp hx
  exact ⟨hA ha,by change πC (realEmbed x)=realEmbed y; rw [hπ,hx]⟩

/-- The actual Barone--Basu count for both cut polynomials and the real
translated intersection, using the proved complex dimension drop and
sum-of-squares real equation. -/
lemma actual_component_cross_bound {n k B D : ℕ} (G : GeometryBridges n)
    {V : Set (ComplexCoords n)} (hV : IrredBudget k B V) (hp : (realPart V).Nonempty)
    (hl : ¬ ContainsRealLine (realPart V)) (hk : 2≤k) (hB : 1≤B) (hD : 4*B≤D)
    (π : RealCoords n →L[ℝ] RealCoords k) (q : MvPolynomial (Fin k) ℝ) (hq : q.totalDegree≤D)
    (t : RealCoords n) (ht : t≠0) :
    (componentsOf (doublyCut (realPart V) π {z | MvPolynomial.eval z q≠0} t)).Finite ∧
      ((componentsOf (doublyCut (realPart V) π {z | MvPolynomial.eval z q≠0} t)).ncard:ℝ)≤
        G.C*(B:ℝ)^n*(D:ℝ)^(k-1) := by
  let W := V∩translated V (realEmbed t)
  obtain ⟨m,P,hPV,hP⟩ := G.equations k B V hV
  obtain ⟨F,hF,hFW⟩ := translated_real_equation V P B hPV hP t
  have hd := translated_inter_dimension_drop hV.1 hp hl ht
  rw [hV.2.1] at hd
  have hW := inter_algebraic hV.1.1 (translated_algebraic hV.1.1 (realEmbed t))
  have hc := G.components k B D W hk hB hD hW hd F hF hFW π q hq t
  have he : doublyCut (realPart V) π {z | MvPolynomial.eval z q≠0} t =
      realPart W ∩ (⇑π) ⁻¹' {z | MvPolynomial.eval z q≠0} ∩
        (fun x=>π (x-t)) ⁻¹' {z | MvPolynomial.eval z q≠0} := by
    ext x
    simp only [doublyCut,mem_setOf_eq,mem_inter_iff,realPart,mem_preimage,W,translated,realEmbed_sub]
    tauto
  rw [he]
  exact hc

/-- Genuine connected cells and actual wall coupled to the original
induction interface. The external assumptions are exactly named geometric
inputs; there is no assumed additive-energy bound. -/
theorem actual_geometric_partition {n k B D : ℕ} (G : GeometryBridges n)
    (hk : 2≤k) (hB : 1≤B) (hD : 4*B≤D)
    {S : Set (RealCoords n)} (hS : RealIrredBudget n k B S)
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n))⊆S) :
    ∃ (W : Finset (RealCoords n)) (I : Finset ℕ) (cell : ℕ → Finset (RealCoords n))
      (S_W : Set (RealCoords n)),
      A = W ∪ I.biUnion cell ∧ W⊆A ∧ (∀ i∈I,cell i⊆A) ∧
      (I:Set ℕ).PairwiseDisjoint cell ∧
      (∀ i∈I,((cell i).card:ℝ)≤G.C*(B:ℝ)*(A.card:ℝ)/(D:ℝ)^k) ∧
      (∀ t : RealCoords n,t≠0 →
        (((I ×ˢ I).filter (fun p=>0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤
          G.C*(B:ℝ)^n*(D:ℝ)^(k-1)) ∧
      RealVarietyBudget n (k-1) (B*D) S_W ∧ (W:Set (RealCoords n))⊆S_W := by
  classical
  by_cases h0 : A=∅
  · subst A
    exact ⟨∅,∅,fun _=>∅,∅,by simp,by simp,by simp,by simp [Set.PairwiseDisjoint],
      by simp,by intro t ht; simp; exact mul_nonneg (mul_nonneg G.C_pos.le (by positivity)) (by positivity),realVariety_empty _ _ _,by simp⟩
  obtain ⟨V,hV,rfl,hl⟩ := hS
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  have hp : (realPart V).Nonempty := ⟨x,hA hx⟩
  obtain ⟨π,πC,hπ,honto,hfib⟩ := G.projection k B V hV hp hl
  have hD1 : 1≤D := by omega
  obtain ⟨q,hq0,hq,hbal⟩ := G.partition k B D V hV (A.image π) hk hD1
  let U : Set (RealCoords k) := {z | MvPolynomial.eval z q≠0}
  have hbalance : ∀ z∈U, (((A.image π).filter (fun y=>y∈connectedComponentIn U z)).card:ℝ)≤
      G.C*(A.card:ℝ)/(D:ℝ)^k := by
    intro z hz
    have hb := hbal z hz
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_image_le) G.C_pos.le)
      (by positivity))
  have hcross := actual_component_cross_bound G hV hp hl hk hB hD π q hq
  obtain ⟨W,I,cell,hwall,hcover,hWA,hcell,hdis,hsize,hpair⟩ :=
    actual_partition_transfer (realPart V) A hA π π.continuous U B
      (projected_fiber_card A hA π πC hπ B hfib) hbalance hcross
  let V_W := actualWall V πC q
  have hVW : VarietyBudget (k-1) (B*D) V_W := G.wall k B D V hV hk hD πC honto q hq0 hq
  have hlW : ¬ContainsRealLine (realPart V_W) := lineFree_of_subset inter_subset_left hl
  have hwallSub : (W:Set (RealCoords n))⊆realPart V_W := by
    intro x hx
    rw [show V_W=actualWall V πC q from rfl,actualWall_realPart π πC hπ q]
    have hh : x∈A ∧ π x∉U := by
      simpa only [hwall,Finset.mem_coe,Finset.mem_filter] using hx
    exact ⟨hA hh.1,not_not.mp hh.2⟩
  refine ⟨W,I,cell,realPart V_W,hcover,hWA,hcell,hdis,?_,hpair,⟨V_W,hVW,rfl,hlW⟩,hwallSub⟩
  intro i hi
  convert hsize i hi using 1
  ring

/-- Actual finite irreducible cover supplies the induction's decomposition
field, using a range reindexing and the genuine degree budgets. -/
lemma actual_decompose_range {n k B : ℕ} (hk : 2≤k) (hB0 : 1≤B)
    {S : Set (RealCoords n)} (hS : RealVarietyBudget n k B S)
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n))⊆S) :
    ∃ (m : ℕ) (part : ℕ → Finset (RealCoords n)),
      m≤B ∧ A=(Finset.range m).biUnion part ∧
      (∀ j∈Finset.range m,part j⊆A) ∧
      (∀ j∈Finset.range m,
        (∃ W : Set (RealCoords n),RealVarietyBudget n (k-1) B W ∧ (part j:Set (RealCoords n))⊆W) ∨
        (∃ W : Set (RealCoords n),RealIrredBudget n k B W ∧ (part j:Set (RealCoords n))⊆W)) := by
  obtain ⟨m,d,b,V,a,hm,hB,ha,ha1,hV⟩ := realVariety_decompose hS A hA
  let part : ℕ → Finset (RealCoords n) := fun i=>if hi : i < m then a ⟨i,hi⟩ else ∅
  have hb : ∀ i,b i≤B := fun i=>(Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans hB
  refine ⟨m,part,hm,?_,?_,?_⟩
  · rw [ha]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,by simpa [part] using hx⟩
    · intro hx
      obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
      have hlt := Finset.mem_range.mp hi
      exact Finset.mem_biUnion.mpr ⟨⟨i,hlt⟩,Finset.mem_univ _,by simpa [part,hlt] using hx⟩
  · intro i hi
    have hlt:=Finset.mem_range.mp hi
    simpa [part,hlt] using (ha1 ⟨i,hlt⟩).1
  · intro j hj
    have hj':=Finset.mem_range.mp hj
    let i : Fin m := ⟨j,hj'⟩
    have ha2 : (part j:Set (RealCoords n))⊆realPart (V i) := by simpa [part,hj',i] using (ha1 i).2
    have hir := irredBudget_degree_mono (hV i).2.1 (hb i)
    by_cases hd : d i=k
    · right
      exact ⟨realPart (V i),⟨V i,hd ▸ hir,rfl,(hV i).2.2⟩,ha2⟩
    · left
      have hdk : d i≤k-1 := by have hh:=(hV i).1; omega
      exact ⟨realPart (V i),⟨V i,varietyBudget_dim_mono (irred_to_variety hir) hdk,rfl,(hV i).2.2⟩,ha2⟩

/-- Concrete construction of all abstract induction fields from the
actual-algebraic class and the six named external geometry statements. -/
noncomputable def concretePartitioningInput (n : ℕ) (G : GeometryBridges n) :
    PartitioningInput (RealCoords n) where
  n := n
  C_n := G.C
  hC_n_pos := G.C_pos
  IsVariety := RealVarietyBudget n
  IsIrredVariety := RealIrredBudget n
  mono_dim := realVariety_mono_dim
  dim_zero_card_le := realVariety_dim_zero_bound
  dim_one_energy_le := by
    intro B S hS A hA
    exact_mod_cast realVariety_dim_one_bound G.bezout hS A hA
  decompose_irred := by
    intro k B V hk hB hV A hA
    exact actual_decompose_range hk hB hV A hA
  partition := by
    intro k B D V hk hB hD hV A hA
    exact actual_geometric_partition G hk hB hD hV A hA

/-- Actual R163 theorem with the external geometric results exposed and with
the genuine algebraic (rather than arbitrary abstract group) class. Uniform
constants in B, coefficients, finite sets and all degree/dimension bounds. -/
theorem actual_energy_epsilon (n : ℕ) (G : GeometryBridges n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) := by
  obtain ⟨C,L,hC,hL,h⟩ := thm_1_1_eps (concretePartitioningInput n G) k ε hε
  refine ⟨C,L,hC,hL,?_⟩
  intro B hB V hV hl A hA
  exact h B hB (realPart V) (show RealVarietyBudget n k B (realPart V) from ⟨V,hV,rfl,hl⟩) A hA

theorem actual_energy_log (n : ℕ) (G : GeometryBridges n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L := by
  obtain ⟨C,L,hC,hL,h⟩ := thm_1_1_log (concretePartitioningInput n G) k hk B hB
  refine ⟨C,L,hC,hL,?_⟩
  intro V hV hl A hA
  exact h (realPart V) (show RealVarietyBudget n k B (realPart V) from ⟨V,hV,rfl,hl⟩) A hA

end R163.Actual
