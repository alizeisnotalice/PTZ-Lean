import R163.ActualAlgebraic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators

lemma pointIdeal_injective {n : ℕ} :
    Function.Injective (fun x : ComplexCoords n => vanishingIdeal {x}) := by
  intro x y h
  funext i
  have hx : X i - C (x i) ∈ vanishingIdeal {x} := by
    rw [mem_vanishingIdeal_singleton_iff]
    simp
  change vanishingIdeal {x}=vanishingIdeal {y} at h
  rw [h,mem_vanishingIdeal_singleton_iff] at hx
  simp at hx
  exact (sub_eq_zero.mp hx).symm

/-- A finite-dimensional affine algebraic locus of Krull dimension zero has
finitely many actual complex points. Proof uses finitely many minimal prime
ideals of the Noetherian coordinate ring, rather than assuming a finite model. -/
theorem actual_zero_dim_finite {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hd : complexDimension V≤0) : V.Finite := by
  let I := vanishingIdeal V
  let R := CoordRing n ⧸ I
  letI : Ring.KrullDimLE 0 R := by
    rw [Ring.KrullDimLE,Order.krullDimLE_iff,Nat.cast_zero]
    exact hd
  have hfinite := Ideal.finite_minimalPrimes_of_isNoetherianRing (CoordRing n) I
  refine Set.Finite.of_finite_image (f:=fun x : ComplexCoords n => vanishingIdeal {x})
    (hfinite.subset ?_) pointIdeal_injective.injOn
  rintro M ⟨x,hx,rfl⟩
  let J := vanishingIdeal {x}
  have hIJ : I≤J := vanishingIdeal_anti_mono (singleton_subset_iff.mpr hx)
  let f := Ideal.Quotient.mk I
  have hprime : (J.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rw [Ideal.mk_ker]
    exact hIJ)
  rw [Ideal.minimalPrimes_eq_comap]
  refine ⟨J.map f,?_,?_⟩
  · exact Ring.KrullDimLE.mem_minimalPrimes_iff.mpr ⟨hprime,bot_le⟩
  · rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,
      show RingHom.ker f=I from Ideal.mk_ker]
    exact sup_eq_left.mpr hIJ

/-- Geometric degree bounded in the actual affine-section cardinality
formulation: upper bound on all finite intersections with affine fibers
of a linear map to the coordinate-dimensional target.  Equivalence to
projective degree, via generic transverse sections and Bezout, is an
additional algebraic-geometry theorem, not proved by this definition. -/
def AffineDegreeLE {n : ℕ} (V : Set (ComplexCoords n)) (d B : ℕ) : Prop :=
  ∀ (L : ComplexCoords n →ₗ[ℂ] ComplexCoords d) (z : ComplexCoords d),
    (V ∩ L ⁻¹' {z}).Finite → (V ∩ L ⁻¹' {z}).ncard≤B

lemma actual_zero_dim_card {n : ℕ} {V : Set (ComplexCoords n)} (B : ℕ)
    (hV : IsAlgebraic V) (hd : complexDimension V≤0) (hB : AffineDegreeLE V 0 B) :
    V.ncard≤B := by
  have hf := actual_zero_dim_finite hV hd
  let L : ComplexCoords n →ₗ[ℂ] ComplexCoords 0 := 0
  have he : V∩L ⁻¹' {0}=V := by
    ext x
    simp [L]
  have h := hB L 0 (he.symm ▸ hf)
  rwa [he] at h

/-- Actual irreducible closed complex loci with a finite dimension number
and geometric affine-section degree budget. -/
def IrredBudget {n : ℕ} (k B : ℕ) (V : Set (ComplexCoords n)) : Prop :=
  IsIrreducibleAlgebraic V ∧ complexDimension V = (k:WithBot ℕ∞) ∧
    1≤B ∧ AffineDegreeLE V k B

/-- Actual finite irreducible algebraic cover, recording dimension bounds
and the sum of affine-section degrees, rather than treating a variety as
an unspecified predicate on a group. -/
def VarietyBudget {n : ℕ} (k B : ℕ) (V : Set (ComplexCoords n)) : Prop :=
  ∃ (m : ℕ) (part : Fin m → Set (ComplexCoords n)) (d b : Fin m → ℕ),
    V=(⋃ i,part i) ∧ (∀ i,d i≤k ∧ IrredBudget (d i) (b i) (part i)) ∧ ∑ i,b i≤B

lemma irred_to_variety {n k B : ℕ} {V : Set (ComplexCoords n)} (h : IrredBudget k B V) :
    VarietyBudget k B V := by
  refine ⟨1,fun _=>V,fun _=>k,fun _=>B,?_,fun i=>⟨le_rfl,h⟩,?_⟩
  · rw [Set.iUnion_const]
  · simp

lemma irredBudget_degree_mono {n k B B' : ℕ} {V : Set (ComplexCoords n)}
    (h : IrredBudget k B V) (hB : B≤B') : IrredBudget k B' V :=
  ⟨h.1,h.2.1,h.2.2.1.trans hB,fun L z hf=>(h.2.2.2 L z hf).trans hB⟩

lemma varietyBudget_dim_mono {n k k' B : ℕ} {V : Set (ComplexCoords n)}
    (h : VarietyBudget k B V) (hk : k≤k') : VarietyBudget k' B V := by
  obtain ⟨m,p,d,b,hV,hp,hB⟩ := h
  exact ⟨m,p,d,b,hV,fun i=>⟨(hp i).1.trans hk,(hp i).2⟩,hB⟩

end R163.Actual

namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
attribute [local instance] Classical.propDecidable

lemma dim_le_zero_of_add_one_le_one {a : WithBot ℕ∞} (h : a+1≤1) : a≤0 := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have hh : (⊤:ℕ∞)+1≤1 := by exact_mod_cast h
      simp at hh
    | coe a =>
      have hh : a+1≤1 := by exact_mod_cast h
      have ha : a=0 := by omega
      simp [ha]

/-- Actual zero-dimensional intersection for irreducible curves, independent
of the numerical degree bound on that intersection. -/
theorem curve_intersection_finite {n : ℕ} {V : Set (ComplexCoords n)} (B : ℕ)
    (hV : IrredBudget 1 B V) (hp : (realPart V).Nonempty)
    (hline : ¬ ContainsRealLine (realPart V)) {t : RealCoords n} (ht : t≠0) :
    (V∩translated V (realEmbed t)).Finite := by
  apply actual_zero_dim_finite (inter_algebraic hV.1.1 (translated_algebraic hV.1.1 _))
  apply dim_le_zero_of_add_one_le_one
  have h := translated_inter_dimension_drop hV.1 hp hline ht
  simpa [hV.2.1] using h

/-- Actual irreducible component subsets carry the line exclusion property. -/
lemma lineFree_of_subset {n : ℕ} {V W : Set (ComplexCoords n)}
    (h : W⊆V) (hV : ¬ ContainsRealLine (realPart V)) :
    ¬ ContainsRealLine (realPart W) := by
  rintro ⟨p,v,hv,hl⟩
  exact hV ⟨p,v,hv,fun t => h (hl t)⟩

lemma card_le_complex_ncard {n : ℕ} {V : Set (ComplexCoords n)}
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n))⊆realPart V)
    (hfin : V.Finite) : A.card≤V.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card V hfin]
  apply Finset.card_le_card_of_injOn realEmbed
  · intro x hx
    exact hfin.mem_toFinset.mpr (hA hx)
  · intro x _ y _ hxy
    funext i
    have hi := congrFun hxy i
    change (x i:ℂ)=(y i:ℂ) at hi
    exact_mod_cast hi

def RealVarietyBudget (n k B : ℕ) (S : Set (RealCoords n)) : Prop :=
  ∃ V : Set (ComplexCoords n), VarietyBudget k B V ∧ S=realPart V ∧ ¬ContainsRealLine S

def RealIrredBudget (n k B : ℕ) (S : Set (RealCoords n)) : Prop :=
  ∃ V : Set (ComplexCoords n), IrredBudget k B V ∧ S=realPart V ∧ ¬ContainsRealLine S

lemma realVariety_mono_dim {n k k' B : ℕ} {S : Set (RealCoords n)}
    (hk : k≤k') (h : RealVarietyBudget n k B S) : RealVarietyBudget n k' B S := by
  obtain ⟨V,hV,hS,hl⟩ := h
  exact ⟨V,varietyBudget_dim_mono hV hk,hS,hl⟩

/-- Exact finite input component decomposition by the actual irreducible
cover. It may overlap on boundaries (the energy union estimate is designed
for this), so no extra disjointness assumption is needed. -/
lemma realVariety_decompose {n k B : ℕ} {S : Set (RealCoords n)}
    (hS : RealVarietyBudget n k B S) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆S) :
    ∃ (m : ℕ) (d b : Fin m → ℕ) (V : Fin m → Set (ComplexCoords n))
      (part : Fin m → Finset (RealCoords n)),
      m≤B ∧ (∑ i,b i)≤B ∧
      A=Finset.univ.biUnion part ∧
      (∀ i,part i⊆A ∧ (part i:Set (RealCoords n))⊆realPart (V i)) ∧
      (∀ i,d i≤k ∧ IrredBudget (d i) (b i) (V i) ∧ ¬ContainsRealLine (realPart (V i))) := by
  obtain ⟨V,hV,hS,hl⟩ := hS
  obtain ⟨m,p,d,b,hVp,hp,hB⟩ := hV
  let part : Fin m → Finset (RealCoords n) := fun i=>A.filter (fun x=>x∈realPart (p i))
  have hbi : ∀ i,1≤b i := fun i=>(hp i).2.2.2.1
  have hm : m≤B := by
    calc
      m = ∑ _i : Fin m,1 := by simp
      _ ≤ ∑ i,b i := Finset.sum_le_sum (fun i _=>hbi i)
      _ ≤ B := hB
  have hpc : ∀ i,p i⊆V := fun i=> by rw [hVp]; exact subset_iUnion p i
  refine ⟨m,d,b,p,part,hm,hB,?_,fun i=>⟨Finset.filter_subset _ _,fun x hx=>(Finset.mem_filter.mp hx).2⟩,
    fun i=>⟨(hp i).1,(hp i).2,lineFree_of_subset (hpc i) (hS ▸ hl)⟩⟩
  ext x
  constructor
  · intro hx
    have hxV : realEmbed x∈V := by
      have hh := hA hx
      rw [hS] at hh
      exact hh
    rw [hVp,mem_iUnion] at hxV
    obtain ⟨i,hi⟩ := hxV
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hi⟩⟩
  · intro hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1

theorem realVariety_dim_zero_bound {n B : ℕ} {S : Set (RealCoords n)}
    (hS : RealVarietyBudget n 0 B S) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆S) : A.card≤B := by
  obtain ⟨m,d,b,V,part,hm,hB,hAp,hpart,hVp⟩ := realVariety_decompose hS A hA
  have hd : ∀ i,d i=0 := fun i=>Nat.eq_zero_of_le_zero (hVp i).1
  have hp : ∀ i, (part i).card≤b i := by
    intro i
    have hv := (hVp i).2.1
    rw [hd i] at hv
    have hdim : complexDimension (V i)≤0 := hv.2.1.le
    exact (card_le_complex_ncard _ (hpart i).2 (actual_zero_dim_finite hv.1.1 hdim)).trans
      (actual_zero_dim_card _ hv.1.1 hdim hv.2.2.2)
  rw [hAp]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i _=>hp i)).trans hB)

end R163.Actual
