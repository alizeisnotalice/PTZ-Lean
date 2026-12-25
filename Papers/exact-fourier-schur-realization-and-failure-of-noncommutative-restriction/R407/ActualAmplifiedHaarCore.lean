import R407.ActualRestrictionLimit
import R407.ActualAmplifiedBochner
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
variable {Γ K:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable [Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]

def ampEntry (i j:K)(z:Γ×Γ):(Γ×K)×(Γ×K):=((z.1,i),(z.2,j))
lemma ampEntry_injective (i j:K):Function.Injective (ampEntry (Γ:=Γ) i j):=by
  intro x y h
  exact Prod.ext (congrArg (fun z:(Γ×K)×(Γ×K)=>z.1.1) h) (congrArg (fun z:(Γ×K)×(Γ×K)=>z.2.1) h)

def ampCoreSlice (i j:K)(a:((Γ×K)×(Γ×K))→₀ℂ):Γ×Γ→₀ℂ:=
  Finsupp.comapDomain (ampEntry i j) a (ampEntry_injective i j).injOn
@[simp] lemma ampCoreSlice_apply (i j:K)(a:((Γ×K)×(Γ×K))→₀ℂ)(t s:Γ):
    ampCoreSlice i j a (t,s)=a ((t,i),(s,j)):=rfl
lemma ampCoreSlice_zero (i j:K):ampCoreSlice (Γ:=Γ) i j 0=0:=by ext ⟨t,s⟩;simp
lemma ampCoreSlice_add (i j:K)(a b:((Γ×K)×(Γ×K))→₀ℂ):
    ampCoreSlice i j (a+b)=ampCoreSlice i j a+ampCoreSlice i j b:=by ext ⟨t,s⟩;simp
lemma ampCoreSlice_smul (i j:K)(c:ℂ)(a:((Γ×K)×(Γ×K))→₀ℂ):
    ampCoreSlice i j (c•a)=c•ampCoreSlice i j a:=by ext ⟨t,s⟩;simp

def ampSimpleSlice (i j:K)(q:FiniteCoreSimple (Γ:=Γ×K) D):FiniteCoreSimple (Γ:=Γ) D:=by
  refine ⟨q.val.map (ampCoreSlice i j),?_⟩
  apply (measure_mono _).trans_lt q.property
  intro x hx hz
  apply hx
  change ampCoreSlice i j (q.val x)=0
  rw [hz,ampCoreSlice_zero]
@[simp] lemma ampSimpleSlice_apply (i j:K)(q:FiniteCoreSimple (Γ:=Γ×K) D)(x:D)(t s:Γ):
    (ampSimpleSlice D i j q).val x (t,s)=q.val x ((t,i),(s,j)):=rfl
lemma ampSimpleSlice_add (i j:K)(q r:FiniteCoreSimple (Γ:=Γ×K) D):
    ampSimpleSlice D i j (q+r)=ampSimpleSlice D i j q+ampSimpleSlice D i j r:=by
  apply Subtype.ext
  ext x a
  rcases a with ⟨t,s⟩
  simp
lemma ampSimpleSlice_smul (i j:K)(c:ℂ)(q:FiniteCoreSimple (Γ:=Γ×K) D):
    ampSimpleSlice D i j (c•q)=c•ampSimpleSlice D i j q:=by
  apply Subtype.ext
  ext x a
  rcases a with ⟨t,s⟩
  simp
lemma ampSimpleSlice_schur (m:Γ→ℂ)(i j:K)(q:FiniteCoreSimple (Γ:=Γ×K) D):
    ampSimpleSlice D i j (sparseSchurSimple D (fun z:Γ×K=>m z.1) q)=sparseSchurSimple D m (ampSimpleSlice D i j q):=by
  apply Subtype.ext
  ext x a
  rcases a with ⟨t,s⟩
  change m (t*s⁻¹)*q.val x ((t,i),(s,j))=m (t*s⁻¹)*q.val x ((t,i),(s,j))
  rfl

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

abbrev AmpPhysicalHaar (K:Type*) [Fintype K]:Type _:=K→K→HaarHilbert (actualHaar ρ)
/-- Physical Hilbert coefficient array for the true matrix amplification.
The finite index is a matrix row/column, NOT a new group acting on V. -/
def ampHaarCoreMap :FiniteCoreSimple (Γ:=Γ×K) D→ₗ[ℂ]AmpPhysicalHaar ρ K where
  toFun q i j:=actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j q)
  map_add' q r:=by funext i j;rw [ampSimpleSlice_add,map_add];rfl
  map_smul' c q:=by funext i j;rw [ampSimpleSlice_smul,map_smul];rfl

def ampPhysicalMul (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C):
    AmpPhysicalHaar ρ K→L[ℂ]AmpPhysicalHaar ρ K where
  toLinearMap:={
    toFun:=fun f i j=>haarGeneralMul ρ M hM hC (f i j)
    map_add':=by intro f g;funext i j;change _=haarGeneralMul ρ M hM hC (f i j)+haarGeneralMul ρ M hM hC (g i j);exact map_add _ _ _
    map_smul':=by intro c f;funext i j;change haarGeneralMul ρ M hM hC (c•f i j)=c•haarGeneralMul ρ M hM hC (f i j);exact (haarGeneralMul ρ M hM hC).map_smul c (f i j) }
  cont:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (haarGeneralMul ρ M hM hC).continuous.comp ((continuous_apply j).comp (continuous_apply i))

variable (p:ℝ)[Fact (1≤p)]
def ampActualHaarTracePair:FiniteCoreSimple (Γ:=Γ×K) D→ₗ[ℂ](AmpPhysicalHaar ρ K×ActualTraceLpCompletion (Γ:=Γ×K) D hD p):=
  (ampHaarCoreMap D hD ρ hdis e he).prod (actualTraceSimpleCompletionMap D hD p)
def ampActualCommonGraph:Submodule ℂ (AmpPhysicalHaar ρ K×ActualTraceLpCompletion (Γ:=Γ×K) D hD p):=
  (LinearMap.range (ampActualHaarTracePair D hD ρ hdis e he p)).topologicalClosure

def IsAmpActualFourierExtension (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p):Prop:=
  ∀q:FiniteCoreSimple (Γ:=Γ×K) D,
    (ampPhysicalMul (K:=K) ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he q),
      T (actualTraceSimpleCompletionMap D hD p q))∈ampActualCommonGraph D hD ρ hdis e he p

/-- At every genuine finite matrix level the ambient constant-label
operator is exactly the entrywise physical Fourier extension on the
full common sparse matrix core. -/
theorem amp_constant_actualFourierExtension (m:Γ→ℂ){C C':ℝ}(hm:∀g,‖m g‖≤C')
    (h:finiteLabelSchurBound (fun z:Γ×K=>m z.1) p C):
    IsAmpActualFourierExtension D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd)
      (fun z=>hm z.2) (actualAmbientSchur D hD p (fun z:Γ×K=>m z.1) h):=by
  intro q
  apply Submodule.le_topologicalClosure
  refine ⟨sparseSchurSimple D (fun z:Γ×K=>m z.1) q,?_⟩
  apply Prod.ext
  · funext i j
    change actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j (sparseSchurSimple D (fun z:Γ×K=>m z.1) q))=
      haarLabelMul ρ m hm (actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j q))
    rw [ampSimpleSlice_schur,actualHaarCoreMap_schur]
  · exact (actualAmbientSchur_on_simple D hD p (fun z:Γ×K=>m z.1) h q).symm

end
end R407
