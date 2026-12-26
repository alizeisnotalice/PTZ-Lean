import R339.CSWZMatrixSpreadScales
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def indexedCellUnion {I:Type*}{D:ℕ}(cells:I→Set (Param D))(F:Finset I):Set (Param D) := ⋃i∈F,cells i
def IndexedLiteralSpread {I:Type*}{k m:ℕ}(j:ℕ)(cells:I→Set (Param (k*m)))(F:Finset I)(γ C:ℝ):Prop := 
  ∀T⊆F,∀ℓ:ℕ,(∀θ∈indexedCellUnion cells T,ℓ ≤ (literalSingularScales (indexedCellUnion cells T) θ j γ).card)→
    (T.card:ℝ) ≤ C*(2:ℝ)^(-γ*(ℓ:ℝ))*(F.card:ℝ)

def indexedOutput {I:Type*}{k m:ℕ}(δ:ℝ)(center:I→Param (k*m))(b:Param m)(i:I):Param k := snap δ (slopeApply (center i) b)

lemma indexedOutput_grid {I:Type*}{k m:ℕ}(δ:ℝ)(center:I→Param (k*m))(b:Param m)(F:Finset I):
    GridPoints δ (F.image (indexedOutput δ center b)) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,rfl⟩

lemma indexedOutput_near {I:Type*}{k m:ℕ}{δ:ℝ}(hδ:0 < δ)(center:I→Param (k*m))(b:Param m)(g:I)
    {θ:Param (k*m)}(h:dist θ (center g) ≤ δ):
    dist (indexedOutput δ center b g) (slopeApply θ b) ≤ (normalL1 b+1)*δ := by
  have hN:0 ≤ normalL1 b := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have h1:dist (indexedOutput δ center b g) (slopeApply (center g) b) ≤ δ := by
    rw [dist_comm]
    exact snap_dist hδ _
  have h2:dist (slopeApply (center g) b) (slopeApply θ b) ≤ normalL1 b*δ := 
    (slopeApply_dist _ _ b).trans (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using h) hN)
  have H := dist_triangle (indexedOutput δ center b g) (slopeApply (center g) b) (slopeApply θ b)
  linarith only [H,h1,h2]

/-- The literal model-plane pullback for arbitrary actual
indexed fine cells. In the application, these are the
actual signed dyadic grid cells, so the theorem makes no
assumption that any desired projection inequality holds. -/
theorem indexed_singular_pullback {I:Type*}{k m:ℕ}{δ:ℝ}(hδ:0 < δ)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ δ)
    (b:Param m)(hb:b≠0)(Q:Finset (Param k))
    (θ:Param (k*m))(g:I)(hg:g∈F)(hθ:θ∈cells g)
    (r s β γ:ℝ)(hr:0 < r)(hs:0 < s)(hγ:0 < γ)
    (hNear:2*(normalL1 b+1)*δ+normalL1 b*s ≤ r/((k:ℝ)+1))
    (hTube:β*r+(normalL1 b+1)*δ < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1)))
    (H:actualSingular (Q:Set (Param k)) (indexedOutput δ center b g) r β):
    LiteralSingular (indexedCellUnion cells (F.filter fun i=>indexedOutput δ center b i∈Q)) θ s γ := by
  obtain ⟨v,c,hv,hH⟩ := H
  have hv':v≠0 := by intro h;rw [h] at hv;simp [unitL1] at hv
  refine ⟨v,b,c,hv',hb,?_⟩
  intro ψ hψ hD
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hψ
  obtain ⟨hiF,hiCell⟩ := Set.mem_iUnion.mp hi
  obtain ⟨hiF',hIQ⟩ := Finset.mem_filter.mp hiF
  have hB:0 < normalL1 b := normalL1_pos hb
  have h1 := indexedOutput_near hδ center b i (hCell i hiF' ψ hiCell)
  have h2 := indexedOutput_near hδ center b g (hCell g hg θ hθ)
  have h3:dist (slopeApply ψ b) (slopeApply θ b) < normalL1 b*s := 
    (slopeApply_dist ψ θ b).trans_lt (mul_lt_mul_of_pos_left ((dist_le_euclideanDist ψ θ).trans_lt hD) hB)
  have h4:dist (indexedOutput δ center b i) (indexedOutput δ center b g) < r/((k:ℝ)+1) := by
    have hT1 := dist_triangle (indexedOutput δ center b i) (slopeApply ψ b) (indexedOutput δ center b g)
    have hT2 := dist_triangle (slopeApply ψ b) (slopeApply θ b) (indexedOutput δ center b g)
    rw [dist_comm (slopeApply θ b)] at hT2
    linarith only [hT1,hT2,h1,h2,h3,hNear]
  have hDot := hH (indexedOutput δ center b i) hIQ h4
  have hD2 := dot_le_dist v (slopeApply ψ b) (indexedOutput δ center b i) hv
  rw [dist_comm] at hD2
  have hD3:|scalarDot v (slopeApply ψ b)-c| ≤ β*r+(normalL1 b+1)*δ := by
    have hT := abs_add_le (scalarDot v (slopeApply ψ b)-scalarDot v (indexedOutput δ center b i))
      (scalarDot v (indexedOutput δ center b i)-c)
    rw [show scalarDot v (slopeApply ψ b)-scalarDot v (indexedOutput δ center b i)+(scalarDot v (indexedOutput δ center b i)-c)=scalarDot v (slopeApply ψ b)-c by ring] at hT
    linarith only [hT,hDot,hD2,h1]
  exact literal_tube_of_model_dot v b ψ c (γ*s) hv hb (mul_pos hγ hs) (hD3.trans_lt hTube)
end
end R339.CSWZ
