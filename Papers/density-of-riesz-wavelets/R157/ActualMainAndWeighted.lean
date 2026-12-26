import R157.ActualWeightedLatticeDensity
import R157.ActualMainTheorem
import R157.ActualPhysicalSynthesis
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
variable {d:ℕ}
/-- Exact countable indexed source weighted Fourier-density receiver.
The source convention is the actual negative translation lattice. -/
theorem actual_source_weighted_density (A M:Aut (d+1))(hA:Expansive A)
    (f:X (d+1)→ℂ)(hf:Measurable f)(p:ℕ→ℝ)(w:ℕ→X (d+1)→ℝ≥0∞)
    (hp:∀i,1≤p i)(hW:∀i K,IsCompact K→(volume.withDensity (w i)) K<⊤)
    (hL:∀i,MemLp f (ENNReal.ofReal (p i)) (volume.withDensity (w i))):
    ∃g:ℕ→FreqL2 (d+1),
      (∀n,SourceLatticeRieszWavelet A M (g n)∧CompactFourierAnnulus (actualFourier _ (g n)))∧
      (∀i,Tendsto (fun n=>eLpNorm (fun x=>actualFourier _ (g n) x-f x)
        (ENNReal.ofReal (p i)) (volume.withDensity (w i))) atTop (𝓝 0))∧
      (ConjugateSymmetric f→∀n,realLp (g n)):=by
  obtain ⟨g,h1,h2,h3⟩:=actual_weighted_lattice_density A M hA f hf p w hp hW hL
  exact ⟨g,fun n=>⟨(source_translation_Riesz_equiv A M (g n)).2 (h1 n).1,(h1 n).2⟩,h2,h3⟩

/-- Every finite or countably infinite index set, including the empty
set. A default weight 0 is used only at unused indices. -/
theorem actual_source_weighted_countable {ι:Type*}[Countable ι]
    (A M:Aut (d+1))(hA:Expansive A)
    (f:X (d+1)→ℂ)(hf:Measurable f)(p:ι→ℝ)(w:ι→X (d+1)→ℝ≥0∞)
    (hp:∀i,1≤p i)(hW:∀i K,IsCompact K→(volume.withDensity (w i)) K<⊤)
    (hL:∀i,MemLp f (ENNReal.ofReal (p i)) (volume.withDensity (w i))):
    ∃g:ℕ→FreqL2 (d+1),
      (∀n,SourceLatticeRieszWavelet A M (g n)∧CompactFourierAnnulus (actualFourier _ (g n)))∧
      (∀i,Tendsto (fun n=>eLpNorm (fun x=>actualFourier _ (g n) x-f x)
        (ENNReal.ofReal (p i)) (volume.withDensity (w i))) atTop (𝓝 0))∧
      (ConjugateSymmetric f→∀n,realLp (g n)):=by
  classical
  obtain ⟨e,he⟩:=Countable.exists_injective_nat ι
  let q:ℕ→ℝ:=fun k=>if H:∃i,e i=k then p (Classical.choose H) else 2
  let v:ℕ→X (d+1)→ℝ≥0∞:=fun k=>if H:∃i,e i=k then w (Classical.choose H) else 0
  have hq:∀k,1≤q k:=by
    intro k;unfold q;split_ifs;exact hp _;norm_num
  have hv:∀k K,IsCompact K→(volume.withDensity (v k)) K<⊤:=by
    intro k K hK;unfold v;split_ifs
    · exact hW _ _ hK
    · simp
  have hqv:∀k,MemLp f (ENNReal.ofReal (q k)) (volume.withDensity (v k)):=by
    intro k;unfold q v
    split_ifs
    · exact hL _
    · simp
  obtain ⟨g,h1,h2,h3⟩:=actual_source_weighted_density A M hA f hf q v hq hv hqv
  refine ⟨g,h1,?_ ,h3⟩
  intro i
  have H:∃j,e j=e i:=⟨i,rfl⟩
  have hI:Classical.choose H=i:=he (Classical.choose_spec H)
  have hiP:q (e i)=p i:=by unfold q;rw [dif_pos H,hI]
  have hiW:v (e i)=w i:=by unfold v;rw [dif_pos H,hI]
  simpa only [hiP,hiW] using h2 (e i)
end
end R157
