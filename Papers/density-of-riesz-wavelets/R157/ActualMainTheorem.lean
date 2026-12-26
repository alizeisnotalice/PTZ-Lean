import R157.ActualLatticeDensity
import R157.SourceTranslationConvention
import R157.ActualPhysicalSynthesis
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
variable {d:ℕ}
/-- Exact source Theorem 1.1 including the paper's translation sign,
every positive dimension, every expansive real matrix, every full-rank
lattice, actual complex L², and the real-valued option. -/
theorem actual_source_Riesz_density (A M:Aut (d+1))(hA:Expansive A)(f:FreqL2 (d+1)){ε:ℝ}(hε:0<ε):
    ∃g:FreqL2 (d+1),SourceLatticeRieszWavelet A M g∧‖g-f‖<ε∧
      CompactFourierAnnulus (actualFourier _ g)∧(realLp f→ realLp g):=by
  obtain ⟨g,h1,h2,h3,h4⟩:=actual_lattice_Riesz_density_real_aware A M hA f hε
  exact ⟨g,(source_translation_Riesz_equiv A M g).2 h1,h2,h3,h4⟩

end
end R157
