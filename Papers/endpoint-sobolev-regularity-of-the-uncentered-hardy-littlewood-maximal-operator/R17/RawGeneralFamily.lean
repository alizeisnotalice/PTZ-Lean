import R17.GeneralFullBVTheorem
import R17.GeneralSourceDensity
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
variable {d:ℕ}[Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I0:Type*}[Nonempty I0]

/-- Source literal real density given only a.e. bounds. The resulting
supremum agrees at every x with the verified GeneralPair operator. -/
def rawGeneralBand (L:I0→GeneralBody d ρ δ)(κ:I0→X d→ℝ)(g:X d→ℝ)(J:Set ℝ)(x:X d):ℝ:=
  sSup {a:ℝ|∃i:I0,∃r:ℝ,∃b:X d,r∈J∧b∈(L i).body∧a=∫z,g (x+r • (z-b))*κ i z}

theorem rawGeneralBand_clean (L:I0→GeneralBody d ρ δ)(κ:I0→X d→ℝ)
    (hi:∀i,Integrable (κ i) volume)(hn:∀i,∀ᵐz∂volume,0≤κ i z)
    (hb:∀i,∀ᵐz∂volume,κ i z≤B)
    (hs:∀i,∀ᵐz∂volume,z∉closedBall (0:X d) 1→κ i z=0)
    (hm:∀i,(∫z,κ i z)=1)(hB:0≤B):
    ∃F:I0→GeneralPair d B ρ δ,∀g J,rawGeneralBand L κ g J=generalBand F g J:=by
  choose k hk using (fun i=>general_density_of_ae (hi i) (hn i) (hb i) (hs i) (hm i) hB)
  let F:I0→GeneralPair d B ρ δ:=fun i=>⟨L i,k i⟩
  refine ⟨F,?_⟩
  intro g J
  funext x
  unfold rawGeneralBand generalBand
  congr 1
  ext a
  constructor
  · rintro ⟨i,r,b,hr,hb,ha⟩
    refine ⟨⟨i,r,hr,b,hb⟩,?_⟩
    rw [ha]
    change kernelAvg (k i) g (x-r • b) r=_
    rw [source_density_actual_average (k i) (hk i)]
    apply integral_congr_ae (Eventually.of_forall _)
    intro z
    congr 2
    rw [smul_sub]
    abel
  · rintro ⟨p,ha⟩
    refine ⟨p.i,p.r,p.b,p.hr,p.hb,?_⟩
    rw [←ha]
    change kernelAvg (k p.i) g (x-p.r • p.b) p.r=_
    rw [source_density_actual_average (k p.i) (hk p.i)]
    apply integral_congr_ae (Eventually.of_forall _)
    intro z
    congr 2
    rw [smul_sub]
    abel
end
end R17
