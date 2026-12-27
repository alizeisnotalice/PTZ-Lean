import PlanarFourier.OSTModelRoot
namespace PlanarFourier.OST
open MeasureTheory Set Real Complex
open scoped Classical FourierTransform SchwartzMap Topology
noncomputable section

abbrev TimeL2 := Lp ℂ 2 (volume:Measure ℝ)

def tileRoot {ρ:TreeClass}(P:MultiTile ρ)(ξ:ℝ):ℝ :=
  modelRoot ρ ((ξ-P.freq.center)/P.freq.len)

def tileFourier {ρ:TreeClass}(P:MultiTile ρ)(ξ:ℝ):ℂ :=
  (Real.sqrt P.time.len:ℂ)*(tileRoot P ξ:ℂ)*PlanarFourier.cis2pi (-P.time.center*ξ)

lemma tileRoot_smooth {ρ:TreeClass}(P:MultiTile ρ):ContDiff ℝ (↑(⊤:ℕ∞)) (tileRoot P):=by
  unfold tileRoot
  exact (modelRoot_smooth ρ).comp (by fun_prop)
lemma tileFourier_smooth {ρ:TreeClass}(P:MultiTile ρ):ContDiff ℝ (↑(⊤:ℕ∞)) (tileFourier P):=by
  unfold tileFourier
  refine (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (tileRoot_smooth P))).mul ?_
  unfold PlanarFourier.cis2pi
  have hp:ContDiff ℝ (↑(⊤:ℕ∞)) (fun ξ:ℝ=>(2*Real.pi)*(-P.time.center*ξ)):=
    contDiff_const.mul (contDiff_const.mul contDiff_id)
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hp).mul contDiff_const)
lemma tileRoot_outside {ρ:TreeClass}(P:MultiTile ρ){ξ:ℝ}
    (h:13/25*P.freq.len≤|ξ-P.freq.center|):tileRoot P ξ=0:=by
  unfold tileRoot
  apply modelRoot_outside
  rw [abs_div,abs_of_pos P.freq.len_pos,le_div_iff₀ P.freq.len_pos]
  exact h
lemma tileFourier_compact {ρ:TreeClass}(P:MultiTile ρ): HasCompactSupport (tileFourier P):=by
  apply HasCompactSupport.intro (isCompact_Icc (a:=P.freq.center-13/25*P.freq.len)
    (b:=P.freq.center+13/25*P.freq.len))
  intro ξ hξ
  have h:13/25*P.freq.len≤|ξ-P.freq.center|:=by
    change ¬(P.freq.center-13/25*P.freq.len≤ξ∧ξ≤P.freq.center+13/25*P.freq.len) at hξ
    by_contra hn
    have hab:=abs_lt.mp (lt_of_not_ge hn)
    exact hξ ⟨by linarith [hab.1],by linarith [hab.2]⟩
  simp [tileFourier,tileRoot_outside P h]

def tileFrequency {ρ:TreeClass}(P:MultiTile ρ):𝓢(ℝ,ℂ):=
  schwartzCompactReal (tileFourier P) (tileFourier_smooth P) (tileFourier_compact P)

def tileSchwartz {ρ:TreeClass}(P:MultiTile ρ):𝓢(ℝ,ℂ):=
  (SchwartzMap.fourierTransformCLE ℂ).symm (tileFrequency P)
def tilePhysical {ρ:TreeClass}(P:MultiTile ρ):ℝ→ℂ := tileSchwartz P
def tileVector {ρ:TreeClass}(P:MultiTile ρ):TimeL2 := (tileSchwartz P).toLp 2 volume
def packetCoefficient {ρ:TreeClass}(f:TimeL2)(P:MultiTile ρ):ℂ :=
  inner ℂ (tileVector P) f
lemma tileSchwartz_fourier {ρ:TreeClass}(P:MultiTile ρ):
    SchwartzMap.fourierTransformCLE ℂ (tileSchwartz P)=tileFrequency P:=
  (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply _
lemma tilePhysical_integrable {ρ:TreeClass}(P:MultiTile ρ):Integrable (tilePhysical P) volume:=
  (tileSchwartz P).integrable
lemma tilePhysical_measurable {ρ:TreeClass}(P:MultiTile ρ):Measurable (tilePhysical P):=
  (tileSchwartz P).continuous.measurable

end
end PlanarFourier.OST
