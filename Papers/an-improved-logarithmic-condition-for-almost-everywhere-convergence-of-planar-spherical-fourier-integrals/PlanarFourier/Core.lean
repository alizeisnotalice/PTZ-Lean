import R210.ActualSpectralSupport
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric Function
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual planar L² and unitary Plancherel Fourier transform, with
the existing validated exp(-2πi x·ξ) convention. -/
abbrev E := R210.Actual.Plane
abbrev ActualL2 := R210.Actual.L2
abbrev FT := R210.Actual.F

def disk (r:ℝ):Set E:={ξ|‖ξ‖≤r}
def radialBand (a b:ℝ):Set E:={ξ|a<‖ξ‖∧‖ξ‖≤b}
def annulus :Set E:=radialBand 1 2

lemma disk_measurable (r:ℝ):MeasurableSet (disk r):=(isClosed_le continuous_norm continuous_const).measurableSet
lemma radialBand_measurable (a b:ℝ):MeasurableSet (radialBand a b):=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter (disk_measurable b)

lemma disk_eq_closedBall (r:ℝ):disk r=closedBall (0:E) r:=by
  ext ξ
  simp [disk,Metric.mem_closedBall,dist_zero_right]

lemma radialBand_subset_disk (a b:ℝ):radialBand a b⊆disk b:=fun _ hx=>hx.2

def indicatorSymbol (A:Set E)(hA:MeasurableSet A):Symbol:=⟨A.indicator (fun _=>1),measurable_const.indicator hA,⟨1,fun ξ=>by
  by_cases h:ξ∈A <;> simp [h]⟩⟩

lemma indicatorSymbol_apply (A:Set E)(hA:MeasurableSet A)(ξ:E):
    indicatorSymbol A hA ξ=if ξ∈A then 1 else 0:=rfl

lemma indicatorSymbol_bound (A:Set E)(hA:MeasurableSet A)(ξ:E):‖indicatorSymbol A hA ξ‖≤1:=by
  by_cases h:ξ∈A <;> simp [indicatorSymbol, h]

def diskSymbol (r:ℝ):Symbol:=indicatorSymbol (disk r) (disk_measurable r)
def bandSymbol (a b:ℝ):Symbol:=indicatorSymbol (radialBand a b) (radialBand_measurable a b)

lemma diskSymbol_compact (r:ℝ):CompactFrequency (diskSymbol r):=by
  refine ⟨r,fun ξ hξ=>?_⟩
  rw [←disk_eq_closedBall] at hξ
  simp [diskSymbol,indicatorSymbol_apply,hξ]

lemma bandSymbol_compact (a b:ℝ):CompactFrequency (bandSymbol a b):=by
  refine ⟨b,fun ξ hξ=>?_⟩
  rw [←disk_eq_closedBall] at hξ
  have hn : ξ ∉ radialBand a b := fun h => hξ (radialBand_subset_disk a b h)
  simp [bandSymbol,indicatorSymbol_apply,hn]

/-- Genuine partial Fourier integral, as a continuous function of x
for each radius, not a chosen pointwise representative of an L² class. -/
def S (f:ActualL2)(r:ℝ)(x:E):ℂ:=pointwiseT (diskSymbol r) f x

/-- Actual inverse Fourier band integral of a frequency-space L²
function. This is the manuscript's g rather than a physical input. -/
def bandInv (g:ActualL2)(a b:ℝ)(x:E):ℂ:=pointwiseT (bandSymbol a b) (FT.symm g) x

def P (g:ActualL2)(u:ℝ)(x:E):ℂ:=bandInv g 1 (1+u) x

def AnnularInput (g:ActualL2):Prop:=∀ᵐ ξ ∂(volume:Measure E),ξ ∉ annulus → g ξ = 0

lemma bandInv_eq_inverse (g:ActualL2)(a b:ℝ)(x:E):
    bandInv g a b x=𝓕⁻ (fun ξ=>bandSymbol a b ξ*g ξ) x:=by
  unfold bandInv pointwiseT
  rw [FT.apply_symm_apply]

lemma S_eq_inverse (f:ActualL2)(r:ℝ)(x:E):S f r x=𝓕⁻ (fun ξ=>diskSymbol r ξ*FT f ξ) x:=rfl

lemma S_ae (f:ActualL2)(r:ℝ):S f r=ᵐ[volume] T (diskSymbol r) f:=
  pointwiseT_ae _ (diskSymbol_compact r) f

lemma bandInv_ae (g:ActualL2)(a b:ℝ):bandInv g a b=ᵐ[volume] T (bandSymbol a b) (FT.symm g):=
  pointwiseT_ae _ (bandSymbol_compact a b) _

lemma S_continuous (f:ActualL2)(r:ℝ):Continuous (S f r):=pointwiseT_continuous _ (diskSymbol_compact r) f
lemma bandInv_continuous (g:ActualL2)(a b:ℝ):Continuous (bandInv g a b):=
  pointwiseT_continuous _ (bandSymbol_compact a b) _
lemma P_continuous (g:ActualL2)(u:ℝ):Continuous (P g u):=bandInv_continuous g 1 (1+u)

lemma bandSymbol_at (a b:ℝ)(ξ:E):bandSymbol a b ξ=if a<‖ξ‖∧‖ξ‖≤b then 1 else 0:=by
  simp [bandSymbol,indicatorSymbol_apply,radialBand]
lemma diskSymbol_at (r:ℝ)(ξ:E):diskSymbol r ξ=if ‖ξ‖≤r then 1 else 0:=rfl

lemma bandSymbol_eq_sub_disk {a b:ℝ}(hab:a≤b)(ξ:E):
    bandSymbol a b ξ=diskSymbol b ξ-diskSymbol a ξ:=by
  rw [bandSymbol_at,diskSymbol_at,diskSymbol_at]
  by_cases ha:‖ξ‖≤a
  · simp [ha,ha.trans hab,not_lt_of_ge ha]
  · by_cases hb:‖ξ‖≤b
    · simp [ha,hb,lt_of_not_ge ha]
    · simp [ha,hb]

lemma bandSymbol_split {a b c:ℝ}(hab:a≤b)(hbc:b≤c)(ξ:E):
    bandSymbol a c ξ=bandSymbol a b ξ+bandSymbol b c ξ:=by
  rw [bandSymbol_eq_sub_disk (hab.trans hbc),bandSymbol_eq_sub_disk hab,bandSymbol_eq_sub_disk hbc]
  ring

lemma bandInv_integrable (g:ActualL2)(a b:ℝ):Integrable (fun ξ=>bandSymbol a b ξ*g ξ) := by
  have H:=compact_frequency_integrable (bandSymbol a b) (bandSymbol_compact a b) (FT.symm g)
  rwa [FT.apply_symm_apply] at H

lemma bandInv_closed (g:ActualL2){a b:ℝ}(h:b≤a)(x:E):bandInv g a b x=0:=by
  rw [bandInv_eq_inverse,Real.fourierIntegralInv_eq']
  have H:(fun ξ:E=>bandSymbol a b ξ*g ξ)=0:=by
    funext ξ
    rw [bandSymbol_at]
    have hn : ¬ (a < ‖ξ‖ ∧ ‖ξ‖ ≤ b) := fun hx => (not_lt_of_ge hx.2) (h.trans_lt hx.1)
    simp [hn]
  have hzero (v:E):bandSymbol a b v*g v=0:=congrFun H v
  simp_rw [hzero,smul_zero]
  simp

lemma P_zero (g:ActualL2)(x:E):P g 0 x=0:=bandInv_closed g (by norm_num) x

lemma bandInv_split (g:ActualL2){a b c:ℝ}(hab:a≤b)(hbc:b≤c)(x:E):
    bandInv g a c x=bandInv g a b x+bandInv g b c x:=by
  simp only [bandInv_eq_inverse,Real.fourierIntegralInv_eq']
  have H:∀ξ:E,bandSymbol a c ξ*g ξ=bandSymbol a b ξ*g ξ+bandSymbol b c ξ*g ξ:=fun ξ=>by
    rw [bandSymbol_split hab hbc,add_mul]
  simp_rw [H,smul_add]
  have hInt (a b:ℝ) : Integrable (fun ξ:E =>
    Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • (bandSymbol a b ξ*g ξ)) := by
    apply (bandInv_integrable g a b).norm.mono'
    · exact (show Continuous (fun ξ:E=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)) from by fun_prop).measurable.aestronglyMeasurable.smul
        (bandInv_integrable g a b).aestronglyMeasurable
    · filter_upwards with ξ
      simp [norm_smul,Complex.norm_exp]
  exact integral_add (hInt a b) (hInt b c)

/-- Actual squared mass of an annular inverse transform, with the
integral on the true frequency band; all spectral orthogonality is
paid by Plancherel. -/
theorem bandInv_energy (g:ActualL2)(a b:ℝ):
    (∫ x,‖bandInv g a b x‖^2)=∫ ξ in radialBand a b,‖g ξ‖^2:=by
  calc
    (∫ x,‖bandInv g a b x‖^2)=(∫ x,‖T (bandSymbol a b) (FT.symm g) x‖^2):=by
      apply integral_congr_ae
      filter_upwards [bandInv_ae g a b] with x hx
      rw [hx]
    _=‖T (bandSymbol a b) (FT.symm g)‖^2:=(l2_energy _).symm
    _=‖frequency (bandSymbol a b) g‖^2:=by
      rw [←FT.norm_map (T _ _),T_fourier,FT.apply_symm_apply]
    _=(∫ ξ,‖frequency (bandSymbol a b) g ξ‖^2):=l2_energy _
    _=(∫ ξ in radialBand a b,‖g ξ‖^2):=by
      rw [←integral_indicator (radialBand_measurable a b)]
      apply integral_congr_ae
      filter_upwards [frequency_ae (bandSymbol a b) g] with ξ hξ
      rw [hξ]
      by_cases h:ξ∈radialBand a b
      · simp [bandSymbol,indicatorSymbol_apply,h]
      · simp [bandSymbol,indicatorSymbol_apply,h]

/-- Uniform spectral energy over actual disjoint frequency sets.
The family may vary with all geometric parameters. -/
theorem disjointBand_energy {ι:Type*}[Fintype ι](g:ActualL2)(a b:ι→ℝ)
    (h:Pairwise (Disjoint on fun i=>radialBand (a i) (b i))):
    ∑ i,‖T (bandSymbol (a i) (b i)) (FT.symm g)‖^2≤‖g‖^2:=by
  have HH:=frequency_energy_bound (fun i=>bandSymbol (a i) (b i)) (A:=1) (f:=FT.symm g) (by
    intro ξ
    have H:∀i,‖bandSymbol (a i) (b i) ξ‖^2=if ξ∈radialBand (a i) (b i) then 1 else 0:=by
      intro i;by_cases hi:ξ∈radialBand (a i) (b i) <;> simp [bandSymbol,indicatorSymbol_apply,hi]
    simp_rw [H]
    by_cases hs:∃i,ξ∈radialBand (a i) (b i)
    · obtain ⟨i,hi⟩:=hs
      have hj:∀k≠i,ξ∉radialBand (a k) (b k):=fun k hk hξ=>Set.disjoint_left.mp (h hk) hξ hi
      rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [hi,ite_true]
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro k hk;simp [hj k (Finset.ne_of_mem_erase hk)]
    · push_neg at hs
      simp [hs])
  simpa only [FT.symm.norm_map,one_mul] using HH

end
end PlanarFourier
