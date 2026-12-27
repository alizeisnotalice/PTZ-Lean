import PlanarFourier.OSTEnergyGeometry
import PlanarFourier.OSTPacketAnalytic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.Deriv.Support
namespace PlanarFourier.OST
open Set Filter MeasureTheory Complex Real
open scoped Classical BigOperators FourierTransform SchwartzMap
noncomputable section

abbrev invSchwartz (s:𝓢(ℝ,ℂ)):𝓢(ℝ,ℂ):=(SchwartzMap.fourierTransformCLE ℂ).symm s

def centeredDeriv (c:ℝ)(s:𝓢(ℝ,ℂ)):𝓢(ℝ,ℂ):=
  (-(2*Real.pi:ℂ)*Complex.I)⁻¹ • SchwartzMap.derivCLM ℂ s-(c:ℂ) • s

lemma inv_deriv_line (s:𝓢(ℝ,ℂ))(x:ℝ):
    invSchwartz (SchwartzMap.derivCLM ℂ s) x=(-(2*Real.pi:ℂ)*Complex.I*(x:ℂ))*invSchwartz s x:=by
  have h:=congrFun (Real.fourierIntegral_deriv s.integrable s.differentiable
    (SchwartzMap.derivCLM ℂ s).integrable) (-x)
  unfold invSchwartz
  rw [SchwartzMap.fourierTransformCLE_symm_apply,SchwartzMap.fourierTransformCLE_symm_apply,
    Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegralInv_eq_fourierIntegral_neg]
  simpa [SchwartzMap.derivCLM_apply,smul_eq_mul,Complex.ofReal_neg,mul_neg,neg_mul] using h

lemma inv_centeredDeriv (c:ℝ)(s:𝓢(ℝ,ℂ))(x:ℝ):
    invSchwartz (centeredDeriv c s) x=(x-c:ℝ) • invSchwartz s x:=by
  unfold centeredDeriv invSchwartz
  rw [map_sub,map_smul,map_smul,SchwartzMap.sub_apply,SchwartzMap.smul_apply,SchwartzMap.smul_apply]
  rw [inv_deriv_line]
  let a:ℂ:=-(2*Real.pi:ℂ)*Complex.I
  have hpi:a≠0:=by
    unfold a
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne'))) Complex.I_ne_zero
  change a⁻¹*(a*(x:ℂ)*invSchwartz s x)-(c:ℂ)*invSchwartz s x=(x-c:ℝ)•invSchwartz s x
  rw [Complex.real_smul]
  calc
    _=(a⁻¹*a)*((x:ℂ)*invSchwartz s x)-(c:ℂ)*invSchwartz s x:=by ring
    _=_:=by rw [inv_mul_cancel₀ hpi,one_mul];push_cast;ring

def weightedFrequency {ρ:TreeClass}(P:MultiTile ρ):𝓢(ℝ,ℂ):=
  tileFrequency P + (↑((P.time.len^2)⁻¹:ℝ):ℂ) • centeredDeriv P.time.center
    (centeredDeriv P.time.center (tileFrequency P))

def weightedSchwartz {ρ:TreeClass}(P:MultiTile ρ):𝓢(ℝ,ℂ):=invSchwartz (weightedFrequency P)
def weightedVector {ρ:TreeClass}(P:MultiTile ρ):TimeL2:=(weightedSchwartz P).toLp 2 volume

def polyWeight (I:Dyadic)(x:ℝ):ℝ:=1+((x-I.center)/I.len)^2
def smallWeight (I:Dyadic)(x:ℝ):ℝ:=(polyWeight I x)⁻¹

lemma polyWeight_ge (I:Dyadic)(x:ℝ):1≤polyWeight I x:=by unfold polyWeight;exact le_add_of_nonneg_right (sq_nonneg _)
lemma polyWeight_pos (I:Dyadic)(x:ℝ):0<polyWeight I x:=zero_lt_one.trans_le (polyWeight_ge I x)
lemma smallWeight_le (I:Dyadic)(x:ℝ):smallWeight I x≤1:=inv_le_one_of_one_le₀ (polyWeight_ge I x)

lemma weightedSchwartz_formula {ρ:TreeClass}(P:MultiTile ρ)(x:ℝ):
    weightedSchwartz P x=polyWeight P.time x • tilePhysical P x:=by
  unfold weightedSchwartz weightedFrequency
  rw [show invSchwartz (tileFrequency P + (↑((P.time.len^2)⁻¹:ℝ):ℂ) • centeredDeriv P.time.center
      (centeredDeriv P.time.center (tileFrequency P)))=
      invSchwartz (tileFrequency P)+(↑((P.time.len^2)⁻¹:ℝ):ℂ) • invSchwartz (centeredDeriv P.time.center
      (centeredDeriv P.time.center (tileFrequency P))) from by unfold invSchwartz;rw [map_add,map_smul]]
  simp only [SchwartzMap.add_apply,SchwartzMap.smul_apply,inv_centeredDeriv,polyWeight,tilePhysical,tileSchwartz]
  change invSchwartz (tileFrequency P) x +
    (↑((P.time.len^2)⁻¹:ℝ):ℂ) • ((x-P.time.center:ℝ) • ((x-P.time.center:ℝ) • invSchwartz (tileFrequency P) x))
    =(1+((x-P.time.center)/P.time.len)^2:ℝ) • invSchwartz (tileFrequency P) x
  simp only [Complex.real_smul,smul_eq_mul]
  push_cast
  rw [div_pow,div_eq_mul_inv]
  ring

lemma centeredDeriv_tsupport (c:ℝ)(s:𝓢(ℝ,ℂ)):
    tsupport (centeredDeriv c s:ℝ→ℂ)⊆tsupport (s:ℝ→ℂ):=by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have hs:s x=0:=Function.notMem_support.mp (fun h'=>h (subset_closure h'))
  have hder:deriv s x=0:=
    Function.notMem_support.mp (fun hx=>h (support_deriv_subset hx))
  exact hx (by simp [centeredDeriv,SchwartzMap.derivCLM_apply,hs,hder])

lemma weightedFrequency_tsupport {ρ:TreeClass}(P:MultiTile ρ):
    tsupport (weightedFrequency P:ℝ→ℂ)⊆
      Icc (P.freq.center-13/25*P.freq.len) (P.freq.center+13/25*P.freq.len):=by
  have hs:tsupport (tileFrequency P:ℝ→ℂ)⊆
      Icc (P.freq.center-13/25*P.freq.len) (P.freq.center+13/25*P.freq.len):=by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hh
    have h:13/25*P.freq.len≤|x-P.freq.center|:=by
      by_contra! hz
      exact hh ⟨by linarith [(abs_lt.mp hz).1],by linarith [(abs_lt.mp hz).2]⟩
    apply hx
    change tileFourier P x=0
    simp [tileFourier,tileRoot_outside P h]
  apply closure_minimal _ isClosed_Icc
  intro x hx
  classical
  apply Classical.byContradiction
  intro hh
  have hn:x∉tsupport (tileFrequency P:ℝ→ℂ):=fun h=>hh (hs h)
  have h1:tileFrequency P x=0:=Function.notMem_support.mp (fun h=>hn (subset_closure h))
  have hn2:x∉tsupport (centeredDeriv P.time.center (centeredDeriv P.time.center (tileFrequency P)):ℝ→ℂ):=
    fun hx=>hn ((centeredDeriv_tsupport _ _).trans (centeredDeriv_tsupport _ _) hx)
  have h2:centeredDeriv P.time.center (centeredDeriv P.time.center (tileFrequency P)) x=0:=
    Function.notMem_support.mp (fun h=>hn2 (subset_closure h))
  exact hx (by simp [weightedFrequency,h1,h2])

lemma weightedFrequency_outside {ρ:TreeClass}(P:MultiTile ρ){x:ℝ}(hx:x∉packetBand P):
    weightedFrequency P x=0:=by
  apply Function.notMem_support.mp
  intro hh
  apply hx
  have h:=weightedFrequency_tsupport P (subset_closure hh)
  unfold packetBand Dyadic.dilate
  constructor <;> linarith [h.1,h.2,P.freq.len_pos]

theorem uniform_weightedPacket_decay (N:ℕ):
    ∃ C:ℝ,0<C∧∀ ρ:TreeClass,∀ P:MultiTile ρ,∀ x:ℝ,
      ‖weightedSchwartz P x‖≤C/(Real.sqrt P.time.len*(1+|x-P.time.center|/P.time.len)^N):=by
  obtain ⟨C,hC,h⟩:=uniform_modelPacket_decay (N+2)
  refine ⟨C,hC,fun ρ P x=>?_⟩
  rw [weightedSchwartz_formula,norm_smul,Real.norm_eq_abs,abs_of_pos (polyWeight_pos _ _)]
  have hpoly:polyWeight P.time x≤(1+|x-P.time.center|/P.time.len)^2:=by
    unfold polyWeight
    rw [←sq_abs ((x-P.time.center)/P.time.len),abs_div,abs_of_pos P.time.len_pos]
    nlinarith [div_nonneg (abs_nonneg (x-P.time.center)) P.time.len_pos.le]
  have hbase:0<1+|x-P.time.center|/P.time.len:=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) P.time.len_pos.le)
  refine (mul_le_mul hpoly (h ρ P x) (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [pow_add]
  let a:=1+|x-P.time.center|/P.time.len
  have ha:a^2≠0:=pow_ne_zero 2 hbase.ne'
  change a^2*(C/(Real.sqrt P.time.len*(a^N*a^2)))=C/(Real.sqrt P.time.len*a^N)
  rw [←div_div,←div_div,mul_comm (a^2),div_mul_cancel₀ _ ha,div_div]

end
end PlanarFourier.OST
