import R157.MaskTupleColumns
import R157.SymmetricSimpleMasks
namespace R157
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
open Set Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
variable {m:ℕ}

def channelConjFun (v:VChannel m):VChannel m:=WithLp.toLp 2 (fun α=>conj (v α))
lemma channelConjFun_apply (v:VChannel m)(α:Fin m):channelConjFun v α=conj (v α):=rfl
lemma channelConjFun_involutive:Function.Involutive (@channelConjFun m):=by
  intro v
  apply WithLp.ofLp_injective;funext α
  simp [channelConjFun_apply]
lemma channelConjFun_norm (v:VChannel m):‖channelConjFun v‖=‖v‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,channelConjFun_apply,Complex.norm_conj]
lemma channelConjFun_complex_smul (z:ℂ)(v:VChannel m):channelConjFun (z•v)=conj z•channelConjFun v:=by
  apply WithLp.ofLp_injective;funext α
  simp [channelConjFun_apply,PiLp.smul_apply,smul_eq_mul,map_mul]
def channelConj (m:ℕ):VChannel m≃ₗᵢ[ℝ]VChannel m where
  toFun:=channelConjFun
  invFun:=channelConjFun
  left_inv:=channelConjFun_involutive
  right_inv:=channelConjFun_involutive
  map_add' v w:=by
    apply WithLp.ofLp_injective;funext α
    simp [channelConjFun_apply,PiLp.add_apply,map_add]
  map_smul' c v:=by
    apply WithLp.ofLp_injective;funext α
    simp [channelConjFun_apply,PiLp.smul_apply,Complex.real_smul,map_mul]
  norm_map':=channelConjFun_norm

lemma channelConj_basis (β:Fin m):channelConj m (channelBasis m β)=channelBasis m β:=by
  apply WithLp.ofLp_injective;funext α
  change conj (channelBasis m β α)=channelBasis m β α
  rw [channelBasis_coords]
  split_ifs <;> simp

def conjugatedChannelEnd (A:ChannelEnd m):ChannelEnd m:=
  LinearMap.mkContinuous {
    toFun:=fun v=>channelConj m (A (channelConj m v))
    map_add':=fun v w=>by simp only [map_add]
    map_smul':=fun z v=>by
      change channelConjFun (A (channelConjFun (z•v)))=z•channelConjFun (A (channelConjFun v))
      rw [channelConjFun_complex_smul,map_smul,channelConjFun_complex_smul,Complex.conj_conj]
  } ‖A‖ (fun v=>by
    change ‖channelConj m (A (channelConj m v))‖ ≤ ‖A‖*‖v‖
    rw [LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (channelConj m v))
lemma conjugatedChannelEnd_apply (A:ChannelEnd m)(v:VChannel m):
    conjugatedChannelEnd A v=channelConj m (A (channelConj m v)):=rfl
lemma conjugatedChannelEnd_involutive:Function.Involutive (@conjugatedChannelEnd m):=by
  intro A
  apply ContinuousLinearMap.ext
  intro v
  rw [conjugatedChannelEnd_apply,conjugatedChannelEnd_apply]
  change channelConjFun (channelConjFun (A (channelConjFun (channelConjFun v))))=A v
  rw [channelConjFun_involutive,channelConjFun_involutive]
lemma conjugatedChannelEnd_norm_le (A:ChannelEnd m):‖conjugatedChannelEnd A‖ ≤ ‖A‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [conjugatedChannelEnd_apply,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (channelConj m v)
lemma conjugatedChannelEnd_norm (A:ChannelEnd m):‖conjugatedChannelEnd A‖=‖A‖:=by
  apply le_antisymm (conjugatedChannelEnd_norm_le A)
  have H:=conjugatedChannelEnd_norm_le (conjugatedChannelEnd A)
  rwa [conjugatedChannelEnd_involutive] at H
def channelEndConj (m:ℕ):ChannelEnd m≃ₗᵢ[ℝ]ChannelEnd m where
  toFun:=conjugatedChannelEnd
  invFun:=conjugatedChannelEnd
  left_inv:=conjugatedChannelEnd_involutive
  right_inv:=conjugatedChannelEnd_involutive
  map_add' A B:=by apply ContinuousLinearMap.ext;intro v;simp [conjugatedChannelEnd_apply,map_add]
  map_smul' c A:=by apply ContinuousLinearMap.ext;intro v;simp [conjugatedChannelEnd_apply,map_smul]
  norm_map':=conjugatedChannelEnd_norm
lemma channelEndConj_one:channelEndConj m (1:ChannelEnd m)=1:=by
  apply ContinuousLinearMap.ext
  intro v
  change channelConjFun (channelConjFun v)=v
  exact channelConjFun_involutive v
lemma channelEndConj_real_shift (A:ChannelEnd m)(t:ℝ):
    channelEndConj m (A-(t:ℂ)•(1:ChannelEnd m))=
      channelEndConj m A-(t:ℂ)•(1:ChannelEnd m):=by
  change channelEndConj m (A-t•(1:ChannelEnd m))=channelEndConj m A-t•(1:ChannelEnd m)
  rw [map_sub,map_smul,channelEndConj_one]

/-- Honest equivariant invertible simple square matrix approximation,
using a single arbitrarily small real scalar spectral perturbation. -/
theorem actual_symmetric_invertible_simple_channel_mask {α:Type*}[MeasurableSpace α]
    {μ:Measure α}[IsProbabilityMeasure μ](σ:α→α)(hσ:MeasurePreserving σ μ μ)
    (hInv:Function.Involutive σ){a:α→ChannelEnd m}(hA:MemLp a 2 μ)
    (hSym:∀ᵐx∂μ,a (σ x)=channelEndConj m (a x)){ε:ℝ}(hε:0<ε):
    ∃g:α→ₛ ChannelEnd m,(∀x,g (σ x)=channelEndConj m (g x)) ∧ 
      (∀x,IsUnit (g x)) ∧ eLpNorm (a-⇑g) 2 μ<ENNReal.ofReal ε:=by
  classical
  obtain ⟨g0,h0,hE⟩:=actual_equivariant_simple_mask_approx σ hσ hInv
    (channelEndConj m) conjugatedChannelEnd_involutive hA hSym (ε:=ε/2) (by positivity)
  obtain ⟨t,ht,htE,hU⟩:=finite_CLM_real_shift_units g0.range (ε:=ε/2) (by positivity)
  let g:=g0.map (fun A=>A-(t:ℂ)•(1:ChannelEnd m))
  refine ⟨g,?_ ,?_ ,?_⟩
  · intro x
    change g0 (σ x)-(t:ℂ)•(1:ChannelEnd m)=channelEndConj m (g0 x-(t:ℂ)•(1:ChannelEnd m))
    rw [h0,channelEndConj_real_shift]
  · intro x
    exact hU (g0 x) (g0.mem_range_self x)
  · have hDiff:⇑g0-⇑g=(fun _=>(t:ℂ)•(1:ChannelEnd m)):=by
      funext x;change g0 x-(g0 x-(t:ℂ)•(1:ChannelEnd m))=_;abel
    have hConst:eLpNorm (⇑g0-⇑g) 2 μ ≤ ENNReal.ofReal t:=by
      rw [hDiff,eLpNorm_const' _ (by norm_num) (by norm_num)]
      simp only [measure_univ,ENNReal.one_rpow,mul_one]
      rw [←ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le]
      exact mul_le_of_le_one_right ht.le ContinuousLinearMap.norm_id_le
    rw [show a-⇑g=(a-⇑g0)+(⇑g0-⇑g) by abel]
    refine (eLpNorm_add_le (f:=a-⇑g0) (g:=⇑g0-⇑g) (μ:=μ) (by norm_num:1 ≤ (2:ℝ≥0∞))).trans_lt ?_
    have HC:eLpNorm (⇑g0-⇑g) 2 μ≤ENNReal.ofReal (ε/2):=
      hConst.trans (ENNReal.ofReal_le_ofReal htE.le)
    have H:=ENNReal.add_lt_add_of_lt_of_le
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top HC) hE HC
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),show ε/2+ε/2=ε by ring] at H
    exact H
end
end R157
