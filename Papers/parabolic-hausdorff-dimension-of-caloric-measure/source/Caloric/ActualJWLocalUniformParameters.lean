import Caloric.ActualJWSpatialUnitAbsorption
import Caloric.ActualJWLogDiameter
/-! A single large outer radius works for all positive small-cell
capacities C≤3/4. All constants are uniform in C, including when
−log C is arbitrarily large. This produces the genuine finite-pole
Jones–Wolff Main Lemma in normalized physical variables.
Source-only. -/
noncomputable section
open scoped ENNReal Topology Classical
namespace Caloric.Actual
open Filter Set Metric MeasureTheory

def jwStrictRobinFloor:ℝ:= -Real.log (3/4:ℝ)
theorem jwStrictRobinFloor_pos:0<jwStrictRobinFloor:=
  neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))

theorem jw_uniform_local_parameters {ε:ℝ}(hε:0<ε):
    ∃R₀:ℝ,8≤R₀∧∀R≥R₀,
      let τ:=1/R
      let e:=8/R
      let L:=Real.log (R/2)
      0<τ∧τ≤1/8∧6*τ≤e∧2*τ^2≤e∧0≤e∧
      e≤Real.log 2/4∧e≤1∧0≤L∧
      Real.log 8≤L+jwStrictRobinFloor∧e≤(L+jwStrictRobinFloor)/2∧
      8*e*(L+jwStrictRobinFloor+1)≤(Real.log 2/2)*ε*jwStrictRobinFloor:=by
  have hα:0<Real.log 2:=Real.log_pos (by norm_num)
  have hg:=jwStrictRobinFloor_pos
  have ha:=jw_ratio_error_eventually (A:=8) (α:=Real.log 2)
    (γ₀:=jwStrictRobinFloor) (by norm_num) hα hε hg
  have H:∀ᶠ R:ℝ in atTop,8≤R∧32/Real.log 2≤R∧
      16/jwStrictRobinFloor≤R∧16≤R∧
      8*(8/R)*(Real.log R+jwStrictRobinFloor+1)≤
        (Real.log 2/2)*ε*jwStrictRobinFloor:=by
    filter_upwards [ha,eventually_ge_atTop (8:ℝ),
      eventually_ge_atTop (32/Real.log 2),
      eventually_ge_atTop (16/jwStrictRobinFloor),eventually_ge_atTop (16:ℝ)]
      with R h hR hA hG h16
    exact ⟨hR,hA,hG,h16,h.2⟩
  obtain ⟨R₁,h₁⟩:=eventually_atTop.mp H
  refine ⟨max 8 R₁,le_max_left _ _,?_⟩
  intro R hR'
  obtain ⟨hR,hA,hG,h16,hErr⟩:=h₁ R ((le_max_right _ _).trans hR')
  dsimp
  have hp:0<R:=by linarith
  have hτ:0<1/R:=one_div_pos.mpr hp
  have hτU:1/R≤1/8:=(div_le_div_iff₀ hp (by norm_num)).mpr (by linarith)
  have he:0≤8/R:=div_nonneg (by norm_num) hp.le
  have heEq:8/R=8*(1/R):=by ring
  have hL:0≤Real.log (R/2):=Real.log_nonneg (by linarith)
  have hLog8:Real.log 8≤Real.log (R/2):=Real.log_le_log (by norm_num) (by linarith)
  have hError:8*(8/R)*(Real.log (R/2)+jwStrictRobinFloor+1)≤
      8*(8/R)*(Real.log R+jwStrictRobinFloor+1):=by
    have hlog:Real.log (R/2)≤Real.log R:=Real.log_le_log (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) he)
  refine ⟨hτ,hτU,?_,?_,he,?_,?_,hL,?_,?_,hError.trans hErr⟩
  · rw [heEq];linarith
  · rw [heEq]
    nlinarith [mul_nonneg hτ.le (by linarith:0≤1-(1/R))]
  · apply (div_le_iff₀ hp).mpr
    have h:= (div_le_iff₀ hα).mp hA
    linarith
  · exact (div_le_iff₀ hp).mpr (by linarith)
  · linarith
  · have h:= (div_le_iff₀ hg).mp hG
    have heG:8/R≤jwStrictRobinFloor/2:=(div_le_iff₀ hp).mpr (by linarith)
    linarith

theorem jw_bounds_relax {α D e a b p:ℝ}
    (hα:0<α)(he:0≤e)(hαe:e<α)(hD:e<D)
    (ha:0≤a)(hae:a≤e)(hb:0≤b)(hbe:b≤e)
    (hl:(α-a)/(D+b)≤p)(hu:p≤(α+a)/(D-b)):
    (α-e)/(D+e)≤p∧p≤(α+e)/(D-e):=by
  have hDen:0<D+b:=by linarith
  have hDen':0<D-b:=by linarith
  have heDen:0<D+e:=by linarith
  have hDme:0<D-e:=by linarith
  constructor
  · apply le_trans _ hl
    calc
      _≤(α-e)/(D+b):=
        div_le_div_of_nonneg_left (by linarith) hDen (by linarith)
      _≤_:=div_le_div_of_nonneg_right (by linarith) hDen.le
  · apply hu.trans
    calc
      _≤(α+e)/(D-b):=div_le_div_of_nonneg_right (by linarith) hDen'.le
      _≤_:=div_le_div_of_nonneg_left (by linarith) hDme (by linarith)

theorem jw_scaled_capacity_robin {R C:ℝ}(hR:0<R)(hC:0<C):
    -Real.log (2/R*C)=Real.log (R/2)-Real.log C:=by
  rw [Real.log_mul (by positivity) hC.ne',Real.log_div (by norm_num) hR.ne',
    Real.log_div hR.ne' (by norm_num)]
  ring

theorem jw_scaled_disk_robin {R C ε:ℝ}(hR:0<R)(hC:0<C):
    -Real.log (C^(1+ε)/(4*R))=
      Real.log (R/2)+(1+ε)*(-Real.log C)+Real.log 8:=by
  rw [Real.log_div (Real.rpow_pos_of_pos hC _).ne' (by positivity),
    Real.log_rpow hC,Real.log_mul (by norm_num) hR.ne',
    Real.log_div hR.ne' (by norm_num)]
  have h:Real.log (8:ℝ)=Real.log 2+Real.log 4:=by
    rw [←Real.log_mul (by norm_num: (2:ℝ)≠0) (by norm_num:(4:ℝ)≠0)]
    norm_num
  rw [h]
  ring

/-- Fully actual finite-pole normalized local replacement, with only
the geometric separation and the exact physical capacity scaling as
inputs. The replacement radius is the printed Jones–Wolff radius. -/
theorem jw_actual_unit_replacement_large {ε:ℝ}(hε:0<ε)(hε1:ε≤1):
    ∃R₀:ℝ,8≤R₀∧∀R≥R₀,∀{K G:Set (Spatial 2)}{C:ℝ},
      IsCompact K→K.Nonempty→IsClosed G→
      0<C→C≤3/4→jwLogCapacity K=(2/R)*C→
      K⊆closedBall 0 (1/R)→G⊆(closedBall 0 1)ᶜ→
      let B:=closedBall (0:Spatial 2) (C^(1+ε)/(4*R))
      (∀y∈jwOutsideDomain G (1/2),
        (1/16:ℝ)*jwHitProb (jwGlobalDomain K G) K y≤
          jwHitProb (jwGlobalDomain B G) B y)∧
      (∀E:Set (Spatial 2),MeasurableSet E→E⊆G→∀y∈jwOutsideDomain G (1/2),
        jwHitProb (jwGlobalDomain K G) E y≤jwHitProb (jwGlobalDomain B G) E y):=by
  obtain ⟨R₀,hR₀,H⟩:=jw_uniform_local_parameters hε
  refine ⟨R₀,hR₀,?_⟩
  intro R hR K G C hK hKN hG hC hC1 hCap hKSmall hGFar
  let τ:=1/R
  let e:=8/R
  let L:=Real.log (R/2)
  let γ:ℝ:= -Real.log C
  let γ₀:=jwStrictRobinFloor
  let c:=Real.log 8
  let r:=C^(1+ε)/(4*R)
  let B:=closedBall (0:Spatial 2) r
  have hp:0<R:=by linarith
  obtain ⟨hτ,hτU,heτ,heτ2,he,heα,he1,hL,hcD,heD,hErr⟩:=H R hR
  have hγ₀:0<γ₀:=jwStrictRobinFloor_pos
  have hγ:γ₀≤γ:=neg_le_neg (Real.log_le_log hC hC1)
  have hα:0<Real.log 2:=Real.log_pos (by norm_num)
  have hc:0≤c:=Real.log_nonneg (by norm_num)
  have hRpow:0<C^(1+ε):=Real.rpow_pos_of_pos hC _
  have hRpow1:C^(1+ε)≤1:=Real.rpow_le_one hC.le (by linarith) (by linarith)
  have hr:0<r:=div_pos hRpow (by positivity)
  have hrτ:r≤τ:=by
    change C^(1+ε)/(4*R)≤1/R
    apply (div_le_div_iff₀ (by positivity:0<4*R) hp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hRpow1 hp.le]
  have hrHalf:r<1/2:=by linarith
  have hBsmall:B⊆closedBall 0 τ:=closedBall_subset_closedBall hrτ
  have hCE: -Real.log (jwLogCapacity K)=L+γ:=by
    rw [hCap,jw_scaled_capacity_robin hp hC]
    rfl
  have hRE: -Real.log r=L+(1+ε)*γ+c:=jw_scaled_disk_robin hp hC
  have hKcap:0<jwLogCapacity K:=by rw [hCap];positivity
  have hKD:e<L+γ:=by linarith
  have hKγ:2*τ^2< -Real.log (jwLogCapacity K):=by rw [hCE];linarith
  have hKbounds:∀x∈sphere (0:Spatial 2) (1/2:ℝ),
      (Real.log 2-e)/(L+γ+e)≤jwHitProb (jwInsideDomain K 1) K x ∧
      jwHitProb (jwInsideDomain K 1) K x≤(Real.log 2+e)/(L+γ-e):=by
    intro x hx
    obtain ⟨hLo,hHi⟩:=jw_spatial_unitAbsorption_midpoint_bounds hK hKN hKcap
      hτ.le hτU hKSmall hKγ hx
    rw [hCE] at hLo hHi
    exact jw_bounds_relax hα he (by linarith) hKD (by positivity) heτ
      (by positivity) heτ2 hLo hHi
  have hBD:e<L+(1+ε)*γ+c:=by
    have hX:0≤ε*γ:=mul_nonneg hε.le (hγ₀.le.trans hγ)
    nlinarith
  have hBbounds:∀x∈sphere (0:Spatial 2) (1/2:ℝ),
      (Real.log 2-e)/(L+(1+ε)*γ+c+e)≤jwHitProb (jwInsideDomain B 1) B x ∧
      jwHitProb (jwInsideDomain B 1) B x≤
        (Real.log 2+e)/(L+(1+ε)*γ+c-e):=by
    intro x hx
    have h:=jw_spatial_unitAbsorption_disk hr hrHalf hx
    change jwHitProb (jwInsideDomain B 1) B x=Real.log 2/(-Real.log r) at h
    rw [hRE] at h
    exact jw_bounds_relax hα he (by linarith) hBD (a:=0) (b:=0)
      (by norm_num) he (by norm_num) he (by simpa [h]) (by simpa [h])
  exact jw_actual_unit_disk_replacement_from_robin_bounds hK.isClosed isClosed_closedBall hG
    hτ.le hτU hKSmall hBsmall hGFar he (by linarith) heα he1
    hγ₀ hγ hL hε hε1 hc hcD heD hErr hKbounds hBbounds

#print axioms jw_uniform_local_parameters
#print axioms jw_scaled_capacity_robin
#print axioms jw_scaled_disk_robin
#print axioms jw_actual_unit_replacement_large
end Caloric.Actual
