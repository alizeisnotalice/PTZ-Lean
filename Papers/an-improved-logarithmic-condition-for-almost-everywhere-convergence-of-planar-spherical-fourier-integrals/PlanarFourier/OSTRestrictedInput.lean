import PlanarFourier.OSTWeightedBessel
namespace PlanarFourier.OST
open Set MeasureTheory Real Complex
open scoped Classical ENNReal
noncomputable section

def restrictedInput (f:TimeL2)(F:Set ℝ):Prop:=
  ∀ᵐ x∂volume,‖f x‖≤F.indicator (fun _=>1) x

lemma restrictedInput_global {f:TimeL2}{F:Set ℝ}(h:restrictedInput f F):
    ∀ᵐ x∂volume,‖f x‖≤1:=by
  filter_upwards [h] with x hx
  exact hx.trans (Set.indicator_le_self' (fun _ _=>zero_le_one) x)

lemma restrictedInput_energy {f:TimeL2}{F:Set ℝ}(hF:MeasurableSet F)(h:restrictedInput f F):
    ENNReal.ofReal (‖f‖^2)≤volume F:=by
  rw [←timeL2_energy]
  unfold timeEnergy
  calc
    _≤∫⁻ x,F.indicator (fun _=>1:ℝ→ℝ≥0∞) x:=by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      by_cases hh:x∈F
      · rw [indicator_of_mem hh] at hx ⊢
        norm_num only
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2) |>.trans_eq (by norm_num)
      · rw [indicator_of_not_mem hh] at hx ⊢
        simp [le_antisymm hx (norm_nonneg _)]
    _=_:=by rw [lintegral_indicator hF];simp

lemma packetCoeff_integral {ρ:TreeClass}(P:MultiTile ρ)(f:TimeL2):
    packetCoefficient f P=∫ x,star (tilePhysical P x)*f x:=by
  unfold packetCoefficient
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (tileSchwartz P) 2 volume] with x hx
  change inner ℂ (tileVector P x) (f x)=_
  unfold tileVector
  rw [hx]
  exact RCLike.inner_apply' (tileSchwartz P x) (f x)

lemma coeff_integrable {ρ:TreeClass}(P:MultiTile ρ)(f:TimeL2):
    Integrable (fun x=>star (tilePhysical P x)*f x) volume:=by
  apply (L2.integrable_inner (𝕜:=ℂ) (tileVector P) f).congr
  filter_upwards [SchwartzMap.coeFn_toLp (tileSchwartz P) 2 volume] with x hx
  change inner ℂ (tileVector P x) (f x)=_
  unfold tileVector
  rw [hx]
  exact RCLike.inner_apply' (tileSchwartz P x) (f x)

end
end PlanarFourier.OST
