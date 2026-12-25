import R17.DeterministicConcentration
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Fixed-radius small-band estimates imply the compact concentration
budget, with no weak-* measure compactness. An arbitrary finite inner
neighborhood is covered by actual finite grid cubes with bounded
overlap; input measure stability allows its size to tend to K. -/
theorem compact_concentration_budget (μ:Measure (X d))[IsFiniteMeasure μ]
    (μj ν:ℕ→Measure (X d)){D:ℝ}(hD:0<D)
    (hStable:∀ε:ℝ,0<ε→∀ᶠj:ℕ in atTop,∀E:Set (X d),μj j E≤μ E+ENNReal.ofReal ε)
    (hSmall:∀s:ℝ,0<s→∃ V:ℕ→Measure (X d),
      (∀j:ℕ,∀c:X d,V j (openCube c s)≤ENNReal.ofReal D*μj j (openCube c (3*s)))∧
      (∀K:Set (X d),IsCompact K→∀η:ℝ,0<η→∀ᶠj:ℕ in atTop,ν j K≤V j K+ENNReal.ofReal η)):
    ∀K:Set (X d),IsCompact K→∀η:ℝ,0<η→
      ∀ᶠj:ℕ in atTop,ν j K≤ENNReal.ofReal (D*(9:ℝ)^d)*μ K+ENNReal.ofReal η:=by
  intro K hK η hη
  let C:=D*(9:ℝ)^d
  have hC:0<C:=by unfold C;positivity
  let ε:=η/(4*(C+1))
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨O,hKO,hO,hOμ⟩:=K.exists_isOpen_lt_add (μ:=μ) (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hε)
  obtain ⟨r,hr,hSub⟩:=hK.exists_cthickening_subset_open hO hKO
  let s:=r/(4*(d:ℝ))
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  have hs:0<s:=by unfold s;positivity
  have hR:4*(d:ℝ)*s=r:=by unfold s;field_simp
  obtain ⟨V,hLocal,hRem⟩:=hSmall s hs
  have hMesh(j:ℕ):V j K≤ENNReal.ofReal C*μj j O:=by
    apply measure_small_cover_estimate (V j) (μj j) hD.le hs hK hO
    · rw [hR]
      exact hSub
    · exact hLocal j
  filter_upwards [hStable ε hε,hRem K hK (η/2) (by positivity)] with j hSt hRj
  calc
    _≤V j K+ENNReal.ofReal (η/2):=hRj
    _≤ENNReal.ofReal C*(μj j O)+ENNReal.ofReal (η/2):=add_le_add_right (hMesh j) _
    _≤ENNReal.ofReal C*(μ K+ENNReal.ofReal ε+ENNReal.ofReal ε)+ENNReal.ofReal (η/2):=
      add_le_add_right (mul_le_mul_left' ((hSt O).trans (add_le_add_right hOμ.le _)) _) _
    _≤ENNReal.ofReal C*μ K+ENNReal.ofReal η:=by
      rw [mul_add,mul_add]
      have hEq:ENNReal.ofReal C*μ K+ENNReal.ofReal C*ENNReal.ofReal ε+ENNReal.ofReal C*ENNReal.ofReal ε+ENNReal.ofReal (η/2)=
          ENNReal.ofReal C*μ K+(ENNReal.ofReal C*ENNReal.ofReal ε+ENNReal.ofReal C*ENNReal.ofReal ε+ENNReal.ofReal (η/2)):=by ac_rfl
      rw [hEq]
      apply add_le_add_left
      rw [←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh:C*ε≤η/4:=by
        unfold ε
        rw [mul_div]
        apply (div_le_iff₀ (by positivity:0<4*(C+1))).mpr
        linarith
      linarith

end
end R17
