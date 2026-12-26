import R339.CSWZActualIndexedABC
import R339.CSWZIndexedMatrixEnergy
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def signedCells {D:ℕ}(j:ℕ)(θ:Param D):Set (Param D):=gridCell (dyScale j) (gridIndex (dyScale j) θ)
def SignedGridSpread {k m:ℕ}(j:ℕ)(Θ:Finset (Param (k*m)))(γ C:ℝ):Prop:=
  IndexedLiteralSpread j (signedCells j) Θ γ C

lemma signed_cell_near {D j:ℕ}{Θ:Finset (Param D)}(hΘ:GridPoints (dyScale j) Θ)
    (θ:Param D)(hθ:θ∈Θ)(x:Param D)(hx:x∈signedCells j θ):dist x θ ≤ dyScale j:=by
  have h := grid_dist_center (dyScale_pos j) hx
  change dist x (snap (dyScale j) θ) ≤ dyScale j at h
  rwa [snap_id_grid (dyScale_pos j) θ (hΘ θ hθ)] at h

lemma literalSingularScales_mono {k m j:ℕ}(Θ:Set (Param (k*m)))(x:Param (k*m)){γ γ':ℝ}(hγ:γ≤γ'):
    literalSingularScales Θ x j γ ⊆ literalSingularScales Θ x j γ' := by
  intro i hi
  obtain ⟨hi,ha,hb,u,hna,hnb,h⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,ha,hb,u,hna,hnb,?_⟩
  intro y hy hr
  obtain ⟨p,hp,ht⟩:=h y hy hr
  exact ⟨p,hp,ht.trans_le (mul_le_mul_of_nonneg_right hγ (dyScale_pos i).le)⟩

lemma indexedLiteralSpread_mono_gamma {I:Type*}{k m j:ℕ}{cells:I→Set (Param (k*m))}{F:Finset I}{γ γ' C:ℝ}
    (hγ:γ≤γ')(hC:0≤C)(h:IndexedLiteralSpread j cells F γ' C):IndexedLiteralSpread j cells F γ C:=by
  intro T hT ℓ hS
  have H := h T hT ℓ (fun θ hθ=>(hS θ hθ).trans (Finset.card_le_card (literalSingularScales_mono _ _ hγ)))
  refine H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (Nat.cast_nonneg _))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hγ) (Nat.cast_nonneg (α:=ℝ) ℓ)]

lemma discreteFrostman_mono_exp {m:ℕ}{T:Finset (Param m)}{δ β β' C:ℝ}
    (hδ:0<δ)(hβ:0≤β)(hββ':β≤β')(hC:1≤C)(h:DiscreteFrostman T δ β' C):DiscreteFrostman T δ β C:=by
  intro x r hr
  by_cases hr1:r≤1
  · exact (h x r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hr) hr1 hββ') (by linarith)) (Nat.cast_nonneg _))
  · have hP:1≤r^β:=Real.one_le_rpow (le_of_not_ge hr1) hβ
    have hFT:((T.filter fun y=>y∈ball x r).card:ℝ)≤T.card:=by exact_mod_cast Finset.card_filter_le _ _
    calc
      _≤(T.card:ℝ):=hFT
      _≤(C*r^β)*(T.card:ℝ):=by
        have HH:1≤C*r^β:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hP),hC,hP]
        simpa using mul_le_mul_of_nonneg_right HH (Nat.cast_nonneg (α:=ℝ) T.card)

/-- Exact uniform signed-grid form of Theorem 3.2 (3.2).
The exponent and threshold work uniformly in the indicated parameter rectangle. -/
theorem actual_signed_matrix_flattening_uniform {k m:ℕ}
    (hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)(frame:OrthonormalBasis (Fin k) ℝ E)
    (αmax γmin:ℝ)(hαmax:0≤αmax)(hαk:αmax<k)(hγ:0<γmin)(hγ1:γmin≤1):
    ∃ε:ℝ,0<ε∧∃J:ℕ,∀j≥J,∀α γ:ℝ,0≤α→α≤αmax→γmin≤γ→γ≤1→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i|≤1)→(A.card:ℝ)≤(dyScale j)^(-α)→
      ∀Θ:Finset (Param (k*m)),Θ.Nonempty→GridPoints (dyScale j) Θ→(∀θ∈Θ,∀a,|θ a|≤1)→
      SignedGridSpread j Θ γ ((dyScale j)^(-ε))→
      ∀b:Param m,(∀i,|b i|≤2)→(dyScale j)^ε≤euclideanDist b 0→
      let P := Θ.image (indexedOutput (dyScale j) id b)
      let v := pushWeight Θ (uniformFiniteWeight Θ) (indexedOutput (dyScale j) id b)
      finiteL2 (A+P) (finiteConv A P (uniformFiniteWeight A) v) ≤
        (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A):=by
  obtain ⟨ε,hε,J,H⟩:=actual_indexed_matrix_flattening hd hk hm frame αmax γmin hαmax hαk hγ hγ1
  refine ⟨ε,hε,J,?_⟩
  intro j hj α γ hα hαm hγm hγ' A hA hAg hAb hAc Θ hΘ hΘg hΘb hS b hb hbn
  have hAmax:(A.card:ℝ)≤(dyScale j)^(-αmax):=hAc.trans (Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [hαm]))
  exact (H j hj A hA hAg hAb hAmax id (signedCells j) Θ hΘ hΘb (signed_cell_near hΘg)
    (indexedLiteralSpread_mono_gamma hγm (Real.rpow_nonneg (dyScale_pos j).le _) hS) b hb hbn).le

theorem actual_signed_matrix_flattening_energy_uniform {k m:ℕ}
    (hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)(frame:OrthonormalBasis (Fin k) ℝ E)
    (αmax γmin:ℝ)(hαmax:0≤αmax)(hαk:αmax<k)(hγ:0<γmin)(hγ1:γmin≤1):
    ∃ε:ℝ,0<ε∧∃J:ℕ,∀j≥J,∀α γ:ℝ,0≤α→α≤αmax→γmin≤γ→γ≤1→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i|≤1)→(A.card:ℝ)≤(dyScale j)^(-α)→
      ∀Θ:Finset (Param (k*m)),Θ.Nonempty→GridPoints (dyScale j) Θ→(∀θ∈Θ,∀a,|θ a|≤1)→
      SignedGridSpread j Θ γ ((dyScale j)^(-ε))→
      ∀b:Param m,(∀i,|b i|≤2)→(dyScale j)^ε≤euclideanDist b 0→∀C:ℕ,
      (indexedMatrixDirectionEnergy j C id A Θ b:ℝ)≤
        ((2*C+7:ℕ):ℝ)^k*(dyScale j)^(2*ε)*(A.card:ℝ)*(Θ.card:ℝ)^2:=by
  obtain ⟨ε,hε,J,H⟩:=actual_signed_matrix_flattening_uniform hd hk hm frame αmax γmin hαmax hαk hγ hγ1
  refine ⟨ε,hε,J,?_⟩
  intro j hj α γ hα hαm hγm hγ' A hA hAg hAb hAc Θ hF hFg hFb hS b hb hbn C
  let δ:=dyScale j
  let P:=Θ.image (indexedOutput δ id b)
  let u:=uniformFiniteWeight A
  let v:=pushWeight Θ (uniformFiniteWeight Θ) (indexedOutput δ id b)
  have hFlat:=H j hj α γ hα hαm hγm hγ' A hA hAg hAb hAc Θ hF hFg hFb hS b hb hbn
  change finiteL2 (A+P) (finiteConv A P u v) ≤ δ^ε*finiteL2 A u at hFlat
  have hSq:(finiteL2 (A+P) (finiteConv A P u v))^2≤δ^(2*ε)*(A.card:ℝ)⁻¹:=by
    have H':=(pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat 2)
    rw [mul_pow,←Real.rpow_mul_natCast (dyScale_pos j).le] at H'
    norm_num only [Nat.cast_ofNat] at H'
    rwa [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at H'
  have Hbound:=indexed_matrix_energy_by_convolution C id A Θ b hA hF hAg
  change (indexedMatrixDirectionEnergy j C id A Θ b:ℝ)≤((2*C+7:ℕ):ℝ)^k*((A.card:ℝ)*(Θ.card:ℝ))^2*
    (finiteL2 (A+P) (finiteConv A P u v))^2 at Hbound
  refine Hbound.trans ((mul_le_mul_of_nonneg_left hSq (by positivity)).trans_eq ?_)
  have hA':0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  field_simp [hA'.ne'] <;> ring

end
end R339.CSWZ
