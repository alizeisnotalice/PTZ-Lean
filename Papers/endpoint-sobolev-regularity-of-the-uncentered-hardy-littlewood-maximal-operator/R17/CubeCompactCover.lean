import R17.CubeGeometryLocal
import R17.SmallMeshCover
namespace R17
open MeasureTheory Set Metric Real Filter R136 Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ}[Nonempty (Fin d)]

lemma floor_grid_openCube {s:ℝ}(hs:0<s)(x:X d):
    x∈openCube (gridCenter s (fun i=>⌊x i/s⌋)) s:=by
  intro i
  have h1:=Int.floor_le (x i/s)
  have h2:=Int.lt_floor_add_one (x i/s)
  have H:0≤x i-s*(⌊x i/s⌋:ℤ):=by
    have HH:((⌊x i/s⌋:ℤ):ℝ)*s≤x i:=(le_div_iff₀ hs).mp h1
    linarith
  have H':x i-s*(⌊x i/s⌋:ℤ)<s:=by
    have HH:x i<((⌊x i/s⌋:ℤ)+1:ℝ)*s:=(div_lt_iff₀ hs).mp h2
    linarith
  change |x i-s*(⌊x i/s⌋:ℤ)|<s
  rwa [abs_of_nonneg H]

lemma near_floor_grid {s:ℝ}(hs:0<s)(x:X d){p:Fin d→ℤ}
    (hp:x∈openCube (gridCenter s p) (3*s))(i:Fin d):
    -4≤p i-⌊x i/s⌋ ∧ p i-⌊x i/s⌋≤4:=by
  have h1:=Int.floor_le (x i/s)
  have h2:=Int.lt_floor_add_one (x i/s)
  have H:=abs_lt.mp (hp i)
  change -(3*s)<x i-s*(p i:ℝ) ∧ x i-s*(p i:ℝ)<3*s at H
  have Ha:(p i:ℝ)<x i/s+3:=by
    have HH:(p i:ℝ)-3<x i/s:= (lt_div_iff₀ hs).mpr (by linarith [H.1])
    linarith
  have Hb:x i/s-3<(p i:ℝ):=by
    have HH:x i/s<(p i:ℝ)+3:=(div_lt_iff₀ hs).mpr (by linarith [H.2])
    linarith
  have hlow:(-4:ℝ)≤(p i:ℝ)-(⌊x i/s⌋:ℤ):=by linarith
  have hhi:(p i:ℝ)-(⌊x i/s⌋:ℤ)≤4:=by linarith
  exact ⟨by exact_mod_cast hlow,by exact_mod_cast hhi⟩

/-- Uniform bounded overlap of triples of mesh cubes. No compactness or
separation assumption is needed beyond distinct lattice indices. -/
lemma triple_grid_overlap {s:ℝ}(hs:0<s)(P:Finset (Fin d→ℤ))(x:X d):
    (P.filter fun p=>x∈openCube (gridCenter s p) (3*s)).card≤9^d:=by
  let A:=P.filter fun p=>x∈openCube (gridCenter s p) (3*s)
  let f:↥A→(Fin d→Fin 9):=fun p i=>⟨(p.1 i-⌊x i/s⌋+4).toNat,by
    have H:=near_floor_grid hs x (Finset.mem_filter.mp p.2).2 i
    omega⟩
  have hf:Function.Injective f:=by
    intro p q h
    apply Subtype.ext
    funext i
    have hP:=near_floor_grid hs x (Finset.mem_filter.mp p.2).2 i
    have hQ:=near_floor_grid hs x (Finset.mem_filter.mp q.2).2 i
    have H:=congrArg (fun z:Fin d→Fin 9=>(z i).val) h
    change (p.1 i-⌊x i/s⌋+4).toNat=(q.1 i-⌊x i/s⌋+4).toNat at H
    omega
  have H:=Fintype.card_le_of_injective f hf
  simpa [A,Fintype.card_pi] using H

/-- A finite mesh of actual open cubes centered at integer multiples of
s covers every compact K; only cubes meeting K are retained, and their
triples lie in the 4ds metric thickening of K. -/
theorem compact_cube_cover {K:Set (X d)}(hK:IsCompact K){s:ℝ}(hs:0<s):
    ∃P:Finset (Fin d→ℤ),
      K⊆⋃p∈P,openCube (gridCenter s p) s ∧
      (∀p∈P,openCube (gridCenter s p) (3*s)⊆cthickening (4*(d:ℝ)*s) K) ∧
      ∀x:X d,(P.filter fun p=>x∈openCube (gridCenter s p) (3*s)).card≤9^d:=by
  obtain ⟨R,hR⟩:∃R:ℝ,K⊆closedBall 0 R:=(Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  obtain ⟨M,hM⟩:=exists_nat_gt (max 1 (R/s))
  let P:Finset (Fin d→ℤ):=(gridBox d M).filter fun p=>(K∩openCube (gridCenter s p) s).Nonempty
  refine ⟨P,?_,?_,triple_grid_overlap hs P⟩
  · intro x hx
    let p:Fin d→ℤ:=fun i=>⌊x i/s⌋
    have hp:x∈openCube (gridCenter s p) s:=floor_grid_openCube hs x
    have hb:p∈gridBox d M:=by
      rw [gridBox_mem]
      intro i
      have hNorm:‖x‖≤R:=by simpa using hR hx
      have H:|x i/s|<(M:ℝ):=by
        rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]
        exact ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i|≤‖x‖).trans hNorm).trans_lt
          ((div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hM))
      have HH:=abs_lt.mp H
      constructor
      · change -(M:ℤ)≤⌊x i/s⌋
        rw [Int.le_floor]
        exact_mod_cast HH.1.le
      · change ⌊x i/s⌋≤(M:ℤ)
        exact_mod_cast (Int.floor_le (x i/s)).trans HH.2.le
    have hP:p∈P:=Finset.mem_filter.mpr ⟨hb,⟨x,hx,hp⟩⟩
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hP,hp⟩⟩
  · intro p hp y hy
    obtain ⟨z,hz,hzp⟩: (K∩openCube (gridCenter s p) s).Nonempty:=(Finset.mem_filter.mp hp).2
    have h1:‖y-z‖≤4*(d:ℝ)*s:=by
      refine (euclidean_norm_le_coord_sum _).trans ?_
      simp only [PiLp.sub_apply]
      have H(i:Fin d):|y i-z i|≤4*s:=by
        have HH:=abs_sub (y i-gridCenter s p i) (z i-gridCenter s p i)
        rw [sub_sub_sub_cancel_right] at HH
        linarith [hy i,hzp i]
      exact (Finset.sum_le_sum fun i _=>H i).trans_eq (by simp;ring)
    exact mem_cthickening_of_dist_le y z _ K hz (by simpa [dist_eq_norm] using h1)

lemma grid_triple_measure_sum (μ:Measure (X d)){s:ℝ}(hs:0<s)(P:Finset (Fin d→ℤ))
    {O:Set (X d)}(hO:MeasurableSet O)(hsub:∀p∈P,openCube (gridCenter s p) (3*s)⊆O):
    ∑p∈P,μ (openCube (gridCenter s p) (3*s))≤(9:ℝ≥0∞)^d*μ O:=by
  let Q:=fun p:Fin d→ℤ=>openCube (gridCenter s p) (3*s)
  let f:=fun p:Fin d→ℤ=> (Q p).indicator (fun _=>(1:ℝ≥0∞))
  have he(p:Fin d→ℤ):μ (Q p)=∫⁻x,f p x ∂μ:=by
    unfold f
    rw [lintegral_indicator (openCube_measurable _ _),setLIntegral_const,one_mul]
  change ∑p∈P,μ (Q p)≤_
  simp_rw [he]
  rw [←lintegral_finset_sum]
  · calc
      _≤∫⁻ x,O.indicator (fun _=>(9:ℝ≥0∞)^d) x ∂μ:=by
        apply lintegral_mono
        intro x
        change (∑p∈P,f p x)≤O.indicator (fun _=>(9:ℝ≥0∞)^d) x
        by_cases hx:x∈O
        · rw [indicator_of_mem hx]
          have HH:(∑p∈P,f p x)=((P.filter fun p=>x∈Q p).card:ℝ≥0∞):=by
            unfold f Set.indicator
            rw [←Finset.sum_filter]
            simp
          rw [HH]
          exact_mod_cast triple_grid_overlap hs P x
        · rw [indicator_of_notMem hx]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro p hp
          exact indicator_of_notMem (fun H=>hx (hsub p hp H)) _
      _=_:=by rw [lintegral_indicator hO,setLIntegral_const]
  · intro p hp
    exact (measurable_const.indicator (openCube_measurable _ _))

end
end R17
