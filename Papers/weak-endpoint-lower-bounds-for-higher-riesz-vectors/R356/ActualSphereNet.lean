import R356.ActualPolynomialGradient
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def sphereSeparated {d:ℕ} (δ:ℝ) (A:Finset (UnitSphere d)):Prop:=
  ∀ u∈A,∀ v∈A,u≠v→δ≤dist u.1 v.1

lemma volumeReal_ball_formula {d:ℕ} (hd:0<d) (x:Space d) {r:ℝ} (hr:0<r):
    volume.real (ball x r)=r^d*volume.real (ball (0:Space d) 1):=by
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  unfold Measure.real
  rw [EuclideanSpace.volume_ball,EuclideanSpace.volume_ball,Fintype.card_fin,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.ofReal_one,ENNReal.toReal_one,one_pow,one_mul]

/-- Exact Euclidean packing of disjoint balls around separated true sphere
points. The cardinality grows exponentially in dimension with a fixed base. -/
theorem sphereSeparated_card {d:ℕ} (hd:0<d) {δ:ℝ} (hδ:0<δ) {A:Finset (UnitSphere d)}
    (hA:sphereSeparated δ A):(A.card:ℝ)≤(1+2/δ)^d:=by
  let B:=fun u:UnitSphere d=>ball u.1 (δ/2)
  have hDis:PairwiseDisjoint (↑A:Set (UnitSphere d)) B:=by
    intro u hu v hv huv
    exact ball_disjoint_ball (by linarith [hA u hu v hv huv])
  have hU:(⋃ u∈A,B u)⊆ball (0:Space d) (1+δ/2):=by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨u,hu,hx⟩:=hx
    have h1:dist x u.1<δ/2:=hx
    have h2:dist u.1 (0:Space d)=1:=by rw [dist_zero_right,sphere_unit_norm]
    exact (dist_triangle x u.1 0).trans_lt (by linarith)
  have hVol:=measureReal_biUnion_finset (μ:=(volume:Measure (Space d))) hDis (fun u _=>measurableSet_ball)
    (fun u _=>(measure_ball_lt_top (μ:=volume)).ne)
  have hM:volume.real (⋃ u∈A,B u)≤volume.real (ball (0:Space d) (1+δ/2)):=
    measureReal_mono hU (measure_ball_lt_top (μ:=volume)).ne
  rw [hVol] at hM
  have hF (u:UnitSphere d):volume.real (B u)=(δ/2)^d*volume.real (ball (0:Space d) 1):=
    volumeReal_ball_formula hd _ (by positivity)
  simp_rw [hF,sum_const,nsmul_eq_mul,volumeReal_ball_formula hd (0:Space d) (r:=1+δ/2) (by positivity)] at hM
  have hV:0<volume.real (ball (0:Space d) 1):=
    ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) zero_lt_one).ne' measure_ball_lt_top.ne
  have h1:(A.card:ℝ)*(δ/2)^d≤(1+δ/2)^d:=by
    exact (mul_le_mul_right hV).mp (by simpa [mul_assoc] using hM)
  have he:(1+2/δ)^d=(1+δ/2)^d/(δ/2)^d:=by
    rw [←div_pow]
    congr 1
    field_simp [hδ.ne'];ring
  rw [he]
  exact (le_div_iff₀ (pow_pos (by positivity) _)).mpr h1

/-- A maximal finite separated family exists by the cardinality bound,
and hence covers the actual sphere with open chordal balls of radius δ. -/
theorem sphere_exists_net {d:ℕ} (hd:0<d) {δ:ℝ} (hδ:0<δ):
    ∃ A:Finset (UnitSphere d),(A.card:ℝ)≤(1+2/δ)^d ∧
      ∀ u:UnitSphere d,∃ v∈A,dist u.1 v.1<δ:=by
  classical
  let N:=Nat.ceil ((1+2/δ)^d)
  let P:=fun n:ℕ=>∃ A:Finset (UnitSphere d),sphereSeparated δ A ∧ A.card=n
  have hP0:P 0:=⟨∅,by simp [sphereSeparated],by simp⟩
  obtain ⟨A,hA,hCard⟩:=Nat.findGreatest_spec (P:=P) (Nat.zero_le N) hP0
  refine ⟨A,sphereSeparated_card hd hδ hA,?_⟩
  intro u
  by_contra hCov
  push_neg at hCov
  have hu:u∉A:=by
    intro h
    have :=hCov u h
    rw [dist_self] at this
    linarith
  have hSep:sphereSeparated δ (insert u A):=by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with hx'|hx'
    · subst x
      rcases mem_insert.mp hy with hy'|hy'
      · subst y;exact False.elim (hxy rfl)
      · exact hCov y hy'
    · rcases mem_insert.mp hy with hy'|hy'
      · subst y;rw [dist_comm];exact hCov x hx'
      · exact hA x hx' y hy' hxy
  have hMax:((insert u A).card:ℝ)≤(1+2/δ)^d:=sphereSeparated_card hd hδ hSep
  rw [card_insert_of_notMem hu,hCard] at hMax
  have hN:(insert u A).card≤N:=by
    rw [card_insert_of_notMem hu,hCard]
    exact_mod_cast hMax.trans (Nat.le_ceil _)
  have hP:P (Nat.findGreatest P N+1):=⟨insert u A,hSep,by rw [card_insert_of_notMem hu,hCard]⟩
  exact (Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self _) (by simpa [card_insert_of_notMem hu,hCard] using hN)) hP

end
end R356.Actual
