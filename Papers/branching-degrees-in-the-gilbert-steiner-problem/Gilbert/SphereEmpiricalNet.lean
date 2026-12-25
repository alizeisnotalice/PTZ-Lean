import Gilbert.SpherePositive
open Set Filter MeasureTheory Metric
open scoped BigOperators RealInnerProductSpace ENNReal Topology Classical
noncomputable section
namespace GS.SphericalEmpirical
open GS.JointLower
set_option maxHeartbeats 2200000

def scalarGridVal (B:ℝ) {M:ℕ} (i:Fin (2*M+1)) : ℝ := B*((i:ℝ)/M-1)
lemma scalarGrid_bound {B:ℝ} (hB:0<B) {M:ℕ} (hM:0<M) (i:Fin (2*M+1)) :
    |scalarGridVal B i| ≤ B := by
  unfold scalarGridVal
  rw [abs_mul,abs_of_pos hB]
  have H := gridVal_bound (q:=1) hM (fun _=>i) 0
  exact (mul_le_mul_of_nonneg_left H hB.le).trans_eq (mul_one _)

lemma scalarGrid_exists {B b:ℝ} (hB:0<B) (hb:|b| ≤ B) {M:ℕ} (hM:0<M) :
    ∃ i:Fin (2*M+1),|b-scalarGridVal B i| ≤ B/M := by
  have H:|b/B| ≤ 1 := by rw [abs_div,abs_of_pos hB];exact (div_le_one hB).mpr hb
  obtain ⟨g,hg⟩ := exists_grid (q:=1) hM (fun _=>b/B) (fun _=>H)
  refine ⟨g 0,?_⟩
  have he : b-scalarGridVal B (g 0)=B*(b/B-gridVal g 0) := by
    unfold scalarGridVal gridVal;field_simp [hB.ne'];ring
  rw [he,abs_mul,abs_of_pos hB]
  exact (mul_le_mul_of_nonneg_left (hg 0) hB.le).trans_eq (by ring)

def sphereGridM (q:ℕ) (B ξ:ℝ) : ℕ := ⌈8*((q:ℝ)^2+B)/ξ⌉₊+1
lemma sphereGridM_pos (q:ℕ) (B ξ:ℝ) : 0<sphereGridM q B ξ := by unfold sphereGridM;omega
lemma sphereGrid_error (q:ℕ) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ) :
    (q:ℝ)^2*(1/(sphereGridM q B ξ:ℝ))+B/(sphereGridM q B ξ:ℝ) ≤ ξ/8 := by
  have hp:0<(sphereGridM q B ξ:ℝ) := Nat.cast_pos.mpr (sphereGridM_pos _ _ _)
  have H : 8*((q:ℝ)^2+B)/ξ ≤ (sphereGridM q B ξ:ℝ) :=
    (Nat.le_ceil _).trans (by unfold sphereGridM;push_cast;linarith)
  have H' := (div_le_iff₀ hξ).mp H
  rw [show (q:ℝ)^2*(1/(sphereGridM q B ξ:ℝ))+B/(sphereGridM q B ξ:ℝ)=
    ((q:ℝ)^2+B)/(sphereGridM q B ξ:ℝ) by ring]
  exact (div_le_iff₀ hp).mpr (by nlinarith only [H'])

def empiricalGood (q k:ℕ) (B ξ:ℝ) : Set (Fin k→UnitSphere q) :=
  {ω | ∀ (v:UnitSphere q) (b:{b:ℝ // |b| ≤ B}),
    (∑ i,sphPair (fun j=>(v:Space q) j) b.val (ω i))/(k:ℝ) ≤ sphMean (fun j=>(v:Space q) j) b.val+ξ}

lemma empiricalGood_closed (q k:ℕ) (B ξ:ℝ) : IsClosed (empiricalGood q k B ξ) := by
  have he : empiricalGood q k B ξ =
      ⋂ v:UnitSphere q,⋂ b:{b:ℝ // |b| ≤ B},
        {ω | (∑ i,sphPair (fun j=>(v:Space q) j) b.val (ω i))/(k:ℝ) ≤ sphMean (fun j=>(v:Space q) j) b.val+ξ} := by
    ext ω;simp [empiricalGood]
  rw [he]
  apply isClosed_iInter;intro v;apply isClosed_iInter;intro b
  exact isClosed_le ((continuous_finset_sum _ fun i _=>(sphPair_cont _ _).comp (continuous_apply i)).div_const _) continuous_const

def gridBad {q k M:ℕ} (B ξ:ℝ) (z:Grid q M×Fin (2*M+1)) : Set (Fin k→UnitSphere q) :=
    {ω | (k:ℝ)*(sphMean (gridVal z.1) (scalarGridVal B z.2)+ξ/2) ≤ ∑ i,sphPair (gridVal z.1) (scalarGridVal B z.2) (ω i)}

lemma gridBad_measure {q k M:ℕ} (hq:0<q) (hM:0<M) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ)
    (z:Grid q M×Fin (2*M+1)) :
    (sampleMeasure (uniformSphere q) k).real (gridBad (q:=q) (k:=k) B ξ z) ≤ Real.exp (-(k:ℝ)*(ξ/2)^2/(2*((q:ℝ)^2+B)^2)) := by
  letI := uniform_probability hq
  have H := iid_average_tail (uniformSphere q) k (sphPair (gridVal z.1) (scalarGridVal B z.2))
    (sphPair_cont _ _).measurable ((q:ℝ)^2+B) (ξ/2)
    (by positivity) (by positivity) (sphPair_bound hq (gridVal_bound hM z.1) (scalarGrid_bound hB hM z.2))
  rw [sphere_mean_pair hq (gridVal_bound hM z.1)] at H
  exact H

lemma outside_grid_good {q k:ℕ} (hq:0<q) (hk:0<k) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ)
    (ω:Fin k→UnitSphere q)
    (hgood:∀ z:Grid q (sphereGridM q B ξ)×Fin (2*sphereGridM q B ξ+1),ω∉gridBad B ξ z) :
    ω∈empiricalGood q k B ξ := by
  classical
  letI := uniform_probability hq
  let M:=sphereGridM q B ξ
  have hM:0<M := sphereGridM_pos _ _ _
  have hMp:0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hkR:0<(k:ℝ) := Nat.cast_pos.mpr hk
  intro v b
  let V (i:Fin q):=(v:Space q) i
  have hV (i:Fin q):|V i| ≤ 1 := sphere_coord_bound v i
  obtain ⟨g,hg⟩:=exists_grid hM V hV
  obtain ⟨i,hi⟩:=scalarGrid_exists hB b.property hM
  let W:=gridVal g
  let b':=scalarGridVal B i
  have hW (j:Fin q):|W j| ≤ 1 := gridVal_bound hM g j
  have hb':|b'| ≤ B := scalarGrid_bound hB hM i
  let E:ℝ := (q:ℝ)^2*(1/(M:ℝ))+B/(M:ℝ)
  have hE:E ≤ ξ/8 := sphereGrid_error q hB hξ
  have hδ:0 ≤ 1/(M:ℝ) := by positivity
  have diff (x:UnitSphere q): |sphPair V b.val x-sphPair W b' x| ≤ E :=
    sphPair_diff hq hδ hg hi x
  have hpoint (x:UnitSphere q):sphPair V b.val x ≤ sphPair W b' x+E := by linarith [(abs_le.mp (diff x)).2]
  have hpoint' (x:UnitSphere q):sphPair W b' x ≤ sphPair V b.val x+E := by linarith [(abs_le.mp (diff x)).1]
  have hI : Integrable (sphPair V b.val) (uniformSphere q) :=
    bounded_integrable (uniformSphere q) (sphPair_cont _ _).measurable _ (fun w=>by
      rw [abs_of_nonneg (sphPair_bound hq hV b.property w).1];exact (sphPair_bound hq hV b.property w).2)
  have hI' : Integrable (sphPair W b') (uniformSphere q) :=
    bounded_integrable (uniformSphere q) (sphPair_cont _ _).measurable _ (fun w=>by
      rw [abs_of_nonneg (sphPair_bound hq hW hb' w).1];exact (sphPair_bound hq hW hb' w).2)
  have hmean := integral_mono hI' (hI.add (integrable_const E)) hpoint'
  change (∫ x,sphPair W b' x ∂uniformSphere q) ≤ ∫ x,sphPair V b.val x+E ∂uniformSphere q at hmean
  rw [integral_add hI (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,
    sphere_mean_pair hq hW,sphere_mean_pair hq hV] at hmean
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hpoint (ω j))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hsum
  have H : (∑ j,sphPair W b' (ω j)) < (k:ℝ)*(sphMean W b'+ξ/2) :=
    lt_of_not_ge (hgood (g,i))
  change (∑ j,sphPair V b.val (ω j))/(k:ℝ) ≤ sphMean V b.val+ξ
  apply (div_le_iff₀ hkR).mpr
  have hm := mul_le_mul_of_nonneg_left hmean hkR.le
  have he := mul_le_mul_of_nonneg_left hE hkR.le
  calc
    _ ≤ (∑ j,sphPair W b' (ω j))+(k:ℝ)*E := hsum
    _ ≤ (k:ℝ)*(sphMean W b'+ξ/2)+(k:ℝ)*E := add_le_add_right H.le _
    _ ≤ (k:ℝ)*((sphMean V b.val+E)+ξ/2)+(k:ℝ)*E :=
      add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hmean _) hkR.le) _
    _ = (sphMean V b.val+ξ/2+2*E)*(k:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hE,hξ]) hkR.le

theorem empirical_failure_bound {q k:ℕ} (hq:0<q) (hk:0<k) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ) :
    (sampleMeasure (uniformSphere q) k).real (empiricalGood q k B ξ)ᶜ ≤ ((2*(sphereGridM q B ξ:ℝ)+1)^(q+1))*Real.exp (-(k:ℝ)*(ξ/2)^2/(2*((q:ℝ)^2+B)^2)) := by
  classical
  letI := uniform_probability hq
  let M:=sphereGridM q B ξ
  let Z:=Grid q M×Fin (2*M+1)
  let μ:=sampleMeasure (uniformSphere q) k
  have hM:0<M := sphereGridM_pos _ _ _
  have hs : (empiricalGood q k B ξ)ᶜ ⊆ ⋃ z∈(Finset.univ:Finset Z),gridBad (q:=q) (k:=k) B ξ z := by
    intro ω hω
    by_contra! H
    apply hω
    apply outside_grid_good hq hk hB hξ ω
    intro z h
    apply H
    exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,h⟩⟩
  have H := (measureReal_mono (μ:=μ) hs (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le (μ:=μ) Finset.univ (gridBad B ξ))
  apply H.trans
  apply (Finset.sum_le_sum (fun z _=>gridBad_measure hq hM hB hξ z)).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw [pow_succ]
  rfl
end GS.SphericalEmpirical
