import R369.ActualSphereModel
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

variable {𝕜:Type*} [RCLike 𝕜] {d:ℕ}

lemma quadrature_cover (A:SphereLaw 𝕜 d) {δ:ℝ} (hδ:0<δ):
    ∃ n:ℕ,∃ c:Fin n→UnitSphere A.D,∀ u:UnitSphere A.D,∃ i,dist (A.sample u) (A.sample (c i))<δ:=by
  classical
  have hC:IsCompact (univ:Set (UnitSphere A.D)):=by
    letI:CompactSpace (UnitSphere A.D):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact isCompact_univ
  let B:=fun z:UnitSphere A.D=>A.sample ⁻¹' ball (A.sample z) δ
  have hB (z:UnitSphere A.D):IsOpen (B z):=isOpen_ball.preimage A.sample_cont
  have hCov:(univ:Set (UnitSphere A.D))⊆⋃ z,B z:=by
    intro u _
    exact mem_iUnion.mpr ⟨u,by change dist (A.sample u) (A.sample u)<δ;rw [dist_self];exact hδ⟩
  obtain ⟨s,hs⟩:=hC.elim_finite_subcover B hB hCov
  let e:=Fintype.equivFin (↥s)
  refine ⟨Fintype.card (↥s),fun i=>(e.symm i).1,?_⟩
  intro u
  obtain ⟨z,hz'⟩:=mem_iUnion.mp (hs (mem_univ u))
  obtain ⟨hz,hu⟩:=mem_iUnion.mp hz'
  refine ⟨e ⟨z,hz⟩,?_⟩
  change dist (A.sample u) (A.sample (e.symm (e ⟨z,hz⟩)).1)<δ
  rw [e.symm_apply_apply]
  exact hu

def quadCell {n:ℕ} {A:SphereLaw 𝕜 d} (c:Fin n→UnitSphere A.D) (δ:ℝ) (i:Fin n):Set (UnitSphere A.D):=
  {u|dist (A.sample u) (A.sample (c i))<δ ∧ ∀ j:Fin n,j < i→δ≤dist (A.sample u) (A.sample (c j))}

lemma quadCell_measurable {n:ℕ} (A:SphereLaw 𝕜 d) (c:Fin n→UnitSphere A.D) (δ:ℝ) (i:Fin n):
    MeasurableSet (quadCell c δ i):=by
  have he:quadCell c δ i=
      {u|dist (A.sample u) (A.sample (c i))<δ} ∩ ⋂ j:Fin n,⋂ (_:j < i),{u|δ≤dist (A.sample u) (A.sample (c j))}:=by
    ext u;simp [quadCell,mem_iInter]
  rw [he]
  apply MeasurableSet.inter
  · exact measurableSet_lt (A.sample_cont.dist continuous_const).measurable measurable_const
  · exact MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun _=>measurableSet_le measurable_const (A.sample_cont.dist continuous_const).measurable))

lemma quadCell_disjoint {n:ℕ} (A:SphereLaw 𝕜 d) (c:Fin n→UnitSphere A.D) (δ:ℝ):
    Pairwise (fun i j=>Disjoint (quadCell c δ i) (quadCell c δ j)):=by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact (not_lt_of_ge (hj.2 i h)) hi.1
  · exact (not_lt_of_ge (hi.2 j h)) hj.1

lemma quadCell_cover {n:ℕ} (A:SphereLaw 𝕜 d) (c:Fin n→UnitSphere A.D) {δ:ℝ}
    (hC:∀ u:UnitSphere A.D,∃ i,dist (A.sample u) (A.sample (c i))<δ):
    (⋃ i:Fin n,quadCell c δ i)=univ:=by
  classical
  apply Set.eq_univ_of_forall
  intro u
  let s:Finset (Fin n):=univ.filter (fun i=>dist (A.sample u) (A.sample (c i))<δ)
  have hs:s.Nonempty:=by obtain ⟨i,hi⟩:=hC u;exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i:=s.min' hs
  have hi:i∈s:=min'_mem _ _
  refine mem_iUnion.mpr ⟨i,?_⟩
  change dist (A.sample u) (A.sample (c i))<δ ∧ ∀ j:Fin n,j < i→δ≤dist (A.sample u) (A.sample (c j))
  refine ⟨(mem_filter.mp hi).2,?_⟩
  intro j hj
  by_contra! h
  have hj':j∈s:=mem_filter.mpr ⟨mem_univ j,h⟩
  exact (not_le_of_gt hj) (min'_le s j hj')

lemma quadCell_integral {n:ℕ} (A:SphereLaw 𝕜 d) (c:Fin n→UnitSphere A.D) {δ:ℝ}
    (hC:∀ u:UnitSphere A.D,∃ i,dist (A.sample u) (A.sample (c i))<δ)
    {g:UnitSphere A.D→ℝ} (hg:Integrable g (sphereProb A.D)):
    (∫ u,g u ∂sphereProb A.D)=∑ i:Fin n,∫ u in quadCell c δ i,g u ∂sphereProb A.D:=by
  have H:=integral_iUnion (quadCell_measurable A c δ) (quadCell_disjoint A c δ) hg.integrableOn
  rw [quadCell_cover A c hC,Measure.restrict_univ,tsum_fintype] at H
  exact H

lemma norm_inner_lipschitz {E:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (v x y:E):
    ‖inner 𝕜 v x‖≤‖inner 𝕜 v y‖+‖v‖*‖x-y‖:=by
  have H:=norm_add_le (inner 𝕜 v y) (inner 𝕜 v (x-y))
  rw [←inner_add_right,add_sub_cancel] at H
  exact H.trans (add_le_add_left (norm_inner_le_norm _ _) _)

/-- Actual finite measurable sphere quadrature, simultaneously uniform for
every unit test vector. Every center and its mass come from the true sphere
law; no discretization premise is used. -/
theorem actual_sphere_quadrature (A:SphereLaw 𝕜 d) {δ:ℝ} (hδ:0<δ):
    ∃ n:ℕ,∃ y:Fin n→Euc 𝕜 d,∃ w:Fin n→ℝ,
      (∀ i,‖y i‖=1) ∧ (∀ i,0≤w i) ∧ ∑ i,w i=1 ∧
      ∀ x:Euc 𝕜 d,∑ i,w i*‖inner 𝕜 x (y i)‖≤(A.μ+δ)*‖x‖:=by
  obtain ⟨n,c,hC⟩:=quadrature_cover A hδ
  let S:=quadCell c δ
  let w:=fun i:Fin n=>(sphereProb A.D).real (S i)
  letI:=sphereProb_probability A.hD
  have hw:∀ i,0≤w i:=fun _=>ENNReal.toReal_nonneg
  have hwS:∑ i,w i=1:=by
    have h:=quadCell_integral A c hC (g:=fun _=>1) (integrable_const _)
    simp only [integral_const,Measure.real,sphereProb_univ A.hD,ENNReal.toReal_one,one_smul,setIntegral_const,smul_eq_mul,mul_one] at h
    simpa [w,S,Measure.real,Measure.restrict_apply MeasurableSet.univ] using h.symm
  refine ⟨n,fun i=>A.sample (c i),w,fun i=>A.sample_norm _,hw,hwS,?_⟩
  intro x
  let g:=fun u:UnitSphere A.D=>‖inner 𝕜 x (A.sample u)‖+δ*‖x‖
  have hg:Integrable g (sphereProb A.D):=A.integrable (((innerSL 𝕜 x).continuous.comp A.sample_cont).norm.add continuous_const)
  have hBound (i:Fin n):
      w i*‖inner 𝕜 x (A.sample (c i))‖≤∫ u in S i,g u ∂sphereProb A.D:=by
    have hCst:IntegrableOn (fun _:UnitSphere A.D=>‖inner 𝕜 x (A.sample (c i))‖) (S i) (sphereProb A.D):=(integrable_const _).integrableOn
    have hPoint:∀ u∈S i,‖inner 𝕜 x (A.sample (c i))‖≤g u:=by
      intro u hu
      have hDist:dist (A.sample u) (A.sample (c i))<δ:=hu.1
      have hL:=norm_inner_lipschitz (𝕜:=𝕜) x (A.sample (c i)) (A.sample u)
      rw [←dist_eq_norm,dist_comm] at hL
      exact hL.trans (add_le_add_left (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hDist.le (norm_nonneg x)) _)
    have H:=setIntegral_mono_on hCst hg.integrableOn (quadCell_measurable A c δ i) hPoint
    simpa [setIntegral_const,smul_eq_mul,w] using H
  calc
    _≤∑ i,∫ u in S i,g u ∂sphereProb A.D:=sum_le_sum (fun i _=>hBound i)
    _=∫ u,g u ∂sphereProb A.D:=(quadCell_integral A c hC hg).symm
    _=_:=by
      unfold g
      have hI:Integrable (fun u:UnitSphere A.D=>‖inner 𝕜 x (A.sample u)‖) (sphereProb A.D):=
        A.integrable (((innerSL 𝕜 x).continuous.comp A.sample_cont).norm)
      rw [integral_add hI (integrable_const _),
        A.first_moment,integral_const,Measure.real,sphereProb_univ A.hD,ENNReal.toReal_one,one_smul]
      ring

end
end R369.Actual
