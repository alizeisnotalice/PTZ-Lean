import R366.FinitePhase
import R366.CriticalTopology
namespace R366
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

abbrev SampleLp := lp (fun _ : Z2 => ℂ) 2

/-- Analytic input is exactly the linear sample range: injectivity, Abel
boundary, and realization of every literal finite zero-sum increment.
No uniqueness, topology, dominance or density statement is assumed. -/
structure CriticalSampleRange {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S:H→L[ℂ] SampleLp) : Prop where
  injective : Function.Injective S
  boundary : ∀ f:H,SatisfiesBoundaryIdentity (fun k=>S f k)
  realize : ∀ (F:Finset Z2) (δ:Z2→ℂ),(∀ k∉F,δ k=0)→(∑ k∈F,δ k)=0→
    ∃ f:H,∀ k,S f k=δ k

lemma sample_add {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (S:H→L[ℂ] SampleLp)
    (f g:H) (k:Z2):S (f+g) k=S f k+S g k := by rw [map_add,lp.coeFn_add];rfl
lemma sample_smul {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (S:H→L[ℂ] SampleLp)
    (ω:ℂ) (f:H) (k:Z2): S (ω•f) k=ω*S f k := by rw [map_smul,lp.coeFn_smul];rfl
lemma sample_zero {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (S:H→L[ℂ] SampleLp) (k:Z2):S 0 k=0 := by rw [map_zero,lp.coeFn_zero];rfl

lemma criticalRange_injectiveFun {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) :
    Function.Injective (fun f k=>S f k) := by
  intro f g h
  apply R.injective
  exact lp.ext h

theorem criticalRange_ambiguous_of_change {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) (f:H) {d:Z2→ℂ}
    (hd:FiniteChange (fun k=>S f k) d) (hmod:∀k,‖d k‖=‖S f k‖)
    (hnot:¬PhaseEquiv (fun k=>S f k) d):
    f∉uniquenessSet (fun f k=>S f k) := by
  obtain ⟨F,hout,hsum⟩:=finiteChange_delta hd
  obtain ⟨u,hu⟩:=R.realize F (fun k=>d k-S f k) hout hsum
  let g:=f+u
  have hg (k:Z2):S g k=d k:=by dsimp[g];rw [sample_add,hu];ring
  intro h
  obtain ⟨w,hw,hfg⟩:=h g (fun k=>by change ‖S g k‖=‖S f k‖;rw [hg,hmod])
  apply hnot
  refine ⟨w,hw,funext fun k=>?_⟩
  change d k=w*S f k
  rw [←hg,hfg,sample_smul]

lemma dominant_of_cone_boundary {c:Z2→ℂ} {j:Z2} (hc:DominanceCone c j)
    (hbd:SatisfiesBoundaryIdentity c) : DominantAt c j := by
  have H:=tsum_eq_zero_of_boundary_of_summable hc.summable_norm hbd
  rw [tsum_eq_add_tsum_ne hc.summable] at H
  have hEq:(∑' k:{k:Z2//k≠j},c k)= -c j:=by linear_combination H
  have hNorm:=norm_tsum_le_tsum_norm hc.1
  rw [hEq,norm_neg] at hNorm
  exact ⟨hc.1,le_antisymm hNorm hc.2⟩

theorem criticalRange_unique_iff {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) (f:H):
    f∈uniquenessSet (fun f k=>S f k) ↔ ∃ j,DominantAt (fun k=>S f k) j := by
  classical
  by_cases hf:f=0
  · subst f
    have hDom:DominantAt (fun k=>S 0 k) (0,0) := by
      unfold DominantAt
      simp [sample_zero, summable_zero]
    have hUnique:(0:H)∈uniquenessSet (fun f k=>S f k):=by
      intro g hg
      have H:S g=S 0:=by
        apply lp.ext
        funext k
        have H:=hg k
        change ‖S g k‖=‖S 0 k‖ at H
        rw [sample_zero,norm_zero] at H
        rw [sample_zero,norm_eq_zero.mp H]
      have h0:g=0:=R.injective H
      subst g
      exact PhaseEquiv.refl _
    exact ⟨fun _=>⟨_,hDom⟩,fun _=>hUnique⟩
  · have hc:(fun k=>S f k)≠0:=by
      intro h
      apply hf
      apply R.injective
      apply lp.ext
      funext k
      simpa [sample_zero] using congrFun h k
    constructor
    · intro h
      by_cases hD:∃ j,DominantAt (fun k=>S f k) j
      · exact hD
      exfalso
      have hNo:∀ j,¬DominantAt (fun k=>S f k) j:=fun j hj=>hD ⟨j,hj⟩
      obtain ⟨d,hd,hmod,hnot⟩:=boundary_finiteChange (R.boundary f) hc hNo
      exact criticalRange_ambiguous_of_change R f hd hmod hnot h
    · rintro ⟨j,hDom⟩ g hmod
      have hDom' : DominantAt (fun k=>S g k) j :=
        (norm_dominant_transfer (c:=fun k=>S f k) (d:=fun k=>S g k) hmod).mpr hDom
      have hz:=tsum_eq_zero_of_boundary_of_summable hDom.toCone.summable_norm (R.boundary f)
      have hz':=tsum_eq_zero_of_boundary_of_summable hDom'.toCone.summable_norm (R.boundary g)
      obtain ⟨w,hw,he⟩:=phaseEquiv_of_dominantAt hc hDom hmod hz hz'
      refine ⟨w,hw,R.injective ?_⟩
      apply lp.ext
      funext k
      rw [sample_smul]
      exact congrFun he k

theorem criticalRange_unique_closed {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) :
    IsClosed (uniquenessSet (fun f k=>S f k)) := by
  have hEq : uniquenessSet (fun f k=>S f k)= S ⁻¹' (⋃ j:Z2,lpCone Z2 j) := by
    ext f
    rw [criticalRange_unique_iff R]
    change (∃ j,DominantAt (fun k=>S f k) j)↔S f∈⋃ j:Z2,lpCone Z2 j
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,hj.toCone⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,dominant_of_cone_boundary hj (R.boundary f)⟩
  rw [hEq]
  exact isClosed_iUnion_lpCone.preimage S.continuous

lemma criticalRange_noncollinear_nonunique {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) {f:H} {i j:Z2}
    (h:Noncollinear (S f i) (S f j)):
    f∉uniquenessSet (fun f k=>S f k) := by
  obtain ⟨d,hd,hmod,hnot⟩:=noncollinear_finiteChange (R.boundary f) h
  exact criticalRange_ambiguous_of_change R f hd hmod hnot

def twoDelta (j k:Z2) (z:ℂ) (a:Z2) : ℂ :=
  if a=j then z else if a=k then -z else 0

lemma twoDelta_sum {j k:Z2} (hjk:j≠k) (z:ℂ) :
    (∑ a∈({j,k}:Finset Z2),twoDelta j k z a)=0 := by simp [twoDelta,hjk,hjk.symm]

lemma twoDelta_realize {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) {j k:Z2} (hjk:j≠k) (z:ℂ) :
    ∃ u:H,∀ a,S u a=twoDelta j k z a :=
  R.realize {j,k} (twoDelta j k z) (fun a ha=>by
    have hj:a≠j:=fun h=>ha (by simp[h])
    have hk:a≠k:=fun h=>ha (by simp[h])
    simp [twoDelta,hj,hk]) (twoDelta_sum hjk z)

lemma criticalRange_nonzero_unique {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) :
    ∃ f:H,f≠0 ∧ f∈uniquenessSet (fun f k=>S f k) := by
  let j:Z2:=(0,0)
  let k:Z2:=(1,0)
  have hjk:j≠k:=by decide
  obtain ⟨u,hu⟩:=twoDelta_realize R hjk 1
  have huj:S u j=1:=by rw [hu];simp [twoDelta]
  have hNZ:u≠0:=by intro h;rw [h,sample_zero] at huj;norm_num at huj
  refine ⟨u,hNZ,(criticalRange_unique_iff R _).mpr ⟨j,?_⟩⟩
  have H:(fun a=>S u a)=twoDelta j k 1:=funext hu
  rw [H]
  let k':{a:Z2//a≠j}:=⟨k,hjk.symm⟩
  have H' : (fun a:{a:Z2//a≠j}=>‖twoDelta j k 1 a.val‖)=Pi.single k' (1:ℝ) := by
    funext a
    by_cases ha:a.val=k
    · have he:a=k':=Subtype.ext ha
      subst a
      simp [twoDelta,k',hjk.symm]
    · have he:a≠k':=fun H=>ha (congrArg Subtype.val H)
      simp [twoDelta,a.property,ha,Pi.single_eq_of_ne he]
  unfold DominantAt
  rw [H']
  have hS:∀ a∉({k'}:Finset {a:Z2//a≠j}),(Pi.single k' (1:ℝ) : {a:Z2//a≠j}→ℝ) a=0:=by
    intro a ha
    have he:a≠k':=by simpa using ha
    simp [Pi.single_apply,he]
  refine ⟨summable_of_ne_finset_zero (f:=(Pi.single k' (1:ℝ) : {a:Z2//a≠j}→ℝ)) (s:={k'}) hS,?_⟩
  rw [tsum_eq_sum hS]
  simp [twoDelta]

lemma criticalRange_small_ambiguous_nonzero {H:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S:H→L[ℂ] SampleLp} (R:CriticalSampleRange S) {f:H} (hf:f≠0)
    (r:ℝ) (hr:0 < r) :
    ∃ g∈Metric.ball f r,g∉uniquenessSet (fun f k=>S f k) := by
  classical
  by_cases H:∃ i j,Noncollinear (S f i) (S f j)
  · obtain ⟨i,j,h⟩:=H
    exact ⟨f,Metric.mem_ball_self hr,criticalRange_noncollinear_nonunique R h⟩
  · push_neg at H
    have hC:∃ i,S f i≠0 := by
      by_contra! h
      apply hf
      apply R.injective
      apply lp.ext
      funext k
      rw [sample_zero,h]
    obtain ⟨i,hi⟩:=hC
    let j:Z2:=(i.1+1,i.2)
    let k:Z2:=(i.1+2,i.2)
    have hji:j≠i:=by intro h;have :=congrArg Prod.fst h;dsimp[j] at this;omega
    have hki:k≠i:=by intro h;have :=congrArg Prod.fst h;dsimp[k] at this;omega
    have hjk:j≠k:=by intro h;have :=congrArg Prod.fst h;dsimp[j,k] at this;omega
    obtain ⟨u,hu⟩:=twoDelta_realize R hjk (Complex.I*S f i)
    let ε:ℝ:=r/(2*(‖u‖+1))
    have hε:0 < ε:=by dsimp[ε];positivity
    let g:=f+(ε:ℂ)•u
    have hgBall:g∈Metric.ball f r:=by
      rw [Metric.mem_ball,dist_eq_norm]
      change ‖f+(ε:ℂ)•u-f‖<r
      rw [add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_of_nonneg hε.le]
      dsimp[ε]
      have H:2*(‖u‖+1)>0:=by positivity
      rw [div_mul_eq_mul_div,div_lt_iff₀ H]
      nlinarith [mul_nonneg hr.le (norm_nonneg u)]
    have hgi:S g i=S f i:=by change S (f+(ε:ℂ)•u) i=_;rw [sample_add,sample_smul,hu];simp [twoDelta,hji.symm,hki.symm]
    have hgj:S g j=S f j+(ε:ℂ)*(Complex.I*S f i):=by change S (f+(ε:ℂ)•u) j=_;rw [sample_add,sample_smul,hu];simp [twoDelta]
    have hNC:Noncollinear (S g j) (S g i) := by
      intro he
      rw [hgi,hgj] at he
      -- manipulate the actual product with conjugate
      have h0:(S f j*star (S f i)).im=0:=not_not.mp (H j i)
      have hnorm:S f i*star (S f i)=(‖S f i‖:ℂ)^2 := by
        rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast; rfl
      rw [show (S f j+(ε:ℂ)*(Complex.I*S f i))*star (S f i)=
          S f j*star (S f i)+(ε:ℂ)*Complex.I*(S f i*star (S f i)) by ring,Complex.add_im,h0,zero_add,hnorm] at he
      have Hpos:0 < ε*‖S f i‖^2:=mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hi))
      simp only [←Complex.ofReal_pow,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,add_zero,zero_add,mul_one] at he
      nlinarith
    exact ⟨g,hgBall,criticalRange_noncollinear_nonunique R hNC⟩

end
end R366
