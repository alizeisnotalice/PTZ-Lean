import R366.Defs
namespace R366
open Set Filter Complex
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

variable {H J:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

def atomSample (a:J→H)(f:H)(k:J):ℂ:=inner ℂ (a k) f
def dualAtomSample (a:J→H)(d:WeakDual ℂ H)(k:J):ℂ:=conj (d (a k))

lemma dualAtomSample_of_signal (a:J→H)(h:H)(k:J):
    dualAtomSample a ((InnerProductSpace.toDual ℂ H h).toWeakDual) k = atomSample a h k:=by
  unfold dualAtomSample atomSample
  change conj (inner ℂ h (a k))=inner ℂ (a k) h
  exact inner_conj_symm _ _

lemma atomSample_cont (a:J→H)(k:J):Continuous (fun f=>atomSample a f k):=(innerSL ℂ (a k)).continuous
lemma dualAtomSample_cont (a:J→H)(k:J):Continuous (fun d=>dualAtomSample a d k):=
    Complex.continuous_conj.comp (WeakDual.eval_continuous (a k))

def crossAmbiguity (a:J→H)(M δ:ℝ)(j k:J):Set H:=
  {f | ∃ h:H,‖h‖≤M ∧ (∀ l,‖atomSample a h l‖=‖atomSample a f l‖) ∧
    δ≤‖atomSample a h j*atomSample a f k-atomSample a f j*atomSample a h k‖}

/-- A genuine closed ambiguity witness based on two sample coordinates
and a bound on the competitor's Hilbert norm. No frame lower bound or
weak-norm semicontinuity of phase distance is needed. -/
theorem crossAmbiguity_closed (a:J→H)(M δ:ℝ)(j k:J):
    IsClosed (crossAmbiguity a M δ j k) := by
  let K:Set (WeakDual ℂ H):=WeakDual.toNormedDual ⁻¹' Metric.closedBall (0:NormedSpace.Dual ℂ H) M
  have hK:IsCompact K:=WeakDual.isCompact_closedBall ℂ (0:NormedSpace.Dual ℂ H) M
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let S : Set (H×K) :=
    {p | (∀ l,‖dualAtomSample a (p.2:WeakDual ℂ H) l‖=‖atomSample a p.1 l‖) ∧
      δ≤‖dualAtomSample a (p.2:WeakDual ℂ H) j*atomSample a p.1 k-
        atomSample a p.1 j*dualAtomSample a (p.2:WeakDual ℂ H) k‖}
  have ha:∀l,Continuous (fun p:H×K=>atomSample a p.1 l):=fun l=>(atomSample_cont a l).comp continuous_fst
  have hd:∀l,Continuous (fun p:H×K=>dualAtomSample a (p.2:WeakDual ℂ H) l):=fun l=>
    (dualAtomSample_cont a l).comp (continuous_subtype_val.comp continuous_snd)
  have hEq:IsClosed {p:H×K | ∀l,‖dualAtomSample a (p.2:WeakDual ℂ H) l‖=‖atomSample a p.1 l‖}:=by
    rw [show {p:H×K | ∀l,‖dualAtomSample a (p.2:WeakDual ℂ H) l‖=‖atomSample a p.1 l‖}=
      ⋂ l:J, {p:H×K | ‖dualAtomSample a (p.2:WeakDual ℂ H) l‖=‖atomSample a p.1 l‖} by ext p;simp]
    exact isClosed_iInter (fun l=>isClosed_eq (hd l).norm (ha l).norm)
  have hCross:IsClosed {p:H×K | δ≤‖dualAtomSample a (p.2:WeakDual ℂ H) j*atomSample a p.1 k-
        atomSample a p.1 j*dualAtomSample a (p.2:WeakDual ℂ H) k‖}:=
    isClosed_le continuous_const (((hd j).mul (ha k)).sub ((ha j).mul (hd k))).norm
  have hS:IsClosed S:=hEq.inter hCross
  have he:crossAmbiguity a M δ j k=Prod.fst '' S:=by
    ext f
    constructor
    · rintro ⟨h,hM,hMag,hC⟩
      let d:WeakDual ℂ H:=(InnerProductSpace.toDual ℂ H h).toWeakDual
      have hdK:d∈K:=by
        change dist (InnerProductSpace.toDual ℂ H h) 0≤M
        rwa [dist_zero_right,LinearIsometryEquiv.norm_map]
      refine ⟨(f,⟨d,hdK⟩),?_,rfl⟩
      change (∀ l,‖dualAtomSample a d l‖=‖atomSample a f l‖) ∧
        δ≤‖dualAtomSample a d j*atomSample a f k-atomSample a f j*dualAtomSample a d k‖
      simp only [d,dualAtomSample_of_signal]
      exact ⟨hMag,hC⟩
    · rintro ⟨⟨f',d⟩,⟨hMag,hC⟩,rfl⟩
      let h:= (InnerProductSpace.toDual ℂ H).symm (WeakDual.toNormedDual (d:WeakDual ℂ H))
      have hdEq:(InnerProductSpace.toDual ℂ H h).toWeakDual=(d:WeakDual ℂ H):=by
        dsimp[h];rw [LinearIsometryEquiv.apply_symm_apply]
      have hsamp:∀l,atomSample a h l=dualAtomSample a (d:WeakDual ℂ H) l:=by
        intro l;rw [←dualAtomSample_of_signal a h l,hdEq]
      refine ⟨h,?_,?_,?_⟩
      · have hD := d.property
        change dist (WeakDual.toNormedDual (d:WeakDual ℂ H)) 0≤M at hD
        rwa [dist_zero_right,←LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ H).symm] at hD
      · intro l
        rw [hsamp]
        exact hMag l
      · rw [hsamp,hsamp]
        exact hC
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hS

lemma phase_of_cross_zero (a:J→H)(hinj:Function.Injective (atomSample a)){f h:H}
    (hMag:∀j,‖atomSample a h j‖=‖atomSample a f j‖)
    (hC:∀j k,atomSample a h j*atomSample a f k-atomSample a f j*atomSample a h k=0):
    PhaseEquiv f h := by
  by_cases hf:∀j,atomSample a f j=0
  · have he:atomSample a h=atomSample a f:=by
      funext j;rw [hf]
      exact norm_eq_zero.mp (by rw[hMag,hf,norm_zero])
    exact ⟨1,by simp,by rw [one_smul];exact hinj he⟩
  push_neg at hf
  obtain ⟨j,hj⟩:=hf
  let ω:=atomSample a h j/atomSample a f j
  refine ⟨ω,?_,hinj ?_⟩
  · dsimp [ω]
    rw [norm_div,hMag,div_self (norm_ne_zero_iff.mpr hj)]
  · funext k
    have he:atomSample a (ω•f) k=ω*atomSample a f k:=by unfold atomSample;rw[inner_smul_right]
    rw [he]
    dsimp [ω]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hj).mpr
    have H:=sub_eq_zero.mp (hC j k)
    linear_combination -H

lemma phase_cross_zero (a:J→H){f h:H}(hp:PhaseEquiv f h)(j k:J):
    atomSample a h j*atomSample a f k-atomSample a f j*atomSample a h k=0:=by
  obtain ⟨ω,hω,rfl⟩:=hp
  unfold atomSample
  rw [inner_smul_right,inner_smul_right]
  ring

/-- Stronger Gδ theorem specialized to arbitrary injective countable
collections of actual Hilbert atoms; sufficient for the dense-lattice
regime, without invoking a general Fock frame lower-bound theorem. -/
theorem injective_atom_unique_Gdelta [Countable J](a:J→H)(hinj:Function.Injective (atomSample a)):
    IsGδ (uniquenessSet (atomSample a)) :=by
  let Bad(M n:ℕ)(j k:J):Set H:=crossAmbiguity a M (1/(n+1:ℝ)) j k
  have he:uniquenessSet (atomSample a)=⋂ M:ℕ,⋂n:ℕ,⋂j:J,⋂k:J,(Bad M n j k)ᶜ:=by
    ext f
    constructor
    · intro H
      simp only [mem_iInter,mem_compl_iff]
      intro M n j k hh
      obtain ⟨g,hM,hMag,hC⟩:=hh
      have hp:=H g hMag
      rw [phase_cross_zero a hp j k,norm_zero] at hC
      exact (not_le.mpr (by positivity : 0<(1/(n+1:ℝ)))) hC
    · intro H h hmag
      apply phase_of_cross_zero a hinj hmag
      intro j k
      by_contra hz
      have hpos:=norm_pos_iff.mpr hz
      obtain ⟨n,hn⟩:=exists_nat_one_div_lt hpos
      obtain ⟨M,hM⟩:=exists_nat_ge ‖h‖
      simp only [mem_iInter,mem_compl_iff] at H
      exact H M n j k ⟨h,hM,hmag,hn.le⟩
  rw [he]
  exact IsGδ.iInter (fun M=>IsGδ.iInter (fun n=>IsGδ.iInter (fun j=>IsGδ.iInter_of_isOpen (fun k=>(crossAmbiguity_closed a M (1/(n+1:ℝ)) j k).isOpen_compl))))

end
end R366
