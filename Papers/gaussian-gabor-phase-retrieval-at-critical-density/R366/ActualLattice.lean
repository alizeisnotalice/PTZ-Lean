import R366.SL2Covariance
import R366.CriticalUnitLattice
namespace R366
open Set Complex MeasureTheory
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def latticeIndex (k:Z2):Plane := ((-k.2:ℤ),k.1)
def latticeSamples (C:ℂ){γ:ℂ}(hg:0<γ.re)(A:Plane→Plane)(f:SignalL2)(k:Z2):ℂ :=
  inner ℂ (realGaborAtom C hg (A (latticeIndex k)).1 (A (latticeIndex k)).2) f

lemma real_int_atom (C:ℂ){γ:ℂ}(hg:0<γ.re)(m n:ℤ):
    realGaborAtom C hg m n=gaborAtom C hg m n:=by
  apply Lp.ext
  filter_upwards [realGaborAtom_ae C hg m n, (gaborFunction_memLp C hg m n).coeFn_toLp] with t ht h
  rw [ht]
  change realGaborFunction C γ m n t=((gaborFunction_memLp C hg m n).toLp (gaborFunction C γ m n)) t
  rw [h]
  simp [realGaborFunction,gaborFunction]

lemma latticeSamples_id (C:ℂ){γ:ℂ}(hg:0<γ.re):
    latticeSamples C hg id=actualGaborSample C hg := by
  funext f k
  unfold latticeSamples latticeIndex actualGaborSample
  simp only [id_eq]
  rw [real_int_atom]

/-- Global phase equivalence reflects under a unitary homeomorphism. -/
lemma phaseEquiv_iso_iff (U:SignalL2≃ₗᵢ[ℂ] SignalL2)(f h:SignalL2):
    PhaseEquiv (U f) (U h)↔PhaseEquiv f h:=by
  constructor
  · rintro ⟨ω,hω,h⟩
    exact ⟨ω,hω,U.injective (by rw [map_smul];exact h)⟩
  · rintro ⟨ω,hω,rfl⟩
    exact ⟨ω,hω,map_smul U ω f⟩

lemma uniqueness_iso {S T:SignalL2→Z2→ℂ}(U:SignalL2≃ₗᵢ[ℂ] SignalL2)
    (hm:∀ f k,‖S f k‖=‖T (U f) k‖):
    uniquenessSet S=U ⁻¹' uniquenessSet T:= by
  ext f
  change (∀ h, (∀ k,‖S h k‖=‖S f k‖)→PhaseEquiv f h)↔
    (∀ h, (∀ k,‖T h k‖=‖T (U f) k‖)→PhaseEquiv (U f) h)
  constructor
  · intro H h hh
    obtain ⟨g,rfl⟩:=U.surjective h
    apply (phaseEquiv_iso_iff U f g).mpr
    exact H g (fun k=>by rw [hm,hm];exact hh k)
  · intro H h hh
    apply (phaseEquiv_iso_iff U f h).mp
    exact H (U h) (fun k=>by rw [←hm,←hm];exact hh k)

lemma inner_phase_norm (U:SignalL2≃ₗᵢ[ℂ] SignalL2){a b f:SignalL2}{ω:ℂ}
    (hω:‖ω‖=1)(h:U a=ω•b):‖inner ℂ a f‖=‖inner ℂ b (U f)‖ := by
  rw [←U.inner_map_map,h,inner_smul_left,norm_mul,Complex.norm_conj,hω,one_mul]

/-- Metaplectic transfer from a positively oriented lattice of area s²
to the square lattice with the same area. Both maps use actual Gaussian atoms. -/
def scalePlane (s:ℝ)(p:Plane):Plane:=(s*p.1,s*p.2)

theorem lattice_to_square {a b c d s:ℝ}(hs:0<s)(hdet:a*d-b*c=s^2)
    {C γ:ℂ}(hC:C≠0)(hg:0<γ.re):
    ∃ (C' γ':ℂ)(hC':C'≠0)(hg':0<γ'.re)(U:SignalL2≃ₗᵢ[ℂ] SignalL2),
      ∀ f k, ‖latticeSamples C hg (planeMatrix a b c d) f k‖=
       ‖latticeSamples C' hg' (scalePlane s) (U f) k‖ := by
  have hs0:=hs.ne'
  have hd:(d/s)*(a/s)-(-b/s)*(-c/s)=1:=by
    field_simp [hs0]
    nlinarith
  obtain ⟨C',γ',hC',hg',U,H⟩:=covariance_sl2 hd C γ hC hg
  refine ⟨C',γ',hC',hg',U,?_⟩
  intro f k
  let p:=latticeIndex k
  let t:=planeMatrix a b c d p
  have he:planeMatrix (d/s) (-b/s) (-c/s) (a/s) t=scalePlane s p:=by
    apply Prod.ext
    · dsimp[t,planeMatrix,scalePlane]
      field_simp [hs0]
      linear_combination p.1*hdet
    · dsimp[t,planeMatrix,scalePlane]
      field_simp [hs0]
      linear_combination (p.2*s)*hdet
  obtain ⟨ω,hω,h⟩:=H t.1 t.2
  have hP:(t.1,t.2)=t:=by cases t;rfl
  rw [hP,he] at h
  exact inner_phase_norm U hω h

theorem critical_actual_lattice {a b c d:ℝ}(hdet:a*d-b*c=1)
    {C γ:ℂ}(hC:C≠0)(hg:0<γ.re):
    let S:=latticeSamples C hg (planeMatrix a b c d)
    IsClosed (uniquenessSet S) ∧ IsNowhereDense (uniquenessSet S) ∧
      (0:SignalL2)∈uniquenessSet S ∧ (∃ f:SignalL2,f≠0 ∧ f∈uniquenessSet S) ∧
      ∀ f, f∈uniquenessSet S↔∃ j,DominantAt (S f) j := by
  dsimp only
  obtain ⟨C',γ',hC',hg',U,hm⟩:=lattice_to_square (s:=1) (by norm_num) (by simpa using hdet) hC hg
  have hs:scalePlane 1=id:=by funext p;apply Prod.ext <;> simp [scalePlane]
  simp only [hs,latticeSamples_id] at hm
  obtain ⟨hc,hn,h0,hnz,hD⟩:=critical_integer_chirped_gaussian hC' hg'
  let S:=latticeSamples C hg (planeMatrix a b c d)
  let T:=actualGaborSample C' hg'
  have he:uniquenessSet S=U ⁻¹' uniquenessSet T:=uniqueness_iso U hm
  change IsClosed (uniquenessSet S) ∧ IsNowhereDense (uniquenessSet S) ∧
      (0:SignalL2)∈uniquenessSet S ∧ (∃ f:SignalL2,f≠0 ∧ f∈uniquenessSet S) ∧
      ∀ f, f∈uniquenessSet S↔∃ j,DominantAt (S f) j
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [he]
    exact hc.preimage U.continuous
  · rw [he]
    unfold IsNowhereDense at *
    change interior (closure (U.toHomeomorph ⁻¹' uniquenessSet T))=∅
    rw [←U.toHomeomorph.preimage_closure,←U.toHomeomorph.preimage_interior,hn,preimage_empty]
  · rw [he]
    simpa using h0
  · obtain ⟨f,hf,hfU⟩:=hnz
    refine ⟨U.symm f,?_,?_⟩
    · intro hz
      apply hf
      simpa using congrArg U hz
    · rw [he]
      simpa using hfU
  · intro f
    rw [he]
    change U f∈uniquenessSet T↔_
    rw [hD]
    constructor <;> rintro ⟨j,hj⟩ <;> refine ⟨j,?_⟩
    · exact (norm_dominant_transfer (hm f)).mpr hj
    · exact (norm_dominant_transfer (hm f)).mp hj

end
end R366
