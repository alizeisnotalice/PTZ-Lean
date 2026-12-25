import R407.ActualSimpleBlockPGeneral
namespace R407
open MeasureTheory Set Filter Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {Γ K:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]

lemma actual_count_prod :
    (Measure.count:Measure Γ).prod (Measure.count:Measure K)=Measure.count := by
  apply Measure.ext_of_singleton
  intro p
  rw [←Set.singleton_prod_singleton,Measure.prod_prod]
  simp

/-- The explicit Hilbert space for a matrix amplification with a redundant
multiplicity copy of its finite index set. The last coordinate is untouched
by the amplified algebra and its trace fixes that coordinate at identity. -/
abbrev AmpTotal (D:Set (RealMat d)) (Γ K:Type*) := ((((D×Γ)×Γ)×K)×K)

def ampCountMeasure : Measure (AmpTotal D Γ K) :=
  ((orbitProductMeasure (Γ:=Γ) D).prod (Measure.count:Measure K)).prod Measure.count

def ampReassoc : ((D×(Γ×K))×(Γ×K))≃ᵐ AmpTotal D Γ K where
  toFun p:=((((p.1.1,p.1.2.1),p.2.1),p.1.2.2),p.2.2)
  invFun p:=((p.1.1.1.1,(p.1.1.1.2,p.1.2)),(p.1.1.2,p.2))
  left_inv:=by intro p;rcases p with ⟨⟨x,t,k⟩,r,l⟩;rfl
  right_inv:=by intro p;rcases p with ⟨⟨⟨⟨x,t⟩,r⟩,k⟩,l⟩;rfl
  measurable_toFun:=by
    change Measurable (fun p:((D×(Γ×K))×(Γ×K))=>((((p.1.1,p.1.2.1),p.2.1),p.1.2.2),p.2.2))
    fun_prop
  measurable_invFun:=by
    change Measurable (fun p:AmpTotal D Γ K=>((p.1.1.1.1,(p.1.1.1.2,p.1.2)),(p.1.1.2,p.2)))
    fun_prop

include hD in
theorem ampReassoc_preserving : MeasurePreserving (ampReassoc (Γ:=Γ) (K:=K) D)
    (orbitProductMeasure (Γ:=Γ×K) D) (ampCountMeasure (Γ:=Γ) (K:=K) D) := by
  let μ:=orbitDomainMeasure D
  let ν:Measure Γ:=Measure.count
  let κ:Measure K:=Measure.count
  letI:=orbitDomain_sigmaFinite D hD
  have hcount:ν.prod κ=(Measure.count:Measure (Γ×K)):=actual_count_prod
  have e1:=((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc).prod
    (MeasurePreserving.id (ν.prod κ))
  have e2:=measurePreserving_prodAssoc (μ.prod ν) κ (ν.prod κ)
  have e3:=(MeasurePreserving.id (μ.prod ν)).prod
    ((measurePreserving_prodAssoc κ ν κ).symm MeasurableEquiv.prodAssoc)
  have e4:=(MeasurePreserving.id (μ.prod ν)).prod
    ((Measure.measurePreserving_swap (μ:=κ) (ν:=ν)).prod (MeasurePreserving.id κ))
  have e5:=(measurePreserving_prodAssoc (μ.prod ν) (ν.prod κ) κ).symm MeasurableEquiv.prodAssoc
  have e6:=((measurePreserving_prodAssoc (μ.prod ν) ν κ).symm MeasurableEquiv.prodAssoc).prod (MeasurePreserving.id κ)
  have h:=e6.comp (e5.comp (e4.comp (e3.comp (e2.comp e1))))
  change MeasurePreserving (ampReassoc D) ((μ.prod (Measure.count:Measure (Γ×K))).prod Measure.count) (((μ.prod ν).prod ν).prod κ |>.prod κ)
  rw [←hcount]
  exact h

abbrev ampHilbert : Type _ := Lp ℂ 2 (ampCountMeasure (Γ:=Γ) (K:=K) D)

def ampCoordinateIso : ampHilbert (Γ:=Γ) (K:=K) D ≃ₗᵢ[ℂ] orbitHilbert (Γ:=Γ×K) D :=
  lpPullbackEquiv (ampReassoc D) (ampReassoc_preserving D hD)

/-- In genuine amplified Hilbert coordinates the actual product-label
matrix unit is precisely the original spatial row/column matrix unit
together with the extra finite matrix row/column; independent orbit and
finite multiplicity labels are unchanged. -/
theorem amp_matrixUnit_action (t s:Γ) (i j:K) (E:Set (RealMat d)) (hE:MeasurableSet E)
    (f:ampHilbert (Γ:=Γ) (K:=K) D) :
    ((ampCoordinateIso D hD).symm
      (localizedMatrixUnit D hD E hE (t,i) (s,j) (ampCoordinateIso D hD f)) :
      AmpTotal D Γ K→ℂ) =ᵐ[ampCountMeasure (Γ:=Γ) (K:=K) D]
      fun p=> if p.1.1.1.1.val∈E∧p.1.1.1.2=t∧p.1.2=i
        then f ((((p.1.1.1.1,s),p.1.1.2),j),p.2) else 0 := by
  let e:=ampReassoc (Γ:=Γ) (K:=K) D
  let h:=ampReassoc_preserving (Γ:=Γ) (K:=K) D hD
  let U:=ampCoordinateIso (Γ:=Γ) (K:=K) D hD
  let V:=localizedMatrixUnit D hD E hE (t,i) (s,j)
  have hBack:((U.symm (V (U f))):AmpTotal D Γ K→ℂ)=ᵐ[ampCountMeasure (Γ:=Γ) (K:=K) D]fun p=>V (U f) (e.symm p) := by
    have h0:=lpPullbackEquiv_ae e h (U.symm (V (U f)))
    change ((U (U.symm (V (U f)))):((D×(Γ×K))×(Γ×K))→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ×K) D] fun q=>U.symm (V (U f)) (e q) at h0
    rw [LinearIsometryEquiv.apply_symm_apply] at h0
    filter_upwards [(h.symm e).quasiMeasurePreserving.ae h0] with p hp
    simpa only [MeasurableEquiv.apply_symm_apply] using hp.symm
  have h1:=(h.symm e).quasiMeasurePreserving.ae (localizedMatrixUnit_ae D hD E hE (t,i) (s,j) (U f))
  have hf:=lpPullbackEquiv_ae e h f
  have hd:∀ᵐ q∂orbitProductMeasure (Γ:=Γ×K) D,
      q.1.2=(t,i) → U f ((q.1.1,(s,j)),q.2)=f (e ((q.1.1,(s,j)),q.2)) := by
    have hh:=(orbitShiftMap_preserving D hD ((t,i)*(s,j)⁻¹)).quasiMeasurePreserving.ae hf
    filter_upwards [hh] with q hq ht
    have hts:((t,i)*(s,j)⁻¹)⁻¹*(t,i)=(s,j):=by group
    simpa only [orbitShiftMap,ht,hts] using hq
  have h2:=(h.symm e).quasiMeasurePreserving.ae hd
  filter_upwards [hBack,h1,h2] with p hb hu hf
  rw [hb,hu]
  have hpcoord:e.symm p=((p.1.1.1.1,(p.1.1.1.2,p.1.2)),(p.1.1.2,p.2)):=rfl
  rw [hpcoord] at hf ⊢
  by_cases hp:p.1.1.1.1.val∈E∧p.1.1.1.2=t∧p.1.2=i
  · have heq:(p.1.1.1.2,p.1.2)=(t,i):=Prod.ext hp.2.1 hp.2.2
    rw [if_pos ⟨hp.1,heq⟩,if_pos hp]
    exact hf heq
  · rw [if_neg (fun hh=>hp ⟨hh.1,congrArg Prod.fst hh.2,congrArg Prod.snd hh.2⟩),if_neg hp]

end
end R407
