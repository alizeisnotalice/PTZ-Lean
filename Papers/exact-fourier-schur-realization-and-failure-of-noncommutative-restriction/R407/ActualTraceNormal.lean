import R407.ActualTraceTracial
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

abbrev OrbitOp := orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D

def orbitNonnegative (A:OrbitOp (Γ:=Γ) D) : Prop :=
  ∀ f:orbitHilbert (Γ:=Γ) D,0≤Complex.re ⟪f,A f⟫_ℂ

def localTraceSum (Y:OrbitOp (Γ:=Γ) D) (S:localizedE d) (F:Finset Γ) : ℝ≥0∞ :=
  ∑t∈F, ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
      Y (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ)

lemma localizedTraceWeight_eq (Y:OrbitOp (Γ:=Γ) D) :
    localizedTraceWeight D hD Y=⨆S:localizedE d,⨆F:Finset Γ,localTraceSum D hD Y S F := rfl

theorem localizedTraceWeight_mono (A B:OrbitOp (Γ:=Γ) D)
    (h:∀v:orbitHilbert (Γ:=Γ) D, Complex.re ⟪v,A v⟫_ℂ≤Complex.re ⟪v,B v⟫_ℂ) :
    localizedTraceWeight D hD A≤localizedTraceWeight D hD B := by
  rw [localizedTraceWeight_eq,localizedTraceWeight_eq]
  apply iSup_le
  intro S
  apply iSup_le
  intro F
  apply le_trans _ (le_iSup_of_le S (le_iSup (localTraceSum D hD B S) F))
  apply Finset.sum_le_sum
  intro t ht
  exact ENNReal.ofReal_le_ofReal (h _)

/-- Normality under every dominated strongly converging net, a genuine
operator-topological normality statement (in particular increasing
positive bounded nets of VN operators). -/
theorem localizedTraceWeight_normal {ι:Type*} (l:Filter ι) [l.NeBot]
    (Y:ι→OrbitOp (Γ:=Γ) D) (B:OrbitOp (Γ:=Γ) D)
    (hLe:∀i v,Complex.re ⟪v,Y i v⟫_ℂ≤Complex.re ⟪v,B v⟫_ℂ)
    (hStrong:∀v,Tendsto (fun i=>Y i v) l (𝓝 (B v))) :
    localizedTraceWeight D hD B=⨆i,localizedTraceWeight D hD (Y i) := by
  apply le_antisymm
  · rw [localizedTraceWeight_eq]
    apply iSup_le
    intro S
    apply iSup_le
    intro F
    have hlim:Tendsto (fun i=>localTraceSum D hD (Y i) S F) l
        (𝓝 (localTraceSum D hD B S F)) := by
      unfold localTraceSum
      apply tendsto_finset_sum
      intro t ht
      let v:=orbitLocalBasis D hD S.val S.property.1 S.property.2 t
      exact (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp
        (continuous_const.inner continuous_id))).continuousAt.tendsto.comp (hStrong v)
    apply le_of_tendsto' hlim
    intro i
    apply le_trans _ (le_iSup (fun i=>localizedTraceWeight D hD (Y i)) i)
    rw [localizedTraceWeight_eq]
    exact le_iSup_of_le S (le_iSup (localTraceSum D hD (Y i) S) F)
  · exact iSup_le (fun i=>localizedTraceWeight_mono D hD (Y i) B (hLe i))

lemma localTraceSum_add (A B:OrbitOp (Γ:=Γ) D) (hA:orbitNonnegative D A) (hB:orbitNonnegative D B)
    (S:localizedE d) (F:Finset Γ) :
    localTraceSum D hD (A+B) S F=localTraceSum D hD A S F+localTraceSum D hD B S F := by
  unfold localTraceSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,ENNReal.ofReal_add (hA _) (hB _)]

lemma xProjection_idempotent (S:Set (RealMat d)) (hS:MeasurableSet S) :
    (xProjection (Γ:=Γ) D S hS).comp (xProjection D S hS)=xProjection D S hS := by
  ext f
  filter_upwards [xProjection_ae D S hS (xProjection D S hS f),xProjection_ae D S hS f] with p hp1 hp2
  change xProjection D S hS (xProjection D S hS f) p=xProjection D S hS f p
  rw [hp1,hp2]
  by_cases h:p.1.1.val∈S <;> simp [h]

section Compression
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma positive_projection_compression (P A:H→L[ℂ]H) (hPs:IsSelfAdjoint P)
    (hP:P.comp P=P) (hC:P.comp A=A.comp P)
    (hA:∀v:H,0≤Complex.re ⟪v,A v⟫_ℂ) (v:H) :
    Complex.re ⟪P v,A (P v)⟫_ℂ≤Complex.re ⟪v,A v⟫_ℂ := by
  let u:=P v
  let w:=v-u
  have hPu:P u=u:=congrArg (fun T:H→L[ℂ]H=>T v) hP
  have hPw:P w=0:=by
    change P (v-u)=0
    rw [map_sub,hPu,sub_self]
  have hComm (f:H):P (A f)=A (P f):=congrArg (fun T:H→L[ℂ]H=>T f) hC
  have hAdj (f g:H):⟪P f,g⟫_ℂ=⟪f,P g⟫_ℂ:=by
    have h:=ContinuousLinearMap.adjoint_inner_left P g f
    change ⟪star P f,g⟫_ℂ=⟪f,P g⟫_ℂ at h
    simpa only [hPs.star_eq] using h
  have h1:⟪u,A w⟫_ℂ=0 := by
    rw [←hPu,hAdj,hComm,hPw,map_zero,inner_zero_right]
  have h2:⟪w,A u⟫_ℂ=0 := by
    have he:P (A u)=A u:=by rw [hComm,hPu]
    rw [←he,←hAdj,hPw,inner_zero_left]
  have hv:u+w=v:=by dsimp only [w]; abel
  have hI : ⟪v,A v⟫_ℂ=⟪u,A u⟫_ℂ+⟪w,A w⟫_ℂ := by
    rw [←hv,map_add,inner_add_right,inner_add_left,inner_add_left,h1,h2,add_zero,zero_add]
  change Complex.re ⟪u,A u⟫_ℂ≤_
  rw [hI,Complex.add_re]
  exact le_add_of_nonneg_right (hA w)
end Compression

lemma localTraceSum_mono_cells (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) (hYpos:orbitNonnegative D Y)
    (S T:localizedE d) (F G:Finset Γ) (hST:S.val⊆T.val) (hFG:F⊆G) :
    localTraceSum D hD Y S F≤localTraceSum D hD Y T G := by
  unfold localTraceSum
  apply le_trans _ (Finset.sum_le_sum_of_subset hFG)
  apply Finset.sum_le_sum
  intro t ht
  apply ENNReal.ofReal_le_ofReal
  let P:=xProjection (Γ:=Γ) D S.val S.property.1
  let v:=orbitLocalBasis D hD T.val T.property.1 T.property.2 t
  have he:P v=orbitLocalBasis D hD S.val S.property.1 S.property.2 t := by
    change xProjection D S.val S.property.1 (orbitLocalBasis D hD T.val T.property.1 T.property.2 t)=_
    rw [xProjection_localBasis D hD S.val T.val S.property.1 T.property.1 T.property.2 t]
    have hI:T.val∩S.val=S.val:=inter_eq_right.mpr hST
    have hB (E W:Set (RealMat d)) (he:E=W) (hE:MeasurableSet E) (hW:MeasurableSet W)
        (hEf:volume E<∞) (hWf:volume W<∞) :
        orbitLocalBasis D hD E hE hEf t=orbitLocalBasis D hD W hW hWf t := by subst W; rfl
    exact hB _ _ hI _ _ _ _
  rw [←he]
  exact positive_projection_compression P Y (xProjection_selfAdjoint D S.val S.property.1)
    (xProjection_idempotent D S.val S.property.1) (xProjection_commutes_VN D hD Y hY S.val S.property.1) hYpos v

theorem localizedTraceWeight_add (A B:OrbitOp (Γ:=Γ) D)
    (hA:A∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hB:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hApos:orbitNonnegative D A) (hBpos:orbitNonnegative D B) :
    localizedTraceWeight D hD (A+B)=localizedTraceWeight D hD A+localizedTraceWeight D hD B := by
  letI : Nonempty (localizedE d):=⟨⟨∅,MeasurableSet.empty,by simp⟩⟩
  rw [localizedTraceWeight_eq,localizedTraceWeight_eq,localizedTraceWeight_eq]
  apply le_antisymm
  · apply iSup_le
    intro S
    apply iSup_le
    intro F
    rw [localTraceSum_add D hD A B hApos hBpos]
    exact add_le_add (le_iSup_of_le S (le_iSup (localTraceSum D hD A S) F))
      (le_iSup_of_le S (le_iSup (localTraceSum D hD B S) F))
  · simp_rw [ENNReal.iSup_add,ENNReal.add_iSup]
    apply iSup_le
    intro S
    apply iSup_le
    intro F
    apply iSup_le
    intro T
    apply iSup_le
    intro G
    let U:localizedE d:=⟨S.val∪T.val,S.property.1.union T.property.1,
      (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨S.property.2,T.property.2⟩)⟩
    apply le_trans _ (le_iSup_of_le U (le_iSup (localTraceSum D hD (A+B) U) (F∪G)))
    rw [localTraceSum_add D hD A B hApos hBpos]
    exact add_le_add (localTraceSum_mono_cells D hD A hA hApos S U F (F∪G) subset_union_left Finset.subset_union_left)
      (localTraceSum_mono_cells D hD B hB hBpos T U G (F∪G) subset_union_right Finset.subset_union_right)

end
end R407
