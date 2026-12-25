import R411.MikhlinFullLower
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def eucCoords {n : ℕ} (z : Fin n→ℝ) : DVec n := (EuclideanSpace.equiv (Fin n) ℝ).symm z

@[simp] lemma eucCoords_apply {n : ℕ} (z : Fin n→ℝ) (i : Fin n) : eucCoords z i=z i := rfl

def eucPre {a b : ℕ} (x : DVec (a+b)) : DVec a := eucCoords (fun i=>x (Fin.castAdd b i))
def eucPost {a b : ℕ} (x : DVec (a+b)) : DVec b := eucCoords (fun i=>x (Fin.natAdd a i))
def eucMerge {a b : ℕ} (u : DVec a) (w : DVec b) : DVec (a+b) :=
  eucCoords (Fin.addCases (fun i=>u i) (fun i=>w i))

@[simp] lemma eucPre_apply {a b : ℕ} (x : DVec (a+b)) (i : Fin a) :
    eucPre x i=x (Fin.castAdd b i) := rfl
@[simp] lemma eucPost_apply {a b : ℕ} (x : DVec (a+b)) (i : Fin b) :
    eucPost x i=x (Fin.natAdd a i) := rfl
@[simp] lemma eucMerge_left {a b : ℕ} (u : DVec a) (w : DVec b) (i : Fin a) :
    eucMerge u w (Fin.castAdd b i)=u i := by simp [eucMerge]
@[simp] lemma eucMerge_right {a b : ℕ} (u : DVec a) (w : DVec b) (i : Fin b) :
    eucMerge u w (Fin.natAdd a i)=w i := by simp [eucMerge]

lemma eucNorm_sq_sum {n : ℕ} (u : DVec n) : ‖u‖^2=∑ i, (u i)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  congr 1
  funext i
  rw [Real.norm_eq_abs,sq_abs]

lemma eucNorm_sq_split {a b : ℕ} (x : DVec (a+b)) :
    ‖x‖^2=‖eucPre x‖^2+‖eucPost x‖^2 := by
  simp_rw [eucNorm_sq_sum,eucPre_apply,eucPost_apply]
  exact Fin.sum_univ_add _

lemma eucMerge_norm_sq {a b : ℕ} (u : DVec a) (w : DVec b) :
    ‖eucMerge u w‖^2=‖u‖^2+‖w‖^2 := by
  rw [eucNorm_sq_split]
  congr 1 <;> rw [eucNorm_sq_sum,eucNorm_sq_sum] <;> simp

def eucLineFrameFun {a b : ℕ} (v : DVec a) (y : DVec (1+b)) : DVec (a+b) :=
  eucMerge ((y (Fin.castAdd b ⟨0,by omega⟩)) • v) (eucPost y)

def eucLineFrame {a b : ℕ} (v : DVec a) (hv : ‖v‖=1) : DVec (1+b)→ₗᵢ[ℝ] DVec (a+b) where
  toFun := eucLineFrameFun v
  map_add' x y := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [eucLineFrameFun,add_mul]
    | right i => simp [eucLineFrameFun]
  map_smul' c y := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [eucLineFrameFun,mul_assoc]
    | right i => simp [eucLineFrameFun]
  norm_map' y := by
    change ‖eucLineFrameFun v y‖=‖y‖
    have Hsq : ‖eucLineFrameFun v y‖^2=‖y‖^2 := by
      rw [eucLineFrameFun,eucMerge_norm_sq,eucNorm_sq_split y,norm_smul,hv,mul_one]
      have H : ‖(eucPre (a:=1) (b:=b) y)‖^2=(y (Fin.castAdd b ⟨0,by omega⟩))^2 := by
        rw [eucNorm_sq_sum,Fin.sum_univ_one,eucPre_apply]
        congr 2
      rw [H,Real.norm_eq_abs,sq_abs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp Hsq with H|H
    · exact H
    · linarith [norm_nonneg (eucLineFrameFun v y),norm_nonneg y]

@[simp] lemma eucLineFrame_apply {a b : ℕ} (v : DVec a) (hv : ‖v‖=1) (y : DVec (1+b)) :
    eucLineFrame (b:=b) v hv y=eucLineFrameFun v y := rfl

def actualLinePlusPlane {a b : ℕ} (v : DVec a) (hv : ‖v‖=1) : ActualGrassmannian (1+b) (a+b) :=
  ⟨LinearMap.range (eucLineFrame (b:=b) v hv).toLinearMap,by
    have H := LinearMap.finrank_range_add_finrank_ker (eucLineFrame (b:=b) v hv).toLinearMap
    have Hker : LinearMap.ker (eucLineFrame (b:=b) v hv).toLinearMap=⊥ := LinearMap.ker_eq_bot.mpr (eucLineFrame (b:=b) v hv).injective
    rw [Hker,finrank_bot,add_zero,finrank_euclideanSpace_fin] at H
    exact H⟩

def lineFrameIso {k m : ℕ} (L : DVec k→ₗᵢ[ℝ] DVec m) : DVec k ≃ₗᵢ[ℝ] LinearMap.range L.toLinearMap :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap:=L.toLinearMap.codRestrict (LinearMap.range L.toLinearMap) (fun x=>⟨x,rfl⟩)
      norm_map' := L.norm_map }
    (by intro x; obtain ⟨y,hy⟩:=x.property; exact ⟨y,Subtype.ext hy⟩)

lemma actualThinAverage_eq_isometric_frame {k m : ℕ} (W : ActualGrassmannian k m)
    (L : DVec k→ₗᵢ[ℝ] DVec m) (hL : LinearMap.range L.toLinearMap=W.val)
    (r : ℝ) {f : DInput m} (hf : Measurable f) (x : DVec m) :
    actualThinAverage W r f x= (volume (ball (0:DVec k) r))⁻¹*
      ∫⁻ y in ball (0:DVec k) r,‖f (x+L y)‖ₑ := by
  let E : DVec k ≃ₗᵢ[ℝ] W.val :=
    LinearIsometryEquiv.ofSurjective
      {toLinearMap:=L.toLinearMap.codRestrict W.val (fun y=>hL ▸ ⟨y,rfl⟩)
       norm_map':=L.norm_map}
      (by
        intro z
        have hz : (z:DVec m)∈LinearMap.range L.toLinearMap := hL.symm ▸ z.property
        obtain ⟨y,hy⟩:=hz
        exact ⟨y,Subtype.ext hy⟩)
  let E0 : DVec k ≃ₗᵢ[ℝ] W.val :=
    ((stdOrthonormalBasis ℝ W.val).reindex (finCongr W.property)).repr.symm
  let U : DVec k ≃ₗᵢ[ℝ] DVec k := E.trans E0.symm
  have hU : ∀ y,actualPlaneFrame W (U y)=L y := by
    intro y
    change ((E0 (E0.symm (E y)):W.val):DVec m)=L y
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hpre : U ⁻¹' ball (0:DVec k) r=ball (0:DVec k) r := by
    ext y
    simp [mem_ball,dist_zero_right,U.norm_map]
  have hm : MeasurePreserving U (volume.restrict (ball (0:DVec k) r)) (volume.restrict (ball (0:DVec k) r)) := by
    have H := U.measurePreserving.restrict_preimage (s:=ball (0:DVec k) r) measurableSet_ball
    simpa only [hpre] using H
  have H := hm.lintegral_comp (f:=fun y=>‖f (x+actualPlaneFrame W y)‖ₑ)
    (hf.enorm.comp (measurable_const.add (actualPlaneFrame W).continuous.measurable))
  simp_rw [hU] at H
  unfold actualThinAverage
  rw [H]

def eucBox {n : ℕ} (l u : Fin n→ℝ) : Set (DVec n) :=
  {x | ∀ i, x i∈Icc (l i) (u i)}

lemma eucBox_measurable {n : ℕ} (l u : Fin n→ℝ) : MeasurableSet (eucBox l u) := by
  let e := EuclideanSpace.measurableEquiv (Fin n)
  have H : e ⁻¹' (Set.univ.pi (fun i=>Icc (l i) (u i)))=eucBox l u := by
    ext x
    rw [mem_preimage,mem_univ_pi]
    rfl
  have hm : MeasurableSet (Set.univ.pi (fun i=>Icc (l i) (u i))) :=
    (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _=>measurableSet_Icc))
  rw [← H]
  exact hm.preimage e.measurable

lemma eucBox_volume {n : ℕ} (l u : Fin n→ℝ) :
    volume (eucBox l u)=∏ i, ENNReal.ofReal (u i-l i) := by
  let e := EuclideanSpace.measurableEquiv (Fin n)
  have H : e ⁻¹' (Set.univ.pi (fun i=>Icc (l i) (u i)))=eucBox l u := by
    ext x
    rw [mem_preimage,mem_univ_pi]
    rfl
  have hm : MeasurableSet (Set.univ.pi (fun i=>Icc (l i) (u i))) :=
    (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _=>measurableSet_Icc))
  have hE := (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).measure_preimage hm.nullMeasurableSet
  change volume (e ⁻¹' (Set.univ.pi (fun i=>Icc (l i) (u i))))=volume (Set.univ.pi (fun i=>Icc (l i) (u i))) at hE
  rw [H] at hE
  rw [hE]
  change Measure.pi (fun _ : Fin n=> (volume:Measure ℝ)) _=_
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc]

end
end R411
