import R411.ThinRandomRank
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

/-- Remove the component parallel to u (if u=0 the map is the identity).
The actual finite-dimensional construction is measurable and equivariant,
not an unspecified choice of a nullspace direction. -/
def thinRemoveProjection {m : ℕ} (u x : DVec m) : DVec m :=
  x-(inner ℝ u x/‖u‖^2)•u

lemma thinRemoveProjection_inner {m : ℕ} (u x : DVec m) : inner ℝ u (thinRemoveProjection u x)=0 := by
  by_cases h : u=0
  · simp [h,thinRemoveProjection]
  · have hu : ‖u‖^2≠0 := by positivity
    rw [thinRemoveProjection,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ hu,sub_self]

/-- Recursive residual after removing the span of a finite family of
vectors, without any division on a nonzero assumption. -/
def thinResidual {m : ℕ} : (r : ℕ)→(Fin r→DVec m)→DVec m→DVec m
  | 0,_,x=>x
  | r+1,w,x=>thinRemoveProjection (thinResidual r (Fin.tail w) (w 0)) (thinResidual r (Fin.tail w) x)

lemma thinResidual_measurable {m : ℕ} (r : ℕ) :
    Measurable (fun z : (Fin r→DVec m)×DVec m=>thinResidual r z.1 z.2) := by
  induction r with
  | zero => exact measurable_snd
  | succ r IH =>
    have hTail : Measurable (fun w : Fin (r+1)→DVec m=>Fin.tail w) :=
      measurable_pi_lambda _ (fun i=>measurable_pi_apply (i.succ))
    have h1 : Measurable (fun z : (Fin (r+1)→DVec m)×DVec m=>thinResidual r (Fin.tail z.1) (z.1 0)) :=
      IH.comp ((hTail.comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_fst))
    have h2 : Measurable (fun z : (Fin (r+1)→DVec m)×DVec m=>thinResidual r (Fin.tail z.1) z.2) :=
      IH.comp ((hTail.comp measurable_fst).prodMk measurable_snd)
    change Measurable (fun z : (Fin (r+1)→DVec m)×DVec m=>
      thinRemoveProjection (thinResidual r (Fin.tail z.1) (z.1 0)) (thinResidual r (Fin.tail z.1) z.2))
    unfold thinRemoveProjection
    fun_prop

/-- Residual characterization: it is perpendicular to every original row,
and the part removed lies in their actual span. This covers dependent
or zero rows as well. -/
theorem thinResidual_characterization {m : ℕ} (r : ℕ) (w : Fin r→DVec m) (x : DVec m) :
    thinResidual r w x∈(Submodule.span ℝ (range w))ᗮ ∧ x-thinResidual r w x∈Submodule.span ℝ (range w) := by
  induction r generalizing x with
  | zero =>
    constructor
    · exact (thinOrthogonal_span_rows w x).mpr (fun i=>Fin.elim0 i)
    · simp [thinResidual]
  | succ r IH =>
    let S := Submodule.span ℝ (range w)
    let T := Submodule.span ℝ (range (Fin.tail w))
    let u := thinResidual r (Fin.tail w) (w 0)
    let z := thinResidual r (Fin.tail w) x
    have hu := IH (Fin.tail w) (w 0)
    have hz := IH (Fin.tail w) x
    have hT : T≤S := Submodule.span_mono (by rintro y ⟨i,rfl⟩; exact ⟨i.succ,rfl⟩)
    have huS : u∈S := by
      have H := S.sub_mem (Submodule.subset_span (mem_range_self 0)) (hT hu.2)
      simpa [u] using H
    have huT : u∈Tᗮ := hu.1
    have hzT : z∈Tᗮ := hz.1
    let y := thinRemoveProjection u z
    have hyT : y∈Tᗮ := (Tᗮ).sub_mem hzT ((Tᗮ).smul_mem _ huT)
    have h0 : inner ℝ (w 0) y=0 := by
      have H := Submodule.inner_right_of_mem_orthogonal hu.2 hyT
      have H' := thinRemoveProjection_inner u z
      change inner ℝ u y=0 at H'
      have E : w 0=(w 0-u)+u := by abel
      rw [E,inner_add_left,H,H',zero_add]
    have hyS : y∈Sᗮ := by
      apply (thinOrthogonal_span_rows w y).mpr
      intro i
      refine Fin.cases h0 (fun j=>?_) i
      exact (thinOrthogonal_span_rows (Fin.tail w) y).mp hyT j
    have hRemoved : x-y∈S := by
      change x-(z-(inner ℝ u z/‖u‖^2)•u)∈S
      rw [sub_sub_eq_add_sub,add_comm,add_sub_assoc]
      exact S.add_mem (S.smul_mem _ huS) (hT hz.2)
    exact ⟨hyS,hRemoved⟩

lemma thinResidual_eq_zero_iff_span {m : ℕ} (r : ℕ) (w : Fin r→DVec m) (x : DVec m) :
    thinResidual r w x=0 ↔ x∈Submodule.span ℝ (range w) := by
  have H := thinResidual_characterization r w x
  constructor
  · intro h
    simpa [h] using H.2
  · intro h
    have hY := (Submodule.span ℝ (range w)).sub_mem h H.2
    have hY' : thinResidual r w x∈Submodule.span ℝ (range w) := by
      simpa only [sub_sub_cancel] using hY
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hY' H.1)

lemma thinRemoveProjection_equivariant {m n : ℕ} (L : DVec m→ₗᵢ[ℝ] DVec n) (u x : DVec m) :
    thinRemoveProjection (L u) (L x)=L (thinRemoveProjection u x) := by
  rw [thinRemoveProjection,thinRemoveProjection,L.inner_map_map,L.norm_map,map_sub,map_smul]

theorem thinResidual_equivariant {m n : ℕ} (L : DVec m→ₗᵢ[ℝ] DVec n)
    (r : ℕ) (w : Fin r→DVec m) (x : DVec m) :
    thinResidual r (fun i=>L (w i)) (L x)=L (thinResidual r w x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r IH =>
    simp only [thinResidual]
    change thinRemoveProjection (thinResidual r (fun i=>L (Fin.tail w i)) (L (w 0)))
      (thinResidual r (fun i=>L (Fin.tail w i)) (L x))=_
    rw [IH,IH,thinRemoveProjection_equivariant]

end
end R411
