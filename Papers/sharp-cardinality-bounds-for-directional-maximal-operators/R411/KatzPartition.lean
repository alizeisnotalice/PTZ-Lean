import R411.KatzLineBase
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

/-- Exact balanced partition of any finite REAL slope set by a true scalar
threshold. Cardinal budget two^J is retained on each side. -/
lemma katzSplit_real_finset (S : Finset ℝ) (k : ℕ) (hk : 0<k)
    (hlo : k<S.card) (hhi : S.card≤2*k) :
    ∃ b : ℝ,b∈S ∧ (S.filter fun t=>t≤b).card≤k ∧ (S.filter fun t=>b<t).card≤k := by
  let e := S.orderIsoOfFin (rfl : S.card=S.card)
  let i : Fin S.card := ⟨k-1,by omega⟩
  let b := (e i).val
  refine ⟨b,(e i).property,?_⟩
  let A := S.filter fun t=>t≤b
  let B := S.filter fun t=>b<t
  have hA (x : A) : (e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩).val<k := by
    have h := (Finset.mem_filter.mp x.property).2
    have hh : (⟨x.val,(Finset.mem_filter.mp x.property).1⟩:S)≤e i := h
    have HH := e.symm.monotone hh
    rw [e.symm_apply_apply] at HH
    change (e.symm _).val≤k-1 at HH
    omega
  have hB (x : B) : k≤(e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩).val := by
    have h := (Finset.mem_filter.mp x.property).2
    have hh : e i<(⟨x.val,(Finset.mem_filter.mp x.property).1⟩:S) := h
    have HH := e.symm.strictMono hh
    rw [e.symm_apply_apply] at HH
    change k-1 < (e.symm _).val at HH
    omega
  let f (x : A) : Fin k := ⟨_,hA x⟩
  let g (x : B) : Fin k := ⟨(e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩).val-k,by have := hB x; have := (e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩).isLt; omega⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have H := congrArg Fin.val h
    have HE : e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩=e.symm ⟨y.val,(Finset.mem_filter.mp y.property).1⟩ := Fin.ext H
    exact congrArg (fun p : S=>p.val) (e.symm.injective HE)
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    have H := congrArg Fin.val h
    have HE : e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩=e.symm ⟨y.val,(Finset.mem_filter.mp y.property).1⟩ := Fin.ext (by
      have H1 := hB x
      have H2 := hB y
      change _-k=_-k at H
      omega)
    exact congrArg (fun p : S=>p.val) (e.symm.injective HE)
  exact ⟨by simpa using Fintype.card_le_of_injective f hf,by simpa using Fintype.card_le_of_injective g hg⟩

end
end R411
