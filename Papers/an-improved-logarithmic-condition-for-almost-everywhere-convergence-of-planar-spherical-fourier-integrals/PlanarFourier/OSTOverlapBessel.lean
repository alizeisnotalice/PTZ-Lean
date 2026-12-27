import PlanarFourier.OSTEnergyPacking
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical BigOperators
noncomputable section

/-- Actual entire l-overlap tree synthesis Bessel estimate. Different
scales have exactly disjoint enlarged spectral supports; at a common
scale the true Gram row is controlled by the summable integer kernel. -/
theorem actual_overlap_synthesis :
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀ S A:Finset (MultiTile ρ),separated S→
      A⊆S→∀ T:TreeTop,(∀ P∈A,lOverlaps P T)→∀ c:MultiTile ρ→ℂ,
        ‖∑ P∈A,c P•tileVector P‖^2≤C*(∑ P∈A,‖c P‖^2):=by
  obtain ⟨K,hK,hGram⟩:=exists_gram_decay
  let C:=1+K*(2*pSeriesConst 8)
  have hC:0<C:=by unfold C;have h:=pSeriesConst_nonneg 8;positivity
  refine ⟨C,hC,fun ρ S A hSep hA T hO c=>?_⟩
  let d (P Q:MultiTile ρ):ℝ:=‖c P‖*‖c Q‖*gram P Q
  have hsym (P Q:MultiTile ρ):d P Q=d Q P:=by unfold d;rw [gram_symm];ring
  have hsame:=same_scale_gram_bound A (fun P:MultiTile ρ=>P.time.len) (fun P=>‖c P‖) gram
    (K*(2*pSeriesConst 8)) (fun _=>norm_nonneg _) gram_nonneg gram_symm
    (fun P hP=>same_scale_packet_row S A hSep hA hK hGram hP)
  have hz:(∑ P∈A,∑ Q∈A.filter (fun Q=>Q.time.len<P.time.len),d P Q)=0:=by
    apply sum_eq_zero
    intro P hP
    apply sum_eq_zero
    intro Q hQ
    have hQ':Q∈A:=(mem_filter.mp hQ).1
    have hd:=overlapping_tree_diffscale_disjoint hSep (hA hP) (hA hQ') (hO P hP) (hO Q hQ') (mem_filter.mp hQ).2
    unfold d
    rw [gram_zero hd,mul_zero]
  calc
    _≤∑ P∈A,∑ Q∈A,d P Q:=finite_synthesis_gram A tileVector c
    _=(∑ P∈A,∑ Q∈A.filter (fun Q=>Q.time.len=P.time.len),d P Q)+
        2*(∑ P∈A,∑ Q∈A.filter (fun Q=>Q.time.len<P.time.len),d P Q):=
          gram_partition_by_scale A _ _ hsym
    _≤_:=by
      rw [hz,mul_zero,add_zero]
      refine hsame.trans (mul_le_mul_of_nonneg_right (show K*(2*pSeriesConst 8)≤C by unfold C;linarith) ?_)
      exact sum_nonneg (fun _ _=>sq_nonneg _)

theorem actual_overlap_bessel :
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀ S A:Finset (MultiTile ρ),separated S→
      A⊆S→∀ T:TreeTop,(∀ P∈A,lOverlaps P T)→∀ f:TimeL2,
        ∑ P∈A,‖packetCoefficient f P‖^2≤C*‖f‖^2:=by
  obtain ⟨C,hC,H⟩:=actual_overlap_synthesis
  refine ⟨C,hC,fun ρ S A hS hA T hO f=>?_⟩
  let s:=∑ P∈A,‖packetCoefficient f P‖^2
  let g:=∑ P∈A,packetCoefficient f P • tileVector P
  have hs:0≤s:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hg:‖g‖^2≤C*s:=H ρ S A hS hA T hO (packetCoefficient f)
  have hsg: s≤‖g‖*‖f‖:=by
    calc
      s=‖inner ℂ g f‖:=(synthesis_inner_coeff_sq A f).symm
      _≤_:=norm_inner_le_norm _ _
  have hs2:s^2≤C*s*‖f‖^2:=by
    have h:=pow_le_pow_left₀ hs hsg 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
  change s≤C*‖f‖^2
  by_cases h:s=0
  · rw [h];positivity
  · exact (le_of_mul_le_mul_left (by nlinarith only [hs2]) (lt_of_le_of_ne hs (Ne.symm h)))

end
end PlanarFourier.OST
