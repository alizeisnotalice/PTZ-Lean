import R339.CSWZUniformZoom
import R339.CSWZActualBranchProfile
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma uniformZoom_grid_half {d B n i l:ℕ}{U:Finset (Param d)}(h:i+l ≤ n)(q:Param d):
    GridPoints (baseScale B l) (uniformZoomLevel B i l U q)∧
    (∀p∈uniformZoomLevel B i l U q,∀a,0 ≤ p a∧p a < 1):=by
  have hle:B*i ≤ B*(i+l):=Nat.mul_le_mul_left _ (by omega)
  have he:B*(i+l)-B*i=B*l:=by rw [Nat.mul_add,Nat.add_sub_cancel_left]
  have hG:GridPoints (dyScale (B*(i+l))) (descendants B i (i+l) U q):=
    gridPoint_subset (cubeParent_grid B (i+l) U) (Finset.filter_subset _ _)
  have H:=zoomPoints_grid hle (descendants B i (i+l) U q) hG q
    (fun p hp=>(Finset.mem_filter.mp hp).2)
  rw [he] at H
  refine ⟨H,?_⟩
  intro p hp a
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  have hq:snap (dyScale (B*i)) x=q:=(Finset.mem_filter.mp hx).2
  have hδ:=dyScale_pos (B*i)
  have hCell:x∈gridCell (dyScale (B*i)) (gridIndex (dyScale (B*i)) x):=
    (gridCell_iff hδ _ _).mpr rfl
  have hQ:q a=(gridIndex (dyScale (B*i)) x a:ℝ)*dyScale (B*i):=congrFun hq.symm a
  change 0 ≤ (dyScale (B*i))⁻¹*(x a-q a)∧(dyScale (B*i))⁻¹*(x a-q a) < 1
  have hLo:0 ≤ x a-q a:=by rw [hQ];exact sub_nonneg.mpr (hCell a).1
  have hHi:x a-q a < dyScale (B*i):=by rw [hQ];nlinarith only [(hCell a).2]
  exact ⟨mul_nonneg (inv_nonneg.mpr hδ.le) hLo,by
    have HH:=mul_lt_mul_of_pos_left hHi (inv_pos.mpr hδ)
    rwa [inv_mul_cancel₀ hδ.ne'] at HH⟩

/-- Every normalized actual uniform descendant configuration has
exactly the translated original logarithmic profile. -/
theorem uniformZoom_branchLog {d B n i l:ℕ}{U:Finset (Param d)}
    (hB:0 < B)(hUg:GridPoints (baseScale B n) U)(hU:CubeUniform B n U)
    (hil:i+l ≤ n){q:Param d}(hq:q∈cubeParent B i U):
    ∀h ≤ l,cubeBranchLog B (uniformZoomLevel B i l U q) h=
      cubeBranchLog B U (i+h)-cubeBranchLog B U i:=by
  intro h hh
  have hi:i ≤ n:=by omega
  have hhi:h ≤ n-i:=by omega
  have H:=(uniformZoom_actual hUg hU hi hq h hhi).2
  have hUn:=cubeUniform_nonempty hU
  have hn:0 < ((cubeParent B (i+h) U).card:ℝ):=by exact_mod_cast parentCard_pos U hUn (n:=i+h)
  have hm:0 < ((cubeParent B i U).card:ℝ):=by exact_mod_cast parentCard_pos U hUn (n:=i)
  unfold cubeBranchLog
  rw [uniformZoom_coarse hh,H,Real.log_div hn.ne' hm.ne']
  ring

end
end R339.CSWZ
