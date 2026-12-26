import R339.CSWZSlabletPhysicalRecovery
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Coarse parent labels commute with the exact slablet lattice
translation and dilation, even when some coefficients are negative. -/
lemma slabletShift_parent {d j n h:ℕ}(hn:n ≤ j)(hh:h ≤ j-n)(g u:Lattice d):
    directionParent (j-n) h (slabletGridShift j n g u)=
      slabletGridShift (n+h) n (directionParent j (n+h) g) u:=by
  unfold directionParent
  rw [gridCenter_slabletShift hn,←show n+h-n=h by omega,gridIndex_slabletShift (show n ≤ n+h by omega)]
  simp

lemma slabletShift_parent_strict {d j n:ℕ}(hn:n ≤ j)(g:Lattice d):
    StrictGridDirection (j-n) (slabletGridShift j n g (directionParent j n g)):=by
  intro i
  -- A normalized fine slope lies in the half-open unit cube.
  have hG:gridCenter (dyScale (j-n)) (slabletGridShift j n g (directionParent j n g)) i=
      (dyScale n)⁻¹*(gridCenter (dyScale j) g i-gridCenter (dyScale n) (directionParent j n g) i):=
    congrFun (gridCenter_slabletShift hn g (directionParent j n g)) i
  have hp:gridCenter (dyScale j) g∈gridCell (dyScale n) (directionParent j n g):=
    (gridCell_iff (dyScale_pos n) _ _).mpr rfl
  have hLo:0 ≤ gridCenter (dyScale j) g i-gridCenter (dyScale n) (directionParent j n g) i:=sub_nonneg.mpr (hp i).1
  have hHi:gridCenter (dyScale j) g i-gridCenter (dyScale n) (directionParent j n g) i < dyScale n:=by
    have H: gridCenter (dyScale j) g i < (((directionParent j n g i:ℤ):ℝ)+1)*dyScale n:=(hp i).2
    change gridCenter (dyScale j) g i-((directionParent j n g i:ℤ):ℝ)*dyScale n < dyScale n
    nlinarith only [H]
  rw [hG]
  exact ⟨mul_nonneg (inv_nonneg.mpr (dyScale_pos n).le) hLo,by
    have H:=mul_lt_mul_of_pos_left hHi (inv_pos.mpr (dyScale_pos n))
    rwa [inv_mul_cancel₀ (dyScale_pos n).ne'] at H⟩

/-- The affine-parent estimate needs only bounds on the tangential
coordinates (the normal/slablet coordinates need not be in [0,1]).
This is the exact geometric reason a fixed bounded anisotropic box
is permitted. -/
theorem affine_parent_near_right_unit {k m j n:ℕ}(hn:n ≤ j)(p:Param (k+m))
    (hp:∀i:Fin m,0 ≤ p (Fin.natAdd k i)∧p (Fin.natAdd k i) ≤ 1)
    (g:Lattice (k*m))(hg:StrictGridDirection j g):
    affineCodeParent j n (affinePairCode j p g)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n (snap (dyScale n) p) (directionParent j n g)):=by
  let θ:=gridCenter (dyScale j) g
  let φ:=gridCenter (dyScale n) (directionParent j n g)
  let q:=snap (dyScale n) p
  have hΔ:=dyScale_pos n
  have hθ:dist θ φ ≤ dyScale n:=snap_dist hΔ θ
  have hpq:dist p q ≤ dyScale n:=snap_dist hΔ p
  have hφ:φ∈unitCube (k*m):=strictGridDirection_unit (strictGridDirection_parent g hg)
  have H1:dist (coordinateProjection θ p) (coordinateProjection φ p) ≤ (m:ℝ)*dist θ φ:=by
    rw [projection_parts,projection_parts,dist_add_left]
    have H:normalL1 (rightCoord p:Param m) ≤ (m:ℝ):=by
      unfold normalL1 rightCoord
      calc
        _ ≤ ∑_i:Fin m,(1:ℝ):=Finset.sum_le_sum fun i _=>abs_le.mpr ⟨by linarith only [(hp i).1],(hp i).2⟩
        _=_:=by simp
    exact (slopeApply_dist θ φ (rightCoord p)).trans (mul_le_mul_of_nonneg_right H dist_nonneg)
  have H2:=coordinateProjection_dist_input hφ p q
  have hD:dist (coordinateProjection θ p) (coordinateProjection φ q) ≤ ((2*m+1:ℕ):ℝ)*dyScale n:=by
    have H:=dist_triangle (coordinateProjection θ p) (coordinateProjection φ p) (coordinateProjection φ q)
    have H1':=H1.trans (mul_le_mul_of_nonneg_left hθ (by positivity))
    have H2':=H2.trans (mul_le_mul_of_nonneg_left hpq (by positivity))
    push_cast
    linarith only [H,H1',H2']
  have hCode:=gridIndex_near hΔ _ _ (2*m+1) hD
  unfold affineCoarseNeighbors
  refine Finset.mem_image.mpr ⟨gridIndex (dyScale n) (coordinateProjection θ p),gridNeighbors_mem ?_,?_⟩
  · intro a
    exact_mod_cast hCode a
  · exact Prod.ext rfl (directionParent_gridIndex_exact hn _).symm

/-- Genuine positive normalized affine code for the original
incidence after anisotropic rescaling, before snapping its point. -/
def slabletFineAffine {k m:ℕ}(j n:ℕ)(z:Param (k+m)×Lattice (k*m)):AffineGridCode k m:=
  let F:=coarseAffineForPair j n z
  affinePairCode (j-n) (slabletLocalPoint j n z) (slabletGridShift j n z.2 F.1)

theorem slabletFineAffine_parent_exact {k m j n h:ℕ}(hn:n ≤ j)(hh:h ≤ j-n)(z:Param (k+m)×Lattice (k*m)):
    let F:=coarseAffineForPair j n z
    let Z:=affineCodeParent j (n+h) (affinePairCode j z.1 z.2)
    affineCodeParent (j-n) h (slabletFineAffine j n z)=
      (slabletGridShift (n+h) n Z.1 F.1,slabletGridShift (n+h) n Z.2 F.2):=by
  unfold slabletFineAffine slabletLocalPoint
  rw [slablet_affine_code_exact hn]
  unfold affineCodeParent
  exact Prod.ext (slabletShift_parent hn hh _ _) (slabletShift_parent hn hh _ _)

/-- An actual slablet cell and its normalized direction cell
determine the corresponding original fine affine ancestor up to
fixed dimensional multiplicity. Equivalently, the local affine
grid family lies in bounded slope-preserving neighborhoods of
the true original affine-cell images. -/
theorem slablet_parent_near {k m j n h:ℕ}(hn:n ≤ j)(hh:h ≤ j-n)
    (z:Param (k+m)×Lattice (k*m))(hp:z.1∈unitCube (k+m)):
    let F:=coarseAffineForPair j n z
    let X:=snap (dyScale h) (slabletLocalPoint j n z)
    let g:=directionParent (j-n) h (slabletGridShift j n z.2 F.1)
    affineCodeParent (j-n) h (slabletFineAffine j n z)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode h X g):=by
  let F:=coarseAffineForPair j n z
  let g:=slabletGridShift j n z.2 F.1
  have hg:StrictGridDirection (j-n) g:=slabletShift_parent_strict hn z.2
  have hp':∀i:Fin m,0 ≤ slabletLocalPoint j n z (Fin.natAdd k i)∧
      slabletLocalPoint j n z (Fin.natAdd k i) ≤ 1:=by
    intro i
    unfold slabletLocalPoint
    simpa only [slabletMap_right] using hp (Fin.natAdd k i)
  exact affine_parent_near_right_unit hh (slabletLocalPoint j n z) hp' g hg
end
end R339.CSWZ
