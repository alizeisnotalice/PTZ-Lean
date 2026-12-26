import R339.CSWZSlabletGeometry
import R339.CSWZSlabletDoubleCount
import R339.CSWZGridDirectionStrict
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma directionParent_gridIndex_exact {d j n:ℕ}(hn:n ≤ j)(x:Param d):
    directionParent j n (gridIndex (dyScale j) x)=gridIndex (dyScale n) x:=
  gridCenter_injective (dyScale_pos n) (snap_nested hn x)

lemma slabletLocalPoint_left_box {k m j n:ℕ}(hn:n ≤ j)
    (z:Param (k+m)×Lattice (k*m))(hP:z.1∈unitCube (k+m))(i:Fin k):
    |slabletLocalPoint j n z (Fin.castAdd m i)| ≤ (m:ℝ)+1:=by
  let F:=coarseAffineForPair j n z
  let θ:=gridCenter (dyScale j) z.2
  let φ:=gridCenter (dyScale n) F.1
  let b:=gridCenter (dyScale n) F.2
  have hφ:φ=snap (dyScale n) θ:=rfl
  have hb:b=snap (dyScale n) (coordinateProjection θ z.1):=by
    unfold b F coarseAffineForPair affineCodeParent affinePairCode
    dsimp only
    rw [directionParent_gridIndex_exact hn]
    rfl
  have hδ:=dyScale_pos n
  have hD:dist (coordinateProjection φ z.1) b ≤ ((m:ℝ)+1)*dyScale n:=by
    have H1:=projection_parameter_dist_unit φ θ z.1 hP
    have H2:dist φ θ ≤ dyScale n:=by rw [hφ,dist_comm];exact snap_dist hδ θ
    have H3:dist (coordinateProjection θ z.1) b ≤ dyScale n:=by rw [hb];exact snap_dist hδ _
    have H4:=dist_triangle (coordinateProjection φ z.1) (coordinateProjection θ z.1) b
    linarith only [H4,H1,H3,mul_le_mul_of_nonneg_left H2 (Nat.cast_nonneg (α:=ℝ) m)]
  change |slabletMap (dyScale n) φ b z.1 (Fin.castAdd m i)| ≤ _
  rw [slabletMap_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  have H:|coordinateProjection φ z.1 i-b i| ≤ ((m:ℝ)+1)*dyScale n:=
    (dist_le_pi_dist (coordinateProjection φ z.1) b i).trans hD
  calc
    _ ≤ (dyScale n)⁻¹*(((m:ℝ)+1)*dyScale n):=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hδ.le)
    _=_:=by field_simp [hδ.ne']

lemma slabletLocalPoint_right_half {k m j n:ℕ}
    (z:Param (k+m)×Lattice (k*m))(hP:∀i,0 ≤ z.1 i∧z.1 i < 1)(i:Fin m):
    0 ≤ slabletLocalPoint j n z (Fin.natAdd k i)∧slabletLocalPoint j n z (Fin.natAdd k i) < 1:=by
  unfold slabletLocalPoint
  simpa only [slabletMap_right] using hP (Fin.natAdd k i)

/-- Actual anisotropic inverse Lipschitz estimate. It has a
dimension-only constant, although the forward map has a large
normal magnification. This gives geometric recovery of physical
point cells from slablet cells even when the original points
occupy a nonrectangular subset. -/
theorem slabletMap_inverse_dist {k m:ℕ}{Δ:ℝ}(hΔ:0 < Δ)(hΔ1:Δ ≤ 1)
    (θ:Param (k*m))(hθ:θ∈unitCube (k*m))(b:Param k)(p q:Param (k+m)):
    dist p q ≤ ((m:ℝ)+1)*dist (slabletMap Δ θ b p) (slabletMap Δ θ b q):=by
  let u:=slabletMap Δ θ b p
  let v:=slabletMap Δ θ b q
  let R:=dist u v
  have hR:0 ≤ R:=dist_nonneg
  have hRight:∀i:Fin m,|p (Fin.natAdd k i)-q (Fin.natAdd k i)| ≤ R:=by
    intro i
    have H:=dist_le_pi_dist u v (Fin.natAdd k i)
    unfold u v at H
    rwa [slabletMap_right,slabletMap_right,Real.dist_eq] at H
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  refine Fin.addCases (fun a=>?_) (fun a=>?_ ) i
  · rw [Real.dist_eq]
    have HE:p (Fin.castAdd m a)-q (Fin.castAdd m a)=
        Δ*(u (Fin.castAdd m a)-v (Fin.castAdd m a))-
          ∑l:Fin m,paramEntry θ a l*(p (Fin.natAdd k l)-q (Fin.natAdd k l)):=by
      unfold u v
      rw [slabletMap_left,slabletMap_left]
      unfold coordinateProjection
      have H:(∑l:Fin m,paramEntry θ a l*(p (Fin.natAdd k l)-q (Fin.natAdd k l)))=
          (∑l:Fin m,paramEntry θ a l*p (Fin.natAdd k l))-(∑l:Fin m,paramEntry θ a l*q (Fin.natAdd k l)):=by
        rw [←Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun l _=>by ring)
      rw [H]
      field_simp [hΔ.ne']
      ring
    rw [HE]
    have hLeft:|u (Fin.castAdd m a)-v (Fin.castAdd m a)| ≤ R:=dist_le_pi_dist u v _
    have hSum:|∑l:Fin m,paramEntry θ a l*(p (Fin.natAdd k l)-q (Fin.natAdd k l))| ≤ (m:ℝ)*R:=by
      calc
        _ ≤ ∑l:Fin m,|paramEntry θ a l*(p (Fin.natAdd k l)-q (Fin.natAdd k l))|:=Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑_l:Fin m,R:=Finset.sum_le_sum fun l _=>by
          unfold paramEntry
          rw [abs_mul,abs_of_nonneg (hθ (finProdFinEquiv (a,l))).1]
          exact (mul_le_mul_of_nonneg_left (hRight l) (hθ _).1).trans (mul_le_of_le_one_left hR (hθ _).2)
        _=_:=by simp [nsmul_eq_mul]
    have H1:|Δ*(u (Fin.castAdd m a)-v (Fin.castAdd m a))| ≤ R:=by
      rw [abs_mul,abs_of_pos hΔ]
      exact (mul_le_mul_of_nonneg_left hLeft hΔ.le).trans (mul_le_of_le_one_left hR hΔ1)
    exact (abs_sub _ _).trans (by linarith only [hSum,H1])
  · rw [Real.dist_eq]
    exact (hRight a).trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hR])

/-- Actual geometric fiber recovery at a fixed coarse affine slab.
Every occupied local dyadic cell determines at most fixed many
physical point cells, uniformly in all resolutions. -/
theorem actual_slablet_physical_cell_count {k m j n h:ℕ}
    (T:Finset (Param (k+m)×Lattice (k*m)))(F:AffineGridCode k m)
    (hT:∀z∈T,coarseAffineForPair j n z=F)
    (hF:gridCenter (dyScale n) F.1∈unitCube (k*m)):
    let X:=fun z:Param (k+m)×Lattice (k*m)=>gridIndex (dyScale h) (slabletLocalPoint (k:=k) (m:=m) j n z)
    let Y:=fun z:Param (k+m)×Lattice (k*m)=>gridIndex (dyScale h) z.1
    (T.image Y).card ≤ (2*m+5)^(k+m)*(T.image X).card:=by
  let X:=fun z:Param (k+m)×Lattice (k*m)=>gridIndex (dyScale h) (slabletLocalPoint (k:=k) (m:=m) j n z)
  let Y:=fun z:Param (k+m)×Lattice (k*m)=>gridIndex (dyScale h) z.1
  have hBound:∀a∈T.image X,(actualFiberImage T X Y a).card ≤ (2*m+5)^(k+m):=by
    intro a ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
    have hSub:actualFiberImage T X Y (X z)⊆gridNeighbors (m+2:ℕ) (Y z):=by
      intro y hy
      obtain ⟨z',hz',hX,rfl⟩:=actualFiberImage_mem.mp hy
      have HD:dist (slabletLocalPoint j n z') (slabletLocalPoint j n z) ≤ dyScale h:=
        same_gridIndex_dist_sharp (dyScale_pos h) hX
      have HF:dist (slabletLocalPoint j n z') (slabletLocalPoint j n z)=
          dist (slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) z'.1)
            (slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) z.1):=by
        unfold slabletLocalPoint
        rw [hT z' hz',hT z hz]
      rw [HF] at HD
      have H:dist z'.1 z.1 ≤ ((m+1:ℕ):ℝ)*dyScale h:=
        (slabletMap_inverse_dist (dyScale_pos n) (dyScale_le_one n) _ hF _ _ _).trans
          (by push_cast;exact mul_le_mul_of_nonneg_left HD (by positivity))
      exact gridNeighbors_mem (fun i=>by exact_mod_cast gridIndex_near (dyScale_pos h) _ _ (m+1) H i)
    have H:=Finset.card_le_card hSub
    rw [gridNeighbors_card (by positivity)] at H
    have HE:(2*((m+2:ℕ):ℤ)+1).toNat=2*m+5:=by omega
    rwa [HE] at H
  have hSub:T.image Y⊆(T.image X).biUnion (actualFiberImage T X Y):=by
    intro b hb
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hb
    exact Finset.mem_biUnion.mpr ⟨X z,Finset.mem_image_of_mem _ hz,actualFiberImage_mem.mpr ⟨z,hz,rfl,rfl⟩⟩
  calc
    _ ≤ ((T.image X).biUnion (actualFiberImage T X Y)).card:=Finset.card_le_card hSub
    _ ≤ ∑a∈T.image X,(actualFiberImage T X Y a).card:=Finset.card_biUnion_le
    _ ≤ ∑_a∈T.image X,(2*m+5)^(k+m):=Finset.sum_le_sum hBound
    _=_:=by simp [mul_comm,X]
end
end R339.CSWZ
