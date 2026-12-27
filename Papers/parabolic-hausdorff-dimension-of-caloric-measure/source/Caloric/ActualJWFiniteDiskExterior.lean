import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening

/-! Exact topology of a finite family of separated closed planar
disks. A genuine annulus is connected by its radial product chart;
removing a compact closed disk in an open preconnected set preserves
preconnectedness using an outer annular collar. No assumption on
the connectedness of the target disk exterior. Source draft. -/
noncomputable section
open scoped Topology Classical
namespace Caloric.Actual
open Set Metric Complex
set_option maxHeartbeats 1800000

theorem jw_annulus_preconnected (c:ℂ){r R:ℝ}(hr:0≤r):
    IsPreconnected (ball c R \ closedBall c r):=by
  let S := sphere (0:ℂ) 1 ×ˢ Ioo r R
  let f(p:ℂ×ℝ):ℂ:= c + p.2 • p.1
  have hS:IsPreconnected S:=(isPreconnected_sphere
    (by rw [Complex.rank_real_complex];norm_num : 1<Module.rank ℝ ℂ) (0:ℂ) 1).prod isPreconnected_Ioo
  have hf:Continuous f:=by unfold f;fun_prop
  have hImage:f '' S=ball c R \ closedBall c r:=by
    ext z
    constructor
    · rintro ⟨⟨u,t⟩,hp,rfl⟩
      have hu:‖u‖=1:=by simpa [mem_sphere,dist_zero_right] using hp.1
      have ht:0<t:=hr.trans_lt hp.2.1
      have hDist:dist (c+t • u) c=t:=by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hu,mul_one]
      change c+t • u∈ball c R \ closedBall c r
      refine ⟨mem_ball.mpr (hDist.trans_lt hp.2.2),?_⟩
      intro h
      have hD:dist (c+t • u) c≤r:=mem_closedBall.mp h
      rw [hDist] at hD
      exact (not_le_of_gt hp.2.1) hD
    · intro hz
      let d:=‖z-c‖
      have hdr:r<d:=by
        by_contra! h
        apply hz.2
        exact mem_closedBall.mpr (by simpa [d,dist_eq_norm] using h)
      have hdR:d<R:=by simpa [d,dist_eq_norm] using mem_ball.mp hz.1
      have hd:0<d:=hr.trans_lt hdr
      let u:ℂ:=d⁻¹ • (z-c)
      have hU:‖u‖=1:=by
        change ‖d⁻¹ • (z-c)‖=1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),show ‖z-c‖=d from rfl,inv_mul_cancel₀ hd.ne']
      have hEq:d • u=z-c:=by
        change d • (d⁻¹ • (z-c))=z-c
        rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      refine ⟨(u,d),⟨mem_sphere.mpr (by simpa [dist_zero_right] using hU),hdr,hdR⟩,?_⟩
      change c+d • u=z
      rw [hEq]
      abel
  rw [←hImage]
  exact hS.image f hf.continuousOn

/-- Every compact closed disk contained in an open U has a strictly
larger open-ball collar in U, by compactness and the explicit radial
nearest point on the disk. -/
theorem jw_closedDisk_outer_collar {U:Set ℂ}(hU:IsOpen U)(c:ℂ)
    {r:ℝ}(hr:0≤r)(hSub:closedBall c r⊆U):
    ∃R>r,ball c R⊆U:=by
  obtain ⟨δ,hδ,hδU⟩:=(isCompact_closedBall c r).exists_thickening_subset_open hU hSub
  refine ⟨r+δ,by linarith,?_⟩
  intro z hz
  apply hδU
  rw [Metric.mem_thickening_iff]
  let d:=‖z-c‖
  have hZd:d<r+δ:=by simpa [d,dist_eq_norm] using mem_ball.mp hz
  by_cases hz0:d≤r
  · exact ⟨z,mem_closedBall.mpr (by simpa [d,dist_eq_norm] using hz0),by simpa using hδ⟩
  · have hrd:r<d:=lt_of_not_ge hz0
    have hd:0<d:=hr.trans_lt hrd
    let w:=c+(r/d) • (z-c)
    have hw:w∈closedBall c r:=by
      rw [mem_closedBall,dist_eq_norm]
      change ‖c+(r/d) • (z-c)-c‖≤r
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr hd.le),
        show ‖z-c‖=d from rfl,div_mul_cancel₀ r hd.ne']
    have hId:z-w=(1-r/d) • (z-c):=by
      change z-(c+(r/d) • (z-c))=(1-r/d) • (z-c)
      rw [sub_smul,one_smul]
      abel
    have hRat:0≤1-r/d:=by
      have hh:r/d≤1:=(div_le_one hd).mpr hrd.le
      linarith
    have hDist:dist z w=d-r:=by
      rw [dist_eq_norm,hId,norm_smul,Real.norm_eq_abs,abs_of_nonneg hRat,
        show ‖z-c‖=d from rfl,sub_mul,one_mul,div_mul_cancel₀ r hd.ne']
    exact ⟨w,hw,by rw [hDist];linarith⟩

/-- Removing a closed round disk from a preconnected open planar
set preserves preconnectedness provided the disk lies inside the
set. Proof by any open separation of the punctured set: its
preconnected annular collar belongs wholly to one side, then
restoring the outer ball to that side gives a separation of U. -/
theorem jw_preconnected_remove_closedDisk {U:Set ℂ}(hU:IsOpen U)
    (hConn:IsPreconnected U)(c:ℂ){r:ℝ}(hr:0≤r)(hSub:closedBall c r⊆U):
    IsPreconnected (U\closedBall c r):=by
  obtain ⟨R,hR,hRU⟩:=jw_closedDisk_outer_collar hU c hr hSub
  let A:=ball c R \ closedBall c r
  have hAConn:IsPreconnected A:=jw_annulus_preconnected c hr
  let P:=U\closedBall c r
  have hP:IsOpen P:=hU.sdiff isClosed_closedBall
  have hAP:A⊆P:=fun z hz=>⟨hRU hz.1,hz.2⟩
  change IsPreconnected P
  intro O₁ O₂ h₁ h₂ hCover hLeft hRight
  by_contra hNo
  have hNoPair:∀z∈P,z∈O₁→z∉O₂:=by
    intro z hz hL hR
    exact hNo ⟨z,hz,hL,hR⟩
  have hAnn: A⊆O₁∨A⊆O₂:=by
    by_cases hL:(A∩O₁).Nonempty
    · left
      intro z hz
      rcases hCover (hAP hz) with h|h
      · exact h
      · have hN:=hAConn O₁ O₂ h₁ h₂ (hAP.trans hCover) hL ⟨z,hz,h⟩
        obtain ⟨w,hw,h1,h2⟩:=hN
        exact False.elim (hNoPair w (hAP hw) h1 h2)
    · right
      intro z hz
      rcases hCover (hAP hz) with h|h
      · exact False.elim (hL ⟨z,hz,h⟩)
      · exact h
  rcases hAnn with hAL|hAR
  · let L:=(P∩O₁)∪ball c R
    let R':=P∩O₂
    have hL:IsOpen L:=(hP.inter h₁).union isOpen_ball
    have hR':IsOpen R':=hP.inter h₂
    have hC:U⊆L∪R':=by
      intro z hz
      by_cases hB:z∈closedBall c r
      · exact Or.inl (Or.inr (mem_ball.mpr ((mem_closedBall.mp hB).trans_lt hR)))
      · rcases hCover (show z∈P from ⟨hz,hB⟩) with h|h
        · exact Or.inl (Or.inl ⟨⟨hz,hB⟩,h⟩)
        · exact Or.inr ⟨⟨hz,hB⟩,h⟩
    obtain ⟨x,hx,hx1⟩:=hLeft
    obtain ⟨y,hy,hy2⟩:=hRight
    obtain ⟨z,hz,hzL,hzR⟩:=hConn L R' hL hR' hC
      ⟨x,hx.1,Or.inl ⟨hx,hx1⟩⟩ ⟨y,hy.1,hy,hy2⟩
    rcases hzL with h|h
    · exact hNoPair z hzR.1 h.2 hzR.2
    · exact hNoPair z hzR.1 (hAL ⟨h,hzR.1.2⟩) hzR.2
  · let L:=P∩O₁
    let R':=(P∩O₂)∪ball c R
    have hL:IsOpen L:=hP.inter h₁
    have hR':IsOpen R':=(hP.inter h₂).union isOpen_ball
    have hC:U⊆L∪R':=by
      intro z hz
      by_cases hB:z∈closedBall c r
      · exact Or.inr (Or.inr (mem_ball.mpr ((mem_closedBall.mp hB).trans_lt hR)))
      · rcases hCover (show z∈P from ⟨hz,hB⟩) with h|h
        · exact Or.inl ⟨⟨hz,hB⟩,h⟩
        · exact Or.inr (Or.inl ⟨⟨hz,hB⟩,h⟩)
    obtain ⟨x,hx,hx1⟩:=hLeft
    obtain ⟨y,hy,hy2⟩:=hRight
    obtain ⟨z,hz,hzL,hzR⟩:=hConn L R' hL hR' hC
      ⟨x,hx.1,hx,hx1⟩ ⟨y,hy.1,Or.inl ⟨hy,hy2⟩⟩
    rcases hzR with h|h
    · exact hNoPair z hzL.1 hzL.2 h.2
    · exact hNoPair z hzL.1 hzL.2 (hAR ⟨h,hzL.1.2⟩)

/-- Finite union of disjoint actual closed planar disks, including
radius zero, has preconnected open exterior. Positivity of a
nonzero harmonic Green function follows on this actual exterior. -/
theorem jw_finite_closedDisk_exterior_preconnected {ι:Type*}
    (I:Finset ι)(c:ι→ℂ)(r:ι→ℝ)(hr:∀i∈I,0≤r i)
    (hDisj:∀i∈I,∀j∈I,i≠j→Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))):
    IsPreconnected ((⋃i∈I,closedBall (c i) (r i))ᶜ):=by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (isPreconnected_univ : IsPreconnected (univ:Set ℂ))
  | @insert i I hi ih =>
    let K:=⋃j∈I,closedBall (c j) (r j)
    have hK:IsClosed K:=isClosed_biUnion_finset fun j _=>isClosed_closedBall
    have hPC:IsPreconnected Kᶜ:=ih (fun j hj=>hr j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk hjk=>hDisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
    have hSub:closedBall (c i) (r i)⊆Kᶜ:=by
      intro z hz h
      obtain ⟨j,hj⟩:=mem_iUnion.mp h
      obtain ⟨hjI,hjz⟩:=mem_iUnion.mp hj
      have hne:i≠j:=fun he=>hi (he.symm ▸ hjI)
      exact Set.disjoint_left.mp (hDisj i (Finset.mem_insert_self i I) j
        (Finset.mem_insert_of_mem hjI) hne) hz hjz
    have h:=jw_preconnected_remove_closedDisk hK.isOpen_compl hPC (c i)
      (hr i (Finset.mem_insert_self i I)) hSub
    have hEq:(⋃j∈insert i I,closedBall (c j) (r j))ᶜ=Kᶜ\closedBall (c i) (r i):=by
      ext z
      simp [K,not_or,and_comm]
    rw [hEq]
    exact h

theorem jw_closedDisk_family_exterior_preconnected {ι:Type*}[Fintype ι]
    (c:ι→ℂ)(r:ι→ℝ)(hr:∀i,0≤r i)
    (hDisj:Pairwise (fun i j=>Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))):
    IsPreconnected ((⋃i,closedBall (c i) (r i))ᶜ):=by
  simpa using jw_finite_closedDisk_exterior_preconnected Finset.univ c r
    (fun i _=>hr i) (fun i _ j _ h=>hDisj h)

#print axioms jw_annulus_preconnected
#print axioms jw_closedDisk_outer_collar
#print axioms jw_preconnected_remove_closedDisk
#print axioms jw_finite_closedDisk_exterior_preconnected
#print axioms jw_closedDisk_family_exterior_preconnected
end Caloric.Actual
