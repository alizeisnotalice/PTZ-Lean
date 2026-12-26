import R157.DiskAnalyticRing
namespace R157
open Set Function Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

/-- Actual proof that the closed-disk analytic restriction ring is
a principal ideal domain. Choose a nonzero member of the ideal of least
actual finite zero-count (over analytic representatives, so no
well-defined-order-on-quotient premise is needed). Common-root
division makes a gcd d. It is in the original ideal by the proven
analytic Bezout relation. Minimality forces the residual of the
minimizing element to have no zeros, hence a true analytic inverse. -/
theorem actual_diskAnalytic_principal (I:Ideal DiskAnalyticRing):I.IsPrincipal:=by
  classical
  by_cases hI:I=⊥
  · subst I
    exact ⟨0,by simp⟩
  have hNZ:∃x∈I,x≠0:=by
    by_contra! H
    apply hI
    apply le_antisymm _ bot_le
    intro x hx
    simpa [Ideal.mem_bot] using H x hx
  let Test:ℕ→Prop:=fun N=>
    ∃(f:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f ClosedHardyDisk),
      diskLift f hf∈I ∧ diskLift f hf≠0 ∧ (compactZeroCount ClosedHardyDisk f).toNat=N
  have hTest:∃N,Test N:=by
    obtain ⟨x,hx,hx0⟩:=hNZ
    obtain ⟨f,hf,hRep⟩:=x.property
    have hL:diskLift f hf=x:=diskAnalytic_ext hRep
    refine ⟨_,f,hf,?_ ,?_ ,rfl⟩
    · rwa [hL]
    · rwa [hL]
  obtain ⟨f,hf,hfI,hf0,hCount⟩:=Nat.find_spec hTest
  refine ⟨diskLift f hf,le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfI))⟩
  intro x hx
  obtain ⟨g,hg,hRep⟩:=x.property
  have hgL:diskLift g hg=x:=diskAnalytic_ext hRep
  have hgI:diskLift g hg∈I:=by rwa [hgL]
  have hfOrd:=diskLift_order_finite f hf hf0
  obtain ⟨d,u,v,hd,hu,hv,hDO,hUO,hFu,hGv,hNo⟩:=
    actual_compact_analytic_pair_gcd ClosedHardyDisk (isCompact_closedBall _ _) f g hf hg hfOrd
  obtain ⟨a,b,ha,hb,hAB⟩:=actual_compact_analytic_bezout_pair ClosedHardyDisk
    (isCompact_closedBall _ _) u v hu hv hUO hNo
  have hDL:diskLift d hd=diskLift a ha*diskLift f hf+diskLift b hb*diskLift g hg:=by
    apply diskAnalytic_ext
    intro z
    simp only [map_mul,map_add,diskLift_eval,hFu,hGv]
    calc
      d z=d z*(a z*u z+b z*v z):=by rw [hAB z z.property,mul_one]
      _=_:=by ring
  have hdI:diskLift d hd∈I:=by
    rw [hDL]
    exact I.add_mem (I.mul_mem_left _ hfI) (I.mul_mem_left _ hgI)
  have hd0:diskLift d hd≠0:=by
    intro h0
    apply hf0
    apply (diskLift_eq_zero_iff f hf).2
    intro z hz
    rw [hFu,show d z=0 from (diskLift_eq_zero_iff d hd).1 h0 hz,zero_mul]
    rfl
  have hMin:Nat.find hTest≤(compactZeroCount ClosedHardyDisk d).toNat:=
    Nat.find_min' hTest ⟨d,hd,hdI,hd0,rfl⟩
  have hCount' : compactZeroCount ClosedHardyDisk f=
      compactZeroCount ClosedHardyDisk d+compactZeroCount ClosedHardyDisk u:=by
    conv_lhs=>rw [show f=(fun z=>d z*u z) from funext hFu]
    exact compactZeroCount_product (isCompact_closedBall _ _) hd hu hDO hUO
  have hu0:compactZeroCount ClosedHardyDisk u=0:=by
    have h0:=Int.toNat_of_nonneg (compactZeroCount_nonneg hf)
    have h1:=Int.toNat_of_nonneg (compactZeroCount_nonneg hd)
    have h2:=compactZeroCount_nonneg hu
    omega
  have hUn:=compact_zeroCount_no_zero (isCompact_closedBall _ _) u hu hUO hu0
  have hQ:AnalyticOnNhd ℂ (fun z=>v z*(u z)⁻¹) ClosedHardyDisk:=hv.mul (hu.inv hUn)
  let Q:=diskLift (fun z=>v z*(u z)⁻¹) hQ
  have hDiv:x=diskLift f hf*Q:=by
    rw [←hgL]
    apply diskAnalytic_ext
    intro z
    rw [map_mul,diskLift_eval]
    change g z=f z*(v z*(u z)⁻¹)
    rw [hGv,hFu]
    field_simp [hUn z z.property]
  exact Ideal.mem_span_singleton.mpr ⟨Q,hDiv⟩

instance diskAnalytic_pid:IsPrincipalIdealRing DiskAnalyticRing where
  principal:=actual_diskAnalytic_principal
end
end R157
