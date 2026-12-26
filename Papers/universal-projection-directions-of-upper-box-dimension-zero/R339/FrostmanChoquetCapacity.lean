import R339.FrostmanOpenCapacity
import R339.ActualHighMassDim
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def realCapacity {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):ℝ:=(capacity q E).toReal
lemma realCapacity_nonneg {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):0≤realCapacity q E:=ENNReal.toReal_nonneg
lemma realCapacity_mono {D:ℕ}(q:ℝ≥0∞){E F:Set (Paths D)}(h:E⊆F):
    realCapacity q E≤realCapacity q F:=ENNReal.toReal_mono (capacity_finite q F) (capacity_mono q h)
lemma realCapacity_submodular {D:ℕ}(q:ℝ≥0∞)(E F:Set (Paths D)):
    realCapacity q (E∪F)+realCapacity q (E∩F)≤realCapacity q E+realCapacity q F:=by
  unfold realCapacity
  rw [←ENNReal.toReal_add (capacity_finite q _) (capacity_finite q _),
    ←ENNReal.toReal_add (capacity_finite q _) (capacity_finite q _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨capacity_finite q _,capacity_finite q _⟩)
    (capacity_strong_subadditive q E F)
lemma realCapacity_outer_approx {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)){δ:ℝ}(hδ:0<δ):
    ∃U:Set (Paths D),IsOpen U∧E⊆U∧realCapacity q U<realCapacity q E+δ:=by
  have hCap:capacity q E<capacity q E+ENNReal.ofReal δ:=
    ENNReal.lt_add_right (capacity_finite q E) (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨U,hOpen,hSub,hU⟩:=capacity_outer_approx q hCap
  have H:=ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨capacity_finite q _,ENNReal.ofReal_ne_top⟩) hU
  rw [ENNReal.toReal_add (capacity_finite q _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le] at H
  exact ⟨U,hOpen,hSub,H⟩

def cumulativeUnion {X:Type*}(U:ℕ→Set X):ℕ→Set X
  | 0 =>U 0
  | n+1 =>cumulativeUnion U n∪U (n+1)
lemma cumulativeUnion_mono {X:Type*}(U:ℕ→Set X):Monotone (cumulativeUnion U):=
  monotone_nat_of_le_succ (fun n=>subset_union_left)
lemma cumulativeUnion_contains {X:Type*}(U:ℕ→Set X)(n:ℕ):U n⊆cumulativeUnion U n:=by
  cases n
  · exact le_rfl
  · exact subset_union_right
lemma cumulativeUnion_open {X:Type*}[TopologicalSpace X](U:ℕ→Set X)(h:∀n,IsOpen (U n)):∀n,IsOpen (cumulativeUnion U n)
  | 0 =>h 0
  | n+1 =>(cumulativeUnion_open U h n).union (h (n+1))

lemma dyadicError_sum (a:ℝ)(ha:0≤a)(n:ℕ):
    ∑j∈Finset.range (n+1),a*dyScale (j+1)≤a:=by
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ?_ ha).trans_eq (mul_one _)
  have H:Summable (fun j:ℕ=>dyScale (j+1)):=by
    simp only [dyScale,pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)).mul_right _
  refine (H.sum_le_tsum _ (fun j _=>(dyScale_pos _).le)).trans_eq ?_
  simp only [dyScale,pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)]
  norm_num

/-- Increasing continuity for *all* sets, by actual strong
subadditivity and outer open approximations, and the compact cutset
proof for increasing opens. -/
theorem capacity_increasing {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)
    (E:ℕ→Set (Paths D))(hE:Monotone E):
    capacity q (⋃n,E n)=⨆n,capacity q (E n):=by
  refine le_antisymm ?_ (iSup_le fun n=>capacity_mono q (subset_iUnion _ n))
  apply ENNReal.le_of_forall_pos_le_add
  intro r hr hTop
  let e:ℕ→ℝ:=fun n=>(r:ℝ)*dyScale (n+1)
  have he:∀n,0<e n:=fun n=>mul_pos (by exact_mod_cast hr) (dyScale_pos _)
  choose U hOpen hSub hCost using fun n=>realCapacity_outer_approx q (E n) (he n)
  let V:=cumulativeUnion U
  have hVopen:∀n,IsOpen (V n):=cumulativeUnion_open U hOpen
  have hVmono:Monotone V:=cumulativeUnion_mono U
  have hEV:∀n,E n⊆V n:=fun n=>(hSub n).trans (cumulativeUnion_contains U n)
  have hBound:∀n,realCapacity q (V n)≤realCapacity q (E n)+∑j∈Finset.range (n+1),e j:=by
    intro n
    induction n with
    | zero =>
      change realCapacity q (U 0)≤_
      simpa using (hCost 0).le
    | succ n ih =>
      have H:=realCapacity_submodular q (V n) (U (n+1))
      have H1:E n⊆V n∩U (n+1):=subset_inter (hEV n) ((hE (Nat.le_succ n)).trans (hSub (n+1)))
      have H2:=realCapacity_mono q H1
      change realCapacity q (V (n+1))+realCapacity q (V n∩U (n+1))≤_ at H
      rw [Finset.sum_range_succ]
      linarith [H, H2, ih, hCost (n+1)]
  have hCapSup:(⨆n,capacity q (E n))≠⊤:=ne_top_of_le_ne_top (by norm_num) (iSup_le fun n=>capacity_le_one q (E n))
  have hCapBound:∀n,capacity q (V n)≤(⨆j,capacity q (E j))+(r:ℝ≥0∞):=by
    intro n
    apply (ENNReal.toReal_le_toReal (capacity_finite q _) (ENNReal.add_ne_top.mpr ⟨hCapSup,ENNReal.coe_ne_top⟩)).mp
    rw [ENNReal.toReal_add hCapSup ENNReal.coe_ne_top,ENNReal.coe_toReal]
    have H1:=ENNReal.toReal_mono hCapSup (le_iSup (fun j=>capacity q (E j)) n)
    have H2:=dyadicError_sum (r:ℝ) r.coe_nonneg n
    exact (hBound n).trans (add_le_add H1 H2)
  have hUnion:(⋃n,E n)⊆⋃n,V n:=iUnion_mono hEV
  -- apply increasing-open bound directly on the right side
  exact (capacity_mono q hUnion).trans (by rw [capacity_open_increasing hq V hVmono hVopen];exact iSup_le hCapBound)

/-- Decreasing continuity on compacta follows from actual compact
intersection and the outer open approximation. -/
theorem capacity_decreasing_compacts {D:ℕ}(q:ℝ≥0∞)
    (K:ℕ→Set (Paths D))(hK:Antitone K)(hComp:∀n,IsCompact (K n)):
    capacity q (⋂n,K n)=⨅n,capacity q (K n):=by
  refine le_antisymm (le_iInf fun n=>capacity_mono q (iInter_subset _ n)) ?_
  apply le_of_not_gt
  intro h
  obtain ⟨U,hOpen,hSub,hCap⟩:=capacity_outer_approx q h
  have hExt:∃n:ℕ,K n⊆U:=by
    by_contra! hAll
    let F:ℕ→Set (Paths D):=fun n=>K n∩Uᶜ
    have hNon:∀n,(F n).Nonempty:=fun n=>by
      have H:=Set.not_subset.mp (hAll n)
      exact ⟨H.choose,H.choose_spec.1,H.choose_spec.2⟩
    have hFc:∀n,IsCompact (F n):=fun n=>(hComp n).inter_right hOpen.isClosed_compl
    have hClosed:∀n,IsClosed (F n):=fun n=>(hFc n).isClosed
    have hAnti:Antitone F:=fun i j h=>inter_subset_inter_left _ (hK h)
    obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n=>hAnti (Nat.le_succ n)) hNon (hFc 0) hClosed
    have hxK:x∈⋂n,K n:=mem_iInter.mpr fun n=>(mem_iInter.mp hx n).1
    exact (mem_iInter.mp hx 0).2 (hSub hxK)
  obtain ⟨n,hn⟩:=hExt
  exact hCap.not_le ((iInf_le (fun n=>capacity q (K n)) n).trans (capacity_mono q hn))
end
end R339.Frostman
