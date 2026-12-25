import R411.MikhlinRescale
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2400000

def actualChartSwap {d : ℕ} (i : Fin (d+1)) : ActualLinearChange (d+1) :=
  (EuclideanSpace.equiv (Fin (d+1)) ℝ).trans
    (((LinearEquiv.piCongrLeft' ℝ (fun _ : Fin (d+1)=>ℝ) (Equiv.swap 0 i)).toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm)

lemma actualChartSwap_apply {d : ℕ} (i : Fin (d+1)) (v : DVec (d+1)) (j : Fin (d+1)) :
    actualChartSwap i v j=v (Equiv.swap 0 i j) := by
  change v ((Equiv.swap 0 i).symm j)=_
  rw [Equiv.symm_swap]

lemma actualChartSwap_inner {d : ℕ} (i : Fin (d+1)) (ξ v : DVec (d+1)) :
    inner ℝ (actualChartSwap i ξ) (actualChartSwap i v)=inner ℝ ξ v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,actualChartSwap_apply]
  exact Equiv.sum_comp (Equiv.swap 0 i) (fun j=>v j*ξ j)

lemma actualChartNormalize_exists {d : ℕ} (v : DVec (d+1)) (hv : v≠0) :
    ∃ i : Fin (d+1), ∃ c : ℝ, c≠0 ∧ ∃ y : DVec d, (∀ j,|y j|≤1) ∧
      actualChartSwap i v=c•actualChartDirection y := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d+1))) (fun j=>|v j|) Finset.univ_nonempty
  have hc : v i≠0 := by
    intro h
    apply hv
    apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).injective
    funext j
    have H : |v j|≤|v i| := hi j (Finset.mem_univ j)
    rw [h,abs_zero] at H
    have h0 := le_antisymm H (abs_nonneg (v j))
    simpa using abs_eq_zero.mp h0
  let y : DVec d := (EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun j=>actualChartSwap i v j.succ/v i)
  refine ⟨i,v i,hc,y,?_,?_⟩
  · intro j
    change |actualChartSwap i v j.succ/v i|≤1
    rw [abs_div,div_le_one (abs_pos.mpr hc),actualChartSwap_apply]
    exact hi _ (Finset.mem_univ _)
  · apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).injective
    funext j
    refine Fin.cases ?_ (fun j=>?_) j
    · change actualChartSwap i v 0=v i*1
      rw [actualChartSwap_apply,Equiv.swap_apply_left,mul_one]
    · change actualChartSwap i v j.succ=v i*(actualChartSwap i v j.succ/v i)
      field_simp

/-- The exact labelled chart Mikhlin bound on [-1,1]^d at any cardinality
budget q, with constant independent of all points, symbols and inputs. -/
def ActualMikhlinChartUpper (d : ℕ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q → (Fintype.card Q:ℝ)≤q →
    ∀ (y : Q→DVec d), (∀ a j,|y a j|≤1) →
    ∀ (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a)) (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
      ENNReal.ofReal (C*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖

/-- Passage from a generic chart receiver valid on an explicitly dense
nearby class to all labelled points of the smaller chart. -/
theorem actualMikhlinChartUpper_of_dense (d : ℕ) (C : ℝ) (hC : 0<C)
    (h : ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q → (Fintype.card Q:ℝ)≤q →
      ∃ U : Set (Q→DVec d),
      (∀ y : Q→DVec d,(∀ a j,|y a j|≤1) → y∈closure U) ∧
      ∀ y∈U,∀ (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
        (u : ActualL2 (d+1)),
        actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
          (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
          ENNReal.ofReal (C*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖) :
    ActualMikhlinChartUpper d := by
  refine ⟨C,hC,?_⟩
  intro Q instQ q hq hc y hy A m hm u
  obtain ⟨U,hU,hBound⟩ := h q hq hc
  obtain ⟨z,hz,hconv⟩ := mem_closure_iff_seq_limit.mp (hU y hy)
  have hDir : Continuous (actualChartDirection : DVec d→DVec (d+1)) := by
    unfold actualChartDirection
    apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact continuous_const
    · exact (continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  exact actualMikhlin_family_direction_limit
    (fun k a=>actualChartDirection (z k a)) (fun a=>actualChartDirection (y a))
    (fun a=>actualChartDirection_nonzero (y a))
    (fun a=>(hDir.tendsto _).comp (((continuous_apply a).tendsto y).comp hconv))
    A m hm u _ (fun k=>hBound (z k) (hz k) A m hm u)


/-- The paper's exact all-labelled arbitrary-direction Mikhlin upper follows
from the labelled chart estimate. This removes all additional geometric
normalization, repeated labels, and negative scale restrictions. -/
theorem actualMikhlin_global_upper_from_chart (h : ∀ d : ℕ,2≤d→ActualMikhlinChartUpper d) :
    PaperMikhlinUpper := by
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have hd : 2≤d := by omega
  obtain ⟨C,hC,hChart⟩ := h d hd
  refine ⟨Real.sqrt ((d+1:ℕ):ℝ)*C,by positivity,?_⟩
  intro N hN v m A hm hv u
  have hA : 0≤A := (actualMikhlinSymbol A (m ⟨0,by omega⟩) (hm ⟨0,by omega⟩) (v ⟨0,by omega⟩)).C_nonneg
  have hN' : 1≤(N:ℝ) := by exact_mod_cast hN
  have H (a : Fin N) := actualChartNormalize_exists (v a) (hv a)
  choose group c hc y hy hEq using H
  let M (a : Fin N) := actualMikhlinSymbol A (m a) (hm a) (v a)
  let K := C*A*(N:ℝ)^(an (d+1))
  have hK : 0≤K := by positivity
  have hLocal (i : Fin (d+1)) (w : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Fin N //group a=i},
        ‖actualFourierMultiplier (M a.val) w x‖ₑ)≤ENNReal.ofReal K*ENNReal.ofReal ‖w‖ := by
    let m' (a : {a : Fin N //group a=i}) (s : ℝ) := m a.val (c a.val*s)
    have hm' (a : {a : Fin N //group a=i}) : ActualMikhlinCondition (d+1) A (m' a) :=
      actualMikhlin_rescale (hm a.val) (hc a.val)
    let T (a : {a : Fin N //group a=i}) :=
      actualMikhlinSymbol A (m' a) (hm' a) (actualChartDirection (y a.val))
    have hcard : (Fintype.card {a : Fin N //group a=i}:ℝ)≤(N:ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le (fun a : Fin N=>group a=i)).trans_eq (Fintype.card_fin N)
    have hB (z : ActualL2 (d+1)) : actualOutputLp 2 (fun x=>⨆ a : {a : Fin N //group a=i},
        ‖actualFourierMultiplier (T a) z x‖ₑ)≤ENNReal.ofReal K*ENNReal.ofReal ‖z‖ :=
      hChart (N:ℝ) hN' hcard (fun a=>y a.val) (fun a=>hy a.val) A m' hm' z
    have he (a : {a : Fin N //group a=i}) :
        actualFourierMultiplier (M a.val) w=
        actualFourierMultiplier (actualPulledSymbol (actualChartSwap i) (T a)) w := by
      apply actualFourierMultiplier_congr
      intro ξ
      unfold M T actualPulledSymbol actualMikhlinSymbol m'
      simp only
      have hv' : actualChartSwap i (v a.val)=c a.val•actualChartDirection (y a.val) := by
        simpa only [a.property] using hEq a.val
      have hi' : inner ℝ ξ (v a.val)=c a.val*inner ℝ (actualChartSwap i ξ) (actualChartDirection (y a.val)) := by
        rw [← actualChartSwap_inner i ξ (v a.val),hv',inner_smul_right]
      rw [hi']
      by_cases hzero : inner ℝ (actualChartSwap i ξ) (actualChartDirection (y a.val))=0
      · simp only [hzero,mul_zero,if_pos rfl]
      · rw [if_neg (mul_ne_zero (hc a.val) hzero),if_neg hzero]
    simp_rw [he]
    exact actual_symbol_family_coordinate_bound_L2 (actualChartSwap i) T K hK hB w
  have HB := actualFamily_union_L2 group M K hK hLocal u
  convert HB using 2
  rw [Fintype.card_fin]
  unfold K an
  congr 1
  ring

end
end R411
