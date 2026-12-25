import R411.LocalFamilyEnvelope
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Fully physical projection-telescope receiver for an arbitrary countable
label/parameter family and true local L² operator envelopes. This theorem
does not assert Chan's geometric existence or any external local analytic
maximal theorem. It verifies the common-parameter hierarchy argument. -/
theorem actual_symbol_hierarchy_L2 {n : ℕ} {Q : Type*} [Countable Q]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ) (hD : 1≤D)
    (m : Q→ActualSymbol n) (loc : Q→ℕ→ActualSymbol n)
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (hroot : ∀ i,P 0 i=univ)
    (path : Q→∀ j,I j) (hpath : ∀ q j,par j (path q (j+1))=path q j)
    (hleaf : ∀ q,P D (path q D)=∅)
    (hloc : ∀ q j, j<D → ∀ᵐ ξ ∂(volume:Measure (DVec n)), ξ∉P (j+1) (path q (j+1)) →
      (m q).m ξ=(loc q j).m ξ)
    (L : ℕ→ℕ) (b : ℕ)
    (hcross : ∀ j<D,∀ ξ,(Finset.univ.filter fun i : I j=>ξ∈P j i).card≤L j)
    (hbranch : ∀ j<D,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤b)
    (env : ∀ j,I (j+1)→ActualL2 n→ActualRealL2 n)
    (K : ℕ→ℝ) (hK : ∀ j,0≤K j)
    (hNorm : ∀ j<D,∀ i : I (j+1),∀ h : ActualL2 n,‖env j i h‖≤K j*‖h‖)
    (hDom : ∀ q j,∀ h : ActualL2 n,∀ᵐ x : DVec n ∂volume,
      ‖actualFourierMultiplier (loc q j) h x‖≤env j (path q (j+1)) h x)
    (u : ActualL2 n) :
    (∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (m q) u x‖ₑ)^2)≤
      ENNReal.ofReal ((∑ j∈Finset.range D,K j*Real.sqrt ((b*L j:ℕ):ℝ)*‖u‖)^2) := by
  let g (j : ℕ) (i : I (j+1)) := env j i (hierarchyEdge P par hP u j i)
  let T (q : Q) := actualFourierMultiplier (m q) u
  let out (q : Q) (j : ℕ) := actualFourierMultiplier (loc q j) (hierarchyEdge P par hP u j (path q (j+1)))
  let pick (q : Q) (j : ℕ) := path q (j+1)
  let B (j : ℕ) := K j*Real.sqrt ((b*L j:ℕ):ℝ)*‖u‖
  have hPath (q : Q) : T q=∑ j∈Finset.range D,out q j := by
    let Qm (j : ℕ) := P j (path q j)
    let lm (j : ℕ) := if j≤D then loc q (j-1) else m q
    have hQ : ∀ j,MeasurableSet (Qm j) := fun j=>hP j _
    have hloc' (j : ℕ) : ∀ᵐ ξ ∂(volume:Measure (DVec n)), ξ∉Qm (j+1) →
      (m q).m ξ=(lm (j+1)).m ξ := by
      by_cases hj : j<D
      · simpa only [lm,if_pos (by omega : j+1≤D),Nat.add_sub_cancel] using hloc q j hj
      · simp [lm,show ¬j+1≤D by omega]
    have H := actual_physical_telescope (m q) Qm hQ lm hloc' u hD (hleaf q)
    change actualFourierMultiplier (m q) u=_
    rw [H]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [lm,if_pos (by have := Finset.mem_range.mp hj; omega : j+1≤D),Nat.add_sub_cancel]
    change actualFourierMultiplier (loc q j)
      (pathResidual (fun k=>actualFourierProjection (P k (path q k)) (hP k (path q k))) u j)=_
    rw [hierarchy_pathResidual P par hP u (path q) (hpath q) j]
  have hE (j : ℕ) (hj : j<D) : (∑ i : I (j+1),‖g j i‖^2)≤(B j)^2 := by
    calc
      _ ≤ ∑ i : I (j+1), (K j)^2*‖hierarchyEdge P par hP u j i‖^2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_pow]
        have H := hNorm j hj i (hierarchyEdge P par hP u j i)
        change ‖g j i‖≤K j*‖hierarchyEdge P par hP u j i‖ at H
        gcongr
      _ = (K j)^2*∑ i : I (j+1),‖hierarchyEdge P par hP u j i‖^2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (K j)^2*(((b*L j:ℕ):ℝ)*‖u‖^2) :=
        mul_le_mul_of_nonneg_left (actual_prefix_edge_energy (P j) (hierarchyPrefix P par j) (hP j)
          (hierarchyPrefix_measurable P par hP j) (hierarchyPrefix_subset P par hroot j)
          (P (j+1)) (hP (j+1)) (par j) (L j) b (hcross j hj) (hbranch j hj) u) (sq_nonneg _)
      _ = _ := by unfold B; simp_rw [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ)≤((b*L j:ℕ):ℝ))]; ring
  exact actual_local_family_level_bound (I:=fun j=>I (j+1)) D T out g pick hPath
    (fun q j=>hDom q j (hierarchyEdge P par hP u j (path q (j+1)))) B
    (fun j=>by unfold B; exact mul_nonneg (mul_nonneg (hK j) (Real.sqrt_nonneg _)) (norm_nonneg _)) hE

/-- Weighted crossing sum including the actual per-level local maximal
cost. This is the precise positive, conjugate and Mikhlin exponent-collapse
receiver of the paper. -/
theorem hierarchy_weighted_crossing_sum_bound {d b bcap : ℕ} (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap)
    {Ccross : ℝ} (hC : 0<Ccross) :
    ∃ G : ℝ, 0<G ∧ ∀ (q : ℝ) (J : ℕ) (L : ℕ→ℕ) (K : ℕ→ℝ) (A : ℝ),
      1≤q → (b:ℝ)^J≤q → 0≤A →
      (∀ j≤J, (L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
      (∀ j≤J, 0≤K j) →
      (∀ j≤J,K j≤A*(2*q/(b:ℝ)^j)^(γ d/2)) →
      (∑ j∈Finset.range (J+1),K j*Real.sqrt ((bcap*L j:ℕ):ℝ))≤G*A*q^(an (d+1)) := by
  have hb' : 2≤(b:ℝ) := by exact_mod_cast hb
  obtain ⟨G,hG,hGsum⟩ := geometric_sum_collapse hd hb'
  let γ' := Real.sqrt (bcap:ℝ)*Real.sqrt (1+Ccross)
  refine ⟨γ'*G,by unfold γ'; positivity,?_⟩
  intro q J L K A hq hJ hA hL hK hKA
  let W (j : ℕ) := ((b:ℝ)^j)^(α d/2)+((b:ℝ)^j)^(β d/2)*Real.sqrt (Real.log (2+q))
  have H (j : ℕ) (hj : j∈Finset.range (J+1)) : K j*Real.sqrt ((bcap*L j:ℕ):ℝ) ≤
      (γ'*A)*(W j*(2*q/(b:ℝ)^j)^(γ d/2)) := by
    have hj' : j≤J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ht : 1≤(b:ℝ)^j := one_le_pow₀ (by linarith)
    have hℓ : (L j:ℝ)-1≤Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q)) := by linarith [hL j hj']
    have Hs := sqrt_one_add_crossing_le hC ht hq hℓ hd
    have Hs' : Real.sqrt (L j:ℝ)≤Real.sqrt (1+Ccross)*W j := by
      convert Hs using 1
      ring_nf
    have Hb : Real.sqrt ((bcap*L j:ℕ):ℝ)≤γ'*W j := by
      rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
      unfold γ'
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left Hs' (Real.sqrt_nonneg _)
    calc
      _ ≤ (A*(2*q/(b:ℝ)^j)^(γ d/2))*(γ'*W j) :=
        mul_le_mul (hKA j hj') Hb (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ j∈Finset.range (J+1),(γ'*A)*(W j*(2*q/(b:ℝ)^j)^(γ d/2)) := Finset.sum_le_sum H
    _ = (γ'*A)*∑ j∈Finset.range (J+1),W j*(2*q/(b:ℝ)^j)^(γ d/2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (γ'*A)*(G*q^(α d/2)) := mul_le_mul_of_nonneg_left (hGsum q J hq hJ) (by positivity)
    _ = _ := by rw [α_half_eq_an_succ (by omega)]; ring

/-- Full sharp analytic telescope with common parameter, from the actual
local multiplier families and actual masks. External geometric/local
analytic theorems still have to establish precisely the displayed input
conditions. No global target inequality is assumed here. -/
theorem actual_symbol_hierarchy_sharp_given_receivers {d b bcap : ℕ} (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap)
    {Ccross : ℝ} (hC : 0<Ccross) :
    ∃ G : ℝ, 0<G ∧
    ∀ {Q : Type*} [Countable Q] {I : ℕ→Type*} [∀ j,Fintype (I j)]
    (q : ℝ) (J : ℕ) (hq : 1≤q) (hJ : (b:ℝ)^J≤q)
    (m : Q→ActualSymbol (d+1)) (loc : Q→ℕ→ActualSymbol (d+1))
    (P : ∀ j,I j→Set (DVec (d+1))) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)),
    (∀ i,P 0 i=univ) →
    ∀ (path : Q→∀ j,I j),
    (∀ a j,par j (path a (j+1))=path a j) →
    (∀ a,P (J+1) (path a (J+1))=∅) →
    (∀ a j,j≤J → ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉P (j+1) (path a (j+1)) →
      (m a).m ξ=(loc a j).m ξ) →
    ∀ (L : ℕ→ℕ),
    (∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>ξ∈P j i).card≤L j) →
    (∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap) →
    (∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
    ∀ (env : ∀ j,I (j+1)→ActualL2 (d+1)→ActualRealL2 (d+1))
    (K : ℕ→ℝ) (A : ℝ), 0≤A →
    (∀ j,0≤K j) →
    (∀ j≤J,K j≤A*(2*q/(b:ℝ)^j)^(γ d/2)) →
    (∀ j≤J,∀ i : I (j+1),∀ h : ActualL2 (d+1),‖env j i h‖≤K j*‖h‖) →
    (∀ a j,∀ h : ActualL2 (d+1),∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFourierMultiplier (loc a j) h x‖≤env j (path a (j+1)) h x) →
    ∀ u : ActualL2 (d+1),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal (G*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨G,hG,hSum⟩ := hierarchy_weighted_crossing_sum_bound hd hb hcap hC
  refine ⟨G,hG,?_⟩
  intro Q instQ I instI q J hq hJ m loc P par hP hroot path hpath hleaf hloc L hcross hbranch hL env K A hA hK hKA hn hdom u
  have H := actual_symbol_hierarchy_L2 (J+1) (by omega) m loc P par hP hroot path hpath hleaf
    (fun a j hj=>hloc a j (by omega)) L bcap (fun j hj=>hcross j (by omega))
    (fun j hj=>hbranch j (by omega)) env K hK (fun j hj=>hn j (by omega)) hdom u
  have HS := hSum q J L K A hq hJ hA hL (fun j _=>hK j) hKA
  have H' : (∫⁻ x : DVec (d+1),(⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)^2)≤
      ENNReal.ofReal ((G*A*q^(an (d+1))*‖u‖)^2) := by
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.sum_mul]
    have H2 := mul_le_mul_of_nonneg_right HS (norm_nonneg u)
    apply pow_le_pow_left₀ _ H2
    exact mul_nonneg (Finset.sum_nonneg fun j _=>mul_nonneg (hK j) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have Hhalf := ENNReal.rpow_le_rpow H' (show 0≤(1/2:ℝ) by norm_num)
  have hSqrt (a : ℝ) (ha : 0≤a) : ENNReal.ofReal (a^2)^(1/2:ℝ)=ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha,← ENNReal.rpow_natCast (ENNReal.ofReal a) 2,← ENNReal.rpow_mul]
    norm_num
  rw [hSqrt _ (by positivity),ENNReal.ofReal_mul (by positivity)] at Hhalf
  rw [actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  simpa only [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne] using Hhalf

end
end R411
