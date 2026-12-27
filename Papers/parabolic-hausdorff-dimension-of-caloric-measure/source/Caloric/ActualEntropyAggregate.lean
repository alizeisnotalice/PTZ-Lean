import Caloric.ActualEntropyCertificate

/-! Finite integration receiver. Each block certificate is a decidable
statement in ℚ, with no trusted numerical or analytic premise. -/
namespace Caloric.Actual
open Set Real Finset MeasureTheory intervalIntegral
open scoped BigOperators ENNReal NNReal

def certKnot (k : ℕ) : ℚ :=
  (2:ℚ)^(((k/512:ℕ):ℤ)-18)*(1+((k%512:ℕ):ℚ)/512)

noncomputable def realKnot (k : ℕ) : ℝ := (certKnot k:ℝ)^2

def certBlockEntropy (start len : ℕ) : ℚ :=
  ∑ j ∈ range len,certPanelEntropy (certKnot (start+j)) (certKnot (start+j+1))
def certBlockDrift (start len : ℕ) : ℚ :=
  ∑ j ∈ range len,certPanelDrift (certKnot (start+j)) (certKnot (start+j+1))

def certBlockOK (start len : ℕ) : Prop :=
  (∀ j:Fin (len+1),certEndpointOK (certKnot (start+j.val))) ∧
    (∀ j:Fin len,certKnot (start+j.val)≤certKnot (start+j.val+1))
instance (start len : ℕ) : Decidable (certBlockOK start len) := by
  unfold certBlockOK;infer_instance

lemma certBlock_endpoint {s n : ℕ} (h:certBlockOK s n) {j:ℕ} (hj:j≤n) :
    certEndpointOK (certKnot (s+j)) := h.1 ⟨j,by omega⟩

lemma certBlock_step {s n : ℕ} (h:certBlockOK s n) {j:ℕ} (hj:j<n) :
    certKnot (s+j)≤certKnot (s+j+1) := h.2 ⟨j,hj⟩

theorem actual_entropy_block (hC:certSHiOK 12 (-1)) (hE:certEtaHi<1)
    {s len : ℕ} (h:certBlockOK s len) :
    (∫ r in realKnot s..realKnot (s+len),pairProxy r)≤(certBlockEntropy s len:ℝ) := by
  let a (j : ℕ) := realKnot (s+j)
  have hp (j:ℕ) (hj:j≤len) : 0<a j := by
    have hx : (0:ℝ)<(certKnot (s+j):ℝ) := by exact_mod_cast (certBlock_endpoint h hj).1
    unfold a realKnot;positivity
  have hm (j:ℕ) (hj:j<len) : a j≤a (j+1) := by
    have hx : (0:ℝ)<(certKnot (s+j):ℝ) := by exact_mod_cast (certBlock_endpoint h hj.le).1
    have hstep : (certKnot (s+j):ℝ)≤(certKnot (s+j+1):ℝ) := by
      exact_mod_cast certBlock_step h hj
    unfold a realKnot
    rw [←Nat.add_assoc]
    exact pow_le_pow_left₀ hx.le hstep _
  have hA := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=len)
    (fun k hk=>pairProxy_integrable (hp k hk.le) (hm k hk))
  change _≤_
  rw [show realKnot s=a 0 by simp [a],show realKnot (s+len)=a len by rfl,←hA]
  unfold certBlockEntropy
  push_cast
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.1 hj
  have hP := actual_cert_entropy_panel hC hE (certBlock_endpoint h hj'.le)
    (certBlock_endpoint h (j:=j+1) (by omega)) (certBlock_step h hj')
  simpa [a,realKnot,Nat.add_assoc] using hP

theorem actual_drift_block {s len : ℕ} (h:certBlockOK s len) :
    (∫ r in realKnot s..realKnot (s+len),pairDrift r)≤(certBlockDrift s len:ℝ) := by
  let a (j : ℕ) := realKnot (s+j)
  have hp (j:ℕ) (hj:j≤len) : 0<a j := by
    have hx : (0:ℝ)<(certKnot (s+j):ℝ) := by exact_mod_cast (certBlock_endpoint h hj).1
    unfold a realKnot;positivity
  have hm (j:ℕ) (hj:j<len) : a j≤a (j+1) := by
    have hx : (0:ℝ)<(certKnot (s+j):ℝ) := by exact_mod_cast (certBlock_endpoint h hj.le).1
    have hstep : (certKnot (s+j):ℝ)≤(certKnot (s+j+1):ℝ) := by
      exact_mod_cast certBlock_step h hj
    unfold a realKnot
    rw [←Nat.add_assoc]
    exact pow_le_pow_left₀ hx.le hstep _
  have hA := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=len)
    (fun k hk=>pairDrift_integrable (hp k hk.le) (hm k hk))
  rw [show realKnot s=a 0 by simp [a],show realKnot (s+len)=a len by rfl,←hA]
  unfold certBlockDrift
  push_cast
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.1 hj
  have hP := actual_cert_drift_panel (certBlock_endpoint h hj'.le)
    (certBlock_endpoint h (j:=j+1) (by omega)) (certBlock_step h hj')
  simpa [a,realKnot,Nat.add_assoc] using hP

def certBlockFinalOK (s n : ℕ) (E D : ℚ) : Prop :=
  certBlockOK s n ∧ certBlockEntropy s n≤E ∧ certBlockDrift s n≤D
instance (s n:ℕ) (E D:ℚ) : Decidable (certBlockFinalOK s n E D) := by
  unfold certBlockFinalOK;infer_instance

noncomputable def ActualEntropyBlock (s t:ℕ) (E D:ℚ) : Prop :=
  0<realKnot s ∧ realKnot s≤realKnot t ∧
  (∫ r in realKnot s..realKnot t,pairProxy r)≤(E:ℝ) ∧
  (∫ r in realKnot s..realKnot t,pairDrift r)≤(D:ℝ)

lemma actual_cert_block_final (hC:certSHiOK 12 (-1)) (hE:certEtaHi<1)
    {s len : ℕ} {E D:ℚ} (h:certBlockFinalOK s len E D) :
    ActualEntropyBlock s (s+len) E D := by
  have hp : (0:ℝ)<certKnot s := by
    have h0 := (certBlock_endpoint h.1 (j:=0) (Nat.zero_le len)).1
    have h1 : 0<certKnot s := by simpa using h0
    exact_mod_cast h1
  have hm : ∀ j≤len,certKnot s≤certKnot (s+j) := by
    intro j;induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using certBlock_step h.1 (j:=j) (by omega))
  refine ⟨by unfold realKnot;positivity,?_,?_,?_⟩
  · unfold realKnot
    apply pow_le_pow_left₀ hp.le _ _
    exact_mod_cast hm len le_rfl
  · exact (actual_entropy_block hC hE h.1).trans (by exact_mod_cast h.2.1)
  · exact (actual_drift_block h.1).trans (by exact_mod_cast h.2.2)

theorem actual_blocks_join {s m t:ℕ} {E1 D1 E2 D2 E D:ℚ}
    (h1:ActualEntropyBlock s m E1 D1) (h2:ActualEntropyBlock m t E2 D2)
    (hE:E1+E2≤E) (hD:D1+D2≤D) :
    ActualEntropyBlock s t E D := by
  obtain ⟨hs,hm,he1,hd1⟩ := h1
  obtain ⟨hm0,ht,he2,hd2⟩ := h2
  refine ⟨hs,hm.trans ht,?_,?_⟩
  · rw [←intervalIntegral.integral_add_adjacent_intervals
      (pairProxy_integrable hs hm) (pairProxy_integrable hm0 ht)]
    have hE' : (E1:ℝ)+(E2:ℝ)≤(E:ℝ) := by exact_mod_cast hE
    linarith
  · rw [←intervalIntegral.integral_add_adjacent_intervals
      (pairDrift_integrable hs hm) (pairDrift_integrable hm0 ht)]
    have hD' : (D1:ℝ)+(D2:ℝ)≤(D:ℝ) := by exact_mod_cast hD
    linarith

end Caloric.Actual
