import R256.ActualBinaryStrong2

/-! Every genuine terminal vector on the finite Boolean cube yields
its full binary conditional mean tree, and every branch increment is
exactly symmetric around the parent. This is the terminal-function
form needed for multibranch refinement. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators 
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def binaryVectorAverage : ℕ→(List Bool→H)→H
  | 0,F => F []
  | n+1,F => (1/2:ℝ)•(binaryVectorAverage n (fun p=>F (false::p))+
      binaryVectorAverage n (fun p=>F (true::p)))

def binaryNodeMean (N:ℕ) (F:List Bool→H) (w:List Bool) : H :=
  binaryVectorAverage (N-w.length) (fun p=>F (w++p))

def binaryNodeInc (N:ℕ) (F:List Bool→H) (w:List Bool) : H :=
  (1/2:ℝ)•(binaryNodeMean N F (w++[true])-binaryNodeMean N F (w++[false]))

theorem binaryNodeMean_terminal (N:ℕ) (F:List Bool→H) (w:List Bool)
    (hw:w.length=N) : binaryNodeMean N F w=F w := by
  simp [binaryNodeMean,hw,binaryVectorAverage]

theorem binaryNodeMean_children (N:ℕ) (F:List Bool→H) (w:List Bool)
    (hw:w.length<N) :
    binaryNodeMean N F w=(1/2:ℝ)•(binaryNodeMean N F (w++[false])+binaryNodeMean N F (w++[true])) := by
  unfold binaryNodeMean
  have he : N-w.length=(N-(w.length+1))+1 := by omega
  rw [he]
  simp only [binaryVectorAverage,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append]

theorem binaryNodeMean_step (N:ℕ) (F:List Bool→H) (w:List Bool)
    (hw:w.length<N) (b:Bool) :
    binaryNodeMean N F w+binaryStep (binaryNodeInc N F w) b=
      binaryNodeMean N F (w++[b]) := by
  rw [binaryNodeMean_children N F w hw]
  cases b <;> simp only [binaryStep,binaryNodeInc,if_true,Bool.false_eq_true,if_false] <;> module

theorem binaryWalk_mean (N:ℕ) (F:List Bool→H) (w p:List Bool)
    (h:w.length+p.length≤N) :
    binaryWalk (binaryNodeInc N F) w (binaryNodeMean N F w) p=
      binaryNodeMean N F (w++p) := by
  induction p generalizing w with
  |nil => simp [binaryWalk]
  |cons b p ih =>
    simp only [binaryWalk]
    have hw:w.length<N := by simp only [List.length_cons] at h; omega
    rw [binaryNodeMean_step N F w hw b,ih]
    simp [List.append_assoc]
    simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *
    omega

theorem binaryPath_mean (N:ℕ) (F:List Bool→H) (p:List Bool) (k:ℕ)
    (hp:p.length≤N) :
    binaryPath (binaryNodeInc N F) [] p k+binaryNodeMean N F []=
      binaryNodeMean N F (p.take k) := by
  have h := binaryWalk_mean N F [] (p.take k) (by simp; omega)
  rw [binaryWalk_translate,List.nil_append] at h
  unfold binaryPath
  rw [add_comm]
  exact h

def binaryTerminalVariation (N:ℕ) (F:List Bool→H) (p:List Bool) : ℝ≥0∞ :=
  discreteIntervalLux orliczPsi (fun k=>binaryNodeMean N F (p.take k)) 0 N

theorem binaryTerminalVariation_eq (N:ℕ) (F:List Bool→H) (p:List Bool)
    (hp:p.length=N) :
    binaryTerminalVariation N F p=binaryVariation (binaryNodeInc N F) [] p := by
  unfold binaryTerminalVariation binaryVariation
  rw [hp,←discreteIntervalLux_translate (binaryPath (binaryNodeInc N F) [] p) (binaryNodeMean N F []) 0 N]
  congr 1
  exact (funext (fun k=>binaryPath_mean N F p k hp.le)).symm

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_binary_terminal_energy (N:ℕ) (F:List Bool→H) :
    (∫⁻ p:BinaryLeaf N,ENNReal.ofReal (‖binaryWalk (binaryNodeInc N F) [] 0 p.val‖^2) ∂binaryLeafMeasure N)≤
      ∫⁻ p:BinaryLeaf N,ENNReal.ofReal (‖F p.val‖^2) ∂binaryLeafMeasure N := by
  let v:=binaryNodeInc N F
  let x:=binaryNodeMean N F []
  rw [actual_binaryAverage_lintegral N (fun p=>‖binaryWalk v [] 0 p‖^2) (fun _=>sq_nonneg _),
    actual_binaryAverage_lintegral N (fun p=>‖F p‖^2) (fun _=>sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have H := binaryAverage_congr N (fun p=>‖binaryWalk v [] x p‖^2) (fun p=>‖F p‖^2)
    (fun p hp=>by dsimp [v,x]; rw [binaryWalk_mean N F [] p (by simpa using hp.le),List.nil_append,binaryNodeMean_terminal N F p hp])
  rw [←H,binaryAverage_energy_identity,binaryAverage_energy_identity]
  simp

theorem actual_binary_terminal_strong2 (N:ℕ) (F:List Bool→H) :
    (∫⁻ p:BinaryLeaf N,(binaryTerminalVariation N F p.val)^2 ∂binaryLeafMeasure N)≤
      ENNReal.ofReal binaryCriticalD*(∫⁻ p:BinaryLeaf N,ENNReal.ofReal (‖F p.val‖^2) ∂binaryLeafMeasure N) := by
  have he : (∫⁻ p:BinaryLeaf N,(binaryTerminalVariation N F p.val)^2 ∂binaryLeafMeasure N)=
      ∫⁻ p:BinaryLeaf N,(binaryVariation (binaryNodeInc N F) [] p.val)^2 ∂binaryLeafMeasure N :=
    lintegral_congr (fun p=>by rw [binaryTerminalVariation_eq N F p.val p.property])
  rw [he]
  exact (actual_binary_critical_strong2 N (binaryNodeInc N F) []).trans
    (mul_le_mul_left' (actual_binary_terminal_energy N F) _)

end
end R256.Actual
