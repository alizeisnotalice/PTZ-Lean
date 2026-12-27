import R256.ActualBinaryWindowMoment
import R256.ActualLuxPathTriangle

/-! Genuine finite discrete binary martingale path and critical
Luxemburg variation. True prefix endpoints of the energy interpolation,
exact time shifts through concatenation, and genuine discrete-to-real
partition transfer; repeated energy times are allowed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem binaryWalk_append (v:List Bool→H) (w a b:List Bool) (x:H) :
    binaryWalk v w x (a++b)=binaryWalk v (w++a) (binaryWalk v w x a) b := by
  induction a generalizing w x with
  |nil => simp [binaryWalk]
  |cons c a ih =>
    simp only [List.cons_append,binaryWalk]
    rw [ih,show (w++[c])++a=w++c::a by simp [List.append_assoc]]

theorem binaryEnergy_append (v:List Bool→H) (w a b:List Bool) :
    binaryEnergy v w (a++b)=binaryEnergy v w a+binaryEnergy v (w++a) b := by
  induction a generalizing w with
  |nil => simp [binaryEnergy]
  |cons c a ih =>
    simp only [List.cons_append,binaryEnergy]
    rw [ih,show (w++[c])++a=w++c::a by simp [List.append_assoc]]
    ring

theorem binaryEnergy_take_mono (v:List Bool→H) (w p:List Bool) :
    Monotone (fun k:ℕ=>binaryEnergy v w (p.take k)) := by
  intro a b hab
  have he : (p.take a)++(p.take b).drop a=p.take b := by
    simpa only [List.take_take,min_eq_left hab,min_eq_right hab] using List.take_append_drop a (p.take b)
  change binaryEnergy v w (p.take a)≤binaryEnergy v w (p.take b)
  rw [←he,binaryEnergy_append]
  exact le_add_of_nonneg_right (binaryEnergy_nonneg v _ _)

theorem binaryEnergy_take_le (v:List Bool→H) (w p:List Bool) (k:ℕ) :
    binaryEnergy v w (p.take k)≤binaryEnergy v w p := by
  calc
    _≤binaryEnergy v w (p.take k)+binaryEnergy v (w++p.take k) (p.drop k) := le_add_of_nonneg_right (binaryEnergy_nonneg v _ _)
    _=_ := by rw [←binaryEnergy_append,List.take_append_drop]

def binaryPath (v:List Bool→H) (w p:List Bool) (k:ℕ) : H :=
  binaryWalk v w 0 (p.take k)

def binaryVariation (v:List Bool→H) (w p:List Bool) : ℝ≥0∞ :=
  discreteIntervalLux orliczPsi (binaryPath v w p) 0 p.length

theorem binaryPath_interp (v:List Bool→H) (w p:List Bool) (k:ℕ) :
    binaryPath v w p k=binaryInterp v w p (binaryEnergy v w (p.take k)) := by
  have H := binaryInterp_endpoint v w (p.take k) (p.drop k)
  rw [List.take_append_drop] at H
  exact H.symm

theorem binaryPath_prefix (v:List Bool→H) (w a b:List Bool) {k:ℕ} (hk:k≤a.length) :
    binaryPath v w (a++b) k=binaryPath v w a k := by
  unfold binaryPath
  rw [List.take_append_of_le_length hk]

theorem binaryPath_suffix (v:List Bool→H) (w a b:List Bool) (k:ℕ) :
    binaryPath v w (a++b) (a.length+k)=binaryPath v (w++a) b k+binaryWalk v w 0 a := by
  unfold binaryPath
  rw [List.take_append,binaryWalk_append,binaryWalk_translate]
  abel

theorem binaryVariation_empty (v:List Bool→H) (w:List Bool) :
    binaryVariation v w []=0 := discreteIntervalLux_same _ _

theorem binaryVariation_prefix_mono (v:List Bool→H) (w a b:List Bool) :
    binaryVariation v w a≤binaryVariation v w (a++b) := by
  unfold binaryVariation
  rw [discreteIntervalLux_congr_on orliczPsi _ (binaryPath v w (a++b))
    (a:=0) (b:=a.length) (fun k hk=>(binaryPath_prefix v w a b hk.2).symm)]
  exact discreteIntervalLux_mono _ _ (fun k hk=>⟨hk.1,by simpa using hk.2.trans (Nat.le_add_right a.length b.length)⟩)

theorem discreteIntervalLux_shift_le (m:ℕ→H) (a N:ℕ) :
    discreteIntervalLux orliczPsi m a (a+N)≤
      discreteIntervalLux orliczPsi (fun k=>m (a+k)) 0 N := by
  unfold discreteIntervalLux
  apply iSup_le
  intro n
  apply iSup_le
  intro π
  split_ifs with hπ
  · let q := fun i:Fin (n+1)=>π i-a
    have hq (i:Fin (n+1)) : a+q i=π i := by
      have hh := (hπ.2 i).1
      change a≤π i at hh
      dsimp [q]
      omega
    have hqM : StrictMono q := by
      intro i j hij
      have hh := hπ.1 hij
      have hi := (hπ.2 i).1
      change q i<q j
      dsimp [q]
      omega
    have hqI (i:Fin (n+1)) : q i∈Icc (0:ℕ) N := by
      have H := (hπ.2 i).2
      exact ⟨Nat.zero_le _,by dsimp [q]; omega⟩
    refine le_iSup_of_le n (le_iSup_of_le q ?_)
    rw [if_pos ⟨hqM,hqI⟩]
    simp [luxPartition,modular,increment,hq]
  · exact bot_le

theorem binaryVariation_append_le (v:List Bool→H) (w a b:List Bool) :
    binaryVariation v w (a++b)≤binaryVariation v w a+binaryVariation v (w++a) b := by
  unfold binaryVariation
  rw [List.length_append]
  apply (discreteIntervalLux_subadditive _ (Nat.zero_le a.length) (Nat.le_add_right a.length b.length)).trans
  apply add_le_add
  · rw [discreteIntervalLux_congr_on orliczPsi _ (binaryPath v w a)
      (a:=0) (b:=a.length) (fun k hk=>binaryPath_prefix v w a b hk.2)]
  · apply (discreteIntervalLux_shift_le _ _ _).trans
    have H : (fun k=>binaryPath v w (a++b) (a.length+k))=
        (fun k=>binaryPath v (w++a) b k+binaryWalk v w 0 a) :=
      funext (binaryPath_suffix v w a b)
    rw [H,discreteIntervalLux_translate]

theorem binaryVariation_single_le (v:List Bool→H) (w:List Bool) (b:Bool) :
    binaryVariation v w [b]≤ENNReal.ofReal ‖v w‖ := by
  unfold binaryVariation
  apply (discreteIntervalLux_adjacent_le (binaryPath v w [b]) 0).trans
  simp [binaryPath,binaryWalk,binaryStep_norm]

theorem binaryVariation_lt_top (v:List Bool→H) (w p:List Bool) :
    binaryVariation v w p<⊤ :=
  (discreteIntervalLux_le_totalVariation (binaryPath v w p) p.length).trans_lt ENNReal.ofReal_lt_top

theorem binaryVariation_le_continuous_unit (v:List Bool→H) (w p:List Bool)
    (h:binaryEnergy v w p≤1) :
    binaryVariation v w p≤continuousLux orliczPsi (binaryInterp v w p) := by
  let U:=continuousLux orliczPsi (binaryInterp v w p)
  change _≤U
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hU
  let t:=U.toReal+(ε:ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have hfin:U≠⊤ := hU.ne
  have htU : U<ENNReal.ofReal t := by
    rw [←ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff ht).mpr (by dsimp [t]; exact lt_add_of_pos_right _ (by positivity))
  have he : ENNReal.ofReal t=U+ε := by
    dsimp [t]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hfin,ENNReal.ofReal_coe_nnreal]
  rw [←he]
  apply discreteIntervalLux_le_of_modular _ _ ht
  intro n π hπ hI
  let q:=fun i:Fin (n+1)=>binaryEnergy v w (p.take (π i))
  have hqm : Monotone q := (binaryEnergy_take_mono v w p).comp hπ.monotone
  have hqI (i:Fin (n+1)) : q i∈Icc (0:ℝ) 1 := ⟨binaryEnergy_nonneg _ _ _,(binaryEnergy_take_le _ _ _ _).trans h⟩
  have H := psi_modular_nonstrict_of_intervalLux_lt (binaryInterp v w p)
    (a:=0) (b:=1) (binaryInterp_continuous v w p).continuousOn zero_le_one ht q hqm hqI
    (by rwa [intervalLux_unit])
  unfold modular increment
  simpa only [binaryPath_interp,q] using H

end
end R256.Actual
