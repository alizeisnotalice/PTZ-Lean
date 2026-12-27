import Caloric.ActualPeriodicSourceSeams
import Caloric.ActualComponentExit

/-! Actual §8 bounded domain: exact dyadic width bands, original
spatial W/4096 and time W/16 scaled periodic obstacles, true
coordinate intervals and their open interiors. Index j=0 here
means j=1 in the manuscript. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

def sourceStripBase (j:ℕ):ℝ:=1-(1/2:ℝ)^(j+1)
def sourceStripWidth (j:ℕ):ℝ≥0:=((1/2:ℝ≥0)^(j+2))

lemma sourceStripBase_bounds (j:ℕ):1/2≤sourceStripBase j∧sourceStripBase j<1:=by
  unfold sourceStripBase
  have h:(1/2:ℝ)^(j+1)≤1/2:=by
    simpa using pow_le_pow_of_le_one (show 0≤(1/2:ℝ) by norm_num) (show (1/2:ℝ)≤1 by norm_num) (show 1≤j+1 by omega)
  exact ⟨by linarith,by linarith [pow_pos (by norm_num:(0:ℝ)<1/2) (j+1)]⟩

lemma sourceStripBase_mono:Monotone sourceStripBase:=by
  intro j k h
  unfold sourceStripBase
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right h 1)) _

lemma sourceStripBase_width (j:ℕ):
    sourceStripBase (j+1)-sourceStripBase j=(sourceStripWidth j:ℝ):=by
  unfold sourceStripBase sourceStripWidth
  push_cast
  rw [show j+1+1=j+2 by omega,show j+2=j+1+1 by omega,pow_succ]
  ring

lemma sourceStripWidth_pos (j:ℕ):0<sourceStripWidth j:=by unfold sourceStripWidth;positivity

lemma sourceStripWidth_le_one (j:ℕ):sourceStripWidth j≤1:=by
  unfold sourceStripWidth
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma sourceStripBase_tendsto:Tendsto sourceStripBase atTop (𝓝 1):=by
  unfold sourceStripBase
  have h:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)<1)
  simpa using tendsto_const_nhds.sub (h.comp (tendsto_add_atTop_nat 1))

def sourceStripLower (side:Bool)(j:ℕ):ℝ:=if side then sourceStripBase j else -sourceStripBase (j+1)
def sourceStripUpper (side:Bool)(j:ℕ):ℝ:=if side then sourceStripBase (j+1) else -sourceStripBase j

lemma sourceStripInterval_width (side:Bool)(j:ℕ):
    sourceStripUpper side j-sourceStripLower side j=sourceStripWidth j:=by
  cases side <;> simp [sourceStripLower,sourceStripUpper,sourceStripBase_width] <;> linarith [sourceStripBase_width j]

lemma sourceStripInterval_noncentral (side:Bool)(j:ℕ){x:ℝ}
    (hx:x∈Icc (sourceStripLower side j) (sourceStripUpper side j)):
    sourceStripBase j≤|x|:=by
  cases side with
  | false=>
    have he:x≤ -sourceStripBase j:=hx.2
    have hn:x≤0:=he.trans (neg_nonpos.mpr (by linarith [(sourceStripBase_bounds j).1]))
    rw [abs_of_nonpos hn]
    linarith
  | true=>exact hx.1.trans (le_abs_self x)

abbrev SourceStripIndex (n:ℕ):=Bool×ℕ×Option (Fin (n+1))

def sourceStripCoordinate {n:ℕ}(I:SourceStripIndex n)(z:SpaceTime (n+1)):ℝ:=
  match I.2.2 with
  | none=>timeValue z.2
  | some i=>z.1 i

lemma sourceStripCoordinate_continuous {n:ℕ}(I:SourceStripIndex n):
    Continuous (sourceStripCoordinate I):=by
  rcases I with ⟨b,j,i⟩
  cases i with
  | none=>exact continuous_timeValue.comp continuous_snd
  | some i=>exact (PiLp.continuous_apply 2 _ i).comp continuous_fst

def sourceStripLength {n:ℕ}(I:SourceStripIndex n):ℝ≥0:=
  match I.2.2 with
  | none=>sourceStripWidth I.2.1/16
  | some _=>sourceStripWidth I.2.1/4096

lemma sourceStripLength_pos {n:ℕ}(I:SourceStripIndex n):0<sourceStripLength I:=by
  have h:=sourceStripWidth_pos I.2.1
  unfold sourceStripLength
  split <;> positivity

def sourceStripAxis {n:ℕ}(I:SourceStripIndex n):Fin (n+1):=I.2.2.getD 0
def sourceStripShift {n:ℕ}(I:SourceStripIndex n):ℝ:=
  match I.2.2 with
  | none=>0
  | some _=>sourceStripLower I.1 I.2.1+(sourceStripLength I:ℝ)/2

def sourceStripClosed {n:ℕ}(I:SourceStripIndex n):Set (SpaceTime (n+1)):=
  sourceStripCoordinate I⁻¹'Icc (sourceStripLower I.1 I.2.1) (sourceStripUpper I.1 I.2.1)
def sourceStripOpen {n:ℕ}(I:SourceStripIndex n):Set (SpaceTime (n+1)):=
  sourceStripCoordinate I⁻¹'Ioo (sourceStripLower I.1 I.2.1) (sourceStripUpper I.1 I.2.1)

lemma sourceStripClosed_closed {n:ℕ}(I:SourceStripIndex n):IsClosed (sourceStripClosed I):=
  isClosed_Icc.preimage (sourceStripCoordinate_continuous I)
lemma sourceStripOpen_open {n:ℕ}(I:SourceStripIndex n):IsOpen (sourceStripOpen I):=
  isOpen_Ioo.preimage (sourceStripCoordinate_continuous I)
lemma sourceStripOpen_sub_closed {n:ℕ}(I:SourceStripIndex n):sourceStripOpen I⊆sourceStripClosed I:=
  preimage_mono Ioo_subset_Icc_self

def sourceFullStripObstacle {n:ℕ}(D:Set (SpaceTime 1))(I:SourceStripIndex n):Set (SpaceTime (n+1)):=
  actualSourceScaledPeriodic (sourceStripAxis I) (sourceStripLength I ^ 2) (sourceStripShift I) D

def sourceCutStripObstacle {n:ℕ}(D:Set (SpaceTime 1))(I:SourceStripIndex n):Set (SpaceTime (n+1)):=
  sourceFullStripObstacle D I∩sourceStripClosed I

lemma sourceFullStripObstacle_closed {n:ℕ}{D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)(I:SourceStripIndex n):
    IsClosed (sourceFullStripObstacle D I):=actualSourceScaledPeriodic_closed _ _ _ hD hX hT

lemma sourceCutStripObstacle_closed {n:ℕ}{D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)(I:SourceStripIndex n):
    IsClosed (sourceCutStripObstacle D I):=
  (sourceFullStripObstacle_closed hD hX hT I).inter (sourceStripClosed_closed I)

def sourceOpenBox (n:ℕ)(r:ℝ):Set (SpaceTime n):=
  {z|(∀i:Fin n,|z.1 i|<r)∧|timeValue z.2|<r}

lemma sourceOpenBox_open (n:ℕ)(r:ℝ):IsOpen (sourceOpenBox n r):=by
  have he:sourceOpenBox n r=(⋂i:Fin n,{z:SpaceTime n| |z.1 i|<r})∩{z| |timeValue z.2|<r}:=by
    ext z;simp [sourceOpenBox]
  rw [he]
  exact (isOpen_iInter_of_finite fun i=>isOpen_lt ((PiLp.continuous_apply 2 _ i).comp continuous_fst).abs continuous_const).inter
    (isOpen_lt (continuous_timeValue.comp continuous_snd).abs continuous_const)

def sourceBoundedRemainder {n:ℕ}(D:Set (SpaceTime 1)):Set (SpaceTime (n+1)):=
  sourceOpenBox (n+1) 1\(⋃I:SourceStripIndex n,sourceCutStripObstacle D I)

def sourceBoundedDomain {n:ℕ}(D:Set (SpaceTime 1)):Set (SpaceTime (n+1)):=
  connectedComponentIn (sourceBoundedRemainder D) (0,timeMake 0)

lemma sourceBoundedRemainder_central {n:ℕ}(D:Set (SpaceTime 1)):
    sourceOpenBox (n+1) (1/2)⊆sourceBoundedRemainder D:=by
  intro z hz
  refine ⟨⟨fun i=>(hz.1 i).trans (by norm_num),hz.2.trans (by norm_num)⟩,?_⟩
  intro h
  obtain ⟨I,hI⟩:=mem_iUnion.mp h
  have hNot:sourceStripBase I.2.1≤|sourceStripCoordinate I z|:=
    sourceStripInterval_noncentral _ _ hI.2
  have hSmall:|sourceStripCoordinate I z|<1/2:=by
    rcases I with ⟨b,j,i⟩
    cases i with
    | none=>exact hz.2
    | some i=>exact hz.1 i
  linarith [(sourceStripBase_bounds I.2.1).1]

end Caloric.Actual
