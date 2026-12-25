import R210.ActualDyadicPairs
import R210.ActualArcPackets
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2300000

def fineCenter {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):ℝ:=gridLeft (fineH m) (fineIndex m i)+fineH m/2
def activeFine {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):Prop:=
  fineValid m i∧|fineCenter m i|≤99/100
def groupActive {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):Set (FineLabel j):=
  {i|activeFine m i∧blockIndex m i=k}

lemma fineCenter_close {j:ℕ} (m:ScaleLabel j) (i:FineLabel j) {x:ℝ} (hx:x∈gridCell (fineH m) (fineIndex m i)):
    |x-fineCenter m i|≤fineH m/2:=by
  change gridLeft (fineH m) (fineIndex m i)<x∧x≤gridRight (fineH m) (fineIndex m i) at hx
  unfold fineCenter gridLeft gridRight at *
  exact abs_le.mpr ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩

lemma fineCenter_separated {j:ℕ} (m:ScaleLabel j) {i k:FineLabel j}
    (hi:fineValid m i) (hk:fineValid m k) (hij:i≠k):
    fineH m≤|fineCenter m i-fineCenter m k|:=by
  have hh:=fineH_pos m
  have hidx:fineIndex m i≠fineIndex m k:=fun H=>hij (fine_index_inj m i k hi hk H)
  unfold fineCenter gridLeft
  rcases lt_or_gt_of_ne hidx with H|H
  · have HC:(fineIndex m i:ℝ)+1 ≤ fineIndex m k:=by exact_mod_cast H
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le])]
    nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le]
  · have HC:(fineIndex m k:ℝ)+1 ≤ fineIndex m i:=by exact_mod_cast H
    rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le])]
    nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le]

lemma upperArc_large {t:ℝ} (ht:|t|≤99/100):1/10≤R210.upperArc t:=by
  have H:0≤1-t^2:=by nlinarith [sq_abs t,abs_nonneg t]
  have hS:0≤R210.upperArc t:=Real.sqrt_nonneg _
  have hSq:(R210.upperArc t)^2=1-t^2:=Real.sq_sqrt H
  nlinarith [sq_abs t,abs_nonneg t]

lemma upperArc_le_one {t:ℝ}:R210.upperArc t≤1:=by unfold R210.upperArc;exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t] :1-t^2≤1)).trans_eq Real.sqrt_one

lemma arcSlope_bound {t:ℝ} (ht:|t|≤99/100):|(-t/R210.upperArc t)|≤10:=by
  have hb:0<R210.upperArc t:=lt_of_lt_of_le (by norm_num) (upperArc_large ht)
  rw [abs_div,abs_neg,abs_of_pos hb]
  exact (div_le_iff₀ hb).mpr (by linarith [upperArc_large ht])

lemma slope_lipschitz {t u:ℝ} (ht:|t|≤99/100) (hu:|u|≤99/100):
    |t/R210.upperArc t-u/R210.upperArc u|≤1010*|t-u|:=by
  let a:=R210.upperArc t
  let b:=R210.upperArc u
  have ha:1/10≤a:=upperArc_large ht
  have hb:1/10≤b:=upperArc_large hu
  have ha0:0<a:=by linarith
  have hb0:0<b:=by linarith
  have ha2:a^2=1-t^2:=Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])
  have hb2:b^2=1-u^2:=Real.sq_sqrt (by nlinarith [sq_abs u,abs_nonneg u])
  have H:|a-b|≤10*|t-u|:=by
    have H1:|a-b| * (a+b)=|u-t| * |u+t|:=by
      rw [←abs_of_nonneg (show 0≤a+b by linarith),←abs_mul,←abs_mul]
      congr 1;linarith [ha2,hb2]
    have H2:|u+t|≤2:=(abs_add _ _).trans (by linarith)
    rw [abs_sub_comm u t] at H1
    have H3:=mul_le_mul_of_nonneg_left (show 1/5≤a+b by linarith) (abs_nonneg (a-b))
    have H4:=mul_le_mul_of_nonneg_left H2 (abs_nonneg (t-u))
    nlinarith
  have H1:|t-u|/a≤10*|t-u|:=(div_le_iff₀ ha0).mpr (by nlinarith [mul_nonneg (abs_nonneg (t-u)) (show 0≤10*a-1 by linarith)])
  have Hab:1/100≤a*b:=by nlinarith [mul_nonneg (show 0≤a-1/10 by linarith) (show 0≤b-1/10 by linarith)]
  have H2:|u*(b-a)/(a*b)|≤1000*|t-u|:=by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos ha0 hb0),abs_sub_comm b a]
    apply (div_le_iff₀ (mul_pos ha0 hb0)).mpr
    have H0:=mul_le_mul (show |u|≤1 by linarith) H (abs_nonneg _) (by norm_num:0≤(1:ℝ))
    have H3:=mul_le_mul_of_nonneg_left Hab (show 0≤1000*|t-u| by positivity)
    linarith
  change |t/a-u/b|≤_
  rw [show t/a-u/b=(t-u)/a+u*(b-a)/(a*b) by field_simp;ring]
  refine (abs_add _ _).trans ?_
  rw [abs_div,abs_of_pos ha0]
  linarith

/-- Same coarse block implies actual fine-center distance at most Dδ,
including the padded index convention. -/
lemma same_block_center_close {j:ℕ} (m:ScaleLabel j) (i k:FineLabel j) (hi:fineValid m i) (hk:fineValid m k)
    (H:blockIndex m i=blockIndex m k):
    |fineCenter m i-fineCenter m k|≤dyadicD m*coarseH j:=by
  let D:=refineCount m
  have hD:0<D:=refineCount_pos m
  have Hq:i.1.val/D=k.1.val/D:=congrArg Fin.val H
  have H1:=Nat.mod_add_div i.1.val D
  have H2:=Nat.mod_add_div k.1.val D
  have Hmod1:=Nat.mod_lt i.1.val hD
  have Hmod2:=Nat.mod_lt k.1.val hD
  have HI:i.2.val<D:=hi
  have HK:k.2.val<D:=hk
  -- It suffices to count the whole D-by-D block in fine index units.
  have H1':fineIndex m i<(i.1.val/D+1)*D^2:=by
    unfold fineIndex
    have H3:i.1.val<(i.1.val/D+1)*D:=by rw [Nat.add_mul,one_mul,Nat.mul_comm _ D];omega
    have H4:=Nat.mul_le_mul_right D (show i.1.val+1≤(i.1.val/D+1)*D by omega)
    rw [Nat.add_mul,one_mul] at H4
    rw [pow_two,←Nat.mul_assoc]
    change i.1.val*D+i.2.val<_
    omega
  have H2':fineIndex m k<(k.1.val/D+1)*D^2:=by
    unfold fineIndex
    have H3:k.1.val<(k.1.val/D+1)*D:=by rw [Nat.add_mul,one_mul,Nat.mul_comm _ D];omega
    have H4:=Nat.mul_le_mul_right D (show k.1.val+1≤(k.1.val/D+1)*D by omega)
    rw [Nat.add_mul,one_mul] at H4
    rw [pow_two,←Nat.mul_assoc]
    change k.1.val*D+k.2.val<_
    omega
  have Hlo (l:FineLabel j): l.1.val/D*D^2≤fineIndex m l:=by
    unfold fineIndex
    rw [pow_two,←Nat.mul_assoc]
    change l.1.val/D*D*D≤l.1.val*D+l.2.val
    have H:=Nat.mul_le_mul_right D (Nat.div_mul_le_self l.1.val D)
    omega
  have Hdiff:|(fineIndex m i:ℝ)-fineIndex m k|≤(D:ℝ)^2:=by
    have H3:=Hlo i
    have H4:=Hlo k
    rw [Hq] at H1' H3
    rw [Nat.add_mul,one_mul] at H1' H2'
    have HA:fineIndex m i≤fineIndex m k+D^2:=by omega
    have HB:fineIndex m k≤fineIndex m i+D^2:=by omega
    have HA':(fineIndex m i:ℝ)≤(fineIndex m k:ℝ)+(D:ℝ)^2:=by exact_mod_cast HA
    have HB':(fineIndex m k:ℝ)≤(fineIndex m i:ℝ)+(D:ℝ)^2:=by exact_mod_cast HB
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hEq:(D:ℝ)=dyadicD m:=by unfold D refineCount dyadicD;norm_num
  unfold fineCenter gridLeft
  rw [show -1+(fineIndex m i:ℝ)*fineH m+fineH m/2-(-1+(fineIndex m k:ℝ)*fineH m+fineH m/2)=
    ((fineIndex m i:ℝ)-fineIndex m k)*fineH m by ring,abs_mul,abs_of_pos (fineH_pos m)]
  refine (mul_le_mul_of_nonneg_right Hdiff (fineH_pos m).le).trans_eq ?_
  unfold fineH
  rw [hEq]
  field_simp [show (refineCount m:ℝ)≠0 by exact_mod_cast hD.ne',←hEq]
  ring

end
end R210.Actual
