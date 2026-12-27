import R210.BoundaryLayer
import R210.ActualMultiplier
namespace R210.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2500000

/-- Actual arc cells (their ambient objects are subsets of the Euclidean
frequency plane, not the list of previously computed overlap counts). -/
structure ArcCells (M:ℕ) (δ b B C:ℝ) where
  left:Fin M→ℝ
  right:Fin M→ℝ
  hWidth:∀ i,b*δ≤right i-left i
  hWidth' :∀ i,right i-left i≤B*δ
  hDisjoint:∀ i j,i≠j→ right i≤left j∨ right j≤left i
  hLeft:∀ i,-1<left i
  hRight:∀ i,right i<1
  cell:Fin M→Set Plane
  hCell:∀ i x,x∈cell i→ x 0∈Icc (left i) (right i)∧ |x 1-R210.upperArc (x 0)|≤C*δ^2

def ArcCells.center {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) (i:Fin M):ℝ:=(E.left i+E.right i)/2

lemma ArcCells.center_distance {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) (i j:Fin M) (hij:i≠j) (hbd:0≤b*δ):
    b*δ≤|E.center i-E.center j|:=by
  obtain h|h:=E.hDisjoint i j hij
  · rw [abs_of_nonpos (by unfold ArcCells.center;linarith [E.hWidth i,E.hWidth j])]
    unfold ArcCells.center;linarith [E.hWidth i,E.hWidth j]
  · rw [abs_of_nonneg (by unfold ArcCells.center;linarith [E.hWidth i,E.hWidth j])]
    unfold ArcCells.center;linarith [E.hWidth i,E.hWidth j]

lemma ArcCells.center_close {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) {i:Fin M} {x:Plane} (hx:x∈E.cell i):
    |E.center i-x 0|≤B*δ/2:=by
  obtain ⟨H,_⟩:=E.hCell _ _ hx
  unfold ArcCells.center
  exact abs_le.mpr ⟨by linarith [H.1,H.2,E.hWidth' i],by linarith [H.1,H.2,E.hWidth' i]⟩

lemma ArcCells.x_sq {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) {i:Fin M} {x:Plane} (hx:x∈E.cell i):
    (x 0)^2<1:=by
  have H:= (E.hCell _ _ hx).1
  have hL:=E.hLeft i
  have hR:=E.hRight i
  have h1:-1<x 0:=hL.trans_le H.1
  have h2:x 0<1:=H.2.trans_lt hR
  nlinarith [mul_pos (sub_pos.mpr h2) (by linarith:0<x 0+1)]

/-- Packing of separated centers in a bounded real window, using actual
Lebesgue measure of disjoint open intervals. -/
theorem separated_window_card {ι:Type*} [DecidableEq ι] (s:Finset ι) (r:ι→ℝ) {Δ W a:ℝ}
    (hΔ:0 < Δ) (hW:0≤W)
    (hsep:∀ i ∈ s,∀ j ∈ s,i≠j→ Δ≤|r i-r j|)
    (hw:∀ i ∈ s,|r i-a|≤W):
    (s.card:ℝ)*Δ≤2*W+Δ:=by
  let I:ι→Set ℝ:=fun i=>Ioo (r i-Δ/2) (r i+Δ/2)
  have hI:∀ i ∈ s,MeasurableSet (I i):=fun _ _=>measurableSet_Ioo
  have hD:s.toSet.PairwiseDisjoint I:=by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have h:=hsep i hi j hj hne
    change r i-Δ/2<x∧x<r i+Δ/2 at hxi
    change r j-Δ/2<x∧x<r j+Δ/2 at hxj
    rw [abs_sub_comm] at h
    have hlt:|r j-r i|<Δ:=abs_lt.mpr ⟨by linarith [hxi.1,hxi.2,hxj.1,hxj.2],by linarith [hxi.1,hxi.2,hxj.1,hxj.2]⟩
    linarith
  have hsub:(⋃ i∈s,I i)⊆Ioo (a-W-Δ/2) (a+W+Δ/2):=by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i,hi,hx⟩:=hx
    change r i-Δ/2<x∧x<r i+Δ/2 at hx
    have H:=abs_le.mp (hw i hi)
    exact ⟨by linarith [hx.1,H.1],by linarith [hx.2,H.2]⟩
  have H:=measure_mono (μ:=(volume:Measure ℝ)) hsub
  rw [measure_biUnion_finset hD hI] at H
  have hEach:∀ i,volume (I i)=ENNReal.ofReal Δ:=by intro i;rw [Real.volume_Ioo];congr 1;ring
  simp_rw [hEach,sum_const,nsmul_eq_mul] at H
  rw [Real.volume_Ioo] at H
  have hE:a+W+Δ/2-(a-W-Δ/2)=2*W+Δ:=by ring
  rw [hE,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)] at H
  exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp H

lemma ArcCells.pair_positions {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0≤δ) (hC:0≤C) {z x y x' y':Plane} {i j k l:Fin M}
    (hx:x∈E.cell i) (hy:y∈E.cell j) (hx':x'∈E.cell k) (hy':y'∈E.cell l)
    (h:x+y=z) (h':x'+y'=z):
    (|x 0-x' 0|≤Real.sqrt (4*C)*δ ∧ |y 0-y' 0|≤Real.sqrt (4*C)*δ) ∨
      (|x 0-y' 0|≤Real.sqrt (4*C)*δ ∧ |y 0-x' 0|≤Real.sqrt (4*C)*δ):=by
  let s:=z 0/2
  let v:=|x 0-y 0|/2
  let v':=|x' 0-y' 0|/2
  have h0:x 0+y 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h
  have h1:x 1+y 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h
  have h0':x' 0+y' 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h'
  have h1':x' 1+y' 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h'
  have Hside:(x 0=s+v∧y 0=s-v)∨(x 0=s-v∧y 0=s+v):=by
    by_cases h:y 0≤x 0
    · left;unfold s v;rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v;rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have Hside':(x' 0=s+v'∧y' 0=s-v')∨(x' 0=s-v'∧y' 0=s+v'):=by
    by_cases h:y' 0≤x' 0
    · left;unfold s v';rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v';rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have hh (a b:Plane) (ha:|a 1-R210.upperArc (a 0)|≤C*δ^2)
      (hb:|b 1-R210.upperArc (b 0)|≤C*δ^2) (h:b 1+a 1=z 1):
      |R210.upperArc (a 0)+R210.upperArc (b 0)-z 1|≤(2*C)*δ^2:=by
    rw [←h,show R210.upperArc (a 0)+R210.upperArc (b 0)-(b 1+a 1)=
      -(a 1-R210.upperArc (a 0))-(b 1-R210.upperArc (b 0)) by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg];linarith)
  have hA:=hh x y (E.hCell _ _ hx).2 (E.hCell _ _ hy).2 (by linarith)
  have hA':=hh x' y' (E.hCell _ _ hx').2 (E.hCell _ _ hy').2 (by linarith)
  have hv:0≤v:=by unfold v;positivity
  have hv':0≤v':=by unfold v';positivity
  have hvbound:|v-v'|≤Real.sqrt (4*C)*δ:=by
    have H:=R210.arc_curvature_overlap (s:=s) (v:=v) (v':=v') (ζ₂:=z 1) (C:=2*C) (δ:=δ) hv hv' (by positivity) hδ
    have A:(s+v)^2<1∧(s-v)^2<1∧ |R210.upperArc (s+v)+R210.upperArc (s-v)-z 1|≤2*C*δ^2:=by
      rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact E.x_sq hx,by rw [←hb];exact E.x_sq hy,by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact E.x_sq hy,by rw [←ha];exact E.x_sq hx,by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA⟩
    have A':(s+v')^2<1∧(s-v')^2<1∧ |R210.upperArc (s+v')+R210.upperArc (s-v')-z 1|≤2*C*δ^2:=by
      rcases Hside' with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact E.x_sq hx',by rw [←hb];exact E.x_sq hy',by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact E.x_sq hy',by rw [←ha];exact E.x_sq hx',by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA'⟩
    convert H A.1 A.2.1 A'.1 A'.2.1 A.2.2 A'.2.2 using 2 <;> ring
  have hPlus:|s+v-(s+v')|≤Real.sqrt (4*C)*δ:=by
    rw [show s+v-(s+v')=v-v' by ring];exact hvbound
  have hMinus:|s-v-(s-v')|≤Real.sqrt (4*C)*δ:=by
    rw [show s-v-(s-v')= -(v-v') by ring,abs_neg];exact hvbound
  rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases Hside' with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩

end
end R210.Actual
