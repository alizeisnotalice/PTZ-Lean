import R210.ActualArcCount
import R210.StrongCurvature
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2400000
lemma ArcCells.pair_separation_square {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0≤δ) (hC:0≤C) {z x y x' y':Plane} {i j k l:Fin M}
    (hx:x∈E.cell i) (hy:y∈E.cell j) (hx':x'∈E.cell k) (hy':y'∈E.cell l)
    (h:x+y=z) (h':x'+y'=z):
    |(|x 0-y 0|)^2/4-(|x' 0-y' 0|)^2/4|≤4*C*δ^2:=by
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
  have hvbound:|v^2-v'^2|≤4*C*δ^2:=by
    have H:=R210.arc_curvature_overlap_sq (s:=s) (v:=v) (v':=v') (ζ₂:=z 1) (C:=2*C) (δ:=δ) hv hv' (by positivity) hδ
    have A:(s+v)^2<1∧(s-v)^2<1∧ |R210.upperArc (s+v)+R210.upperArc (s-v)-z 1|≤2*C*δ^2:=by
      rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact E.x_sq hx,by rw [←hb];exact E.x_sq hy,by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact E.x_sq hy,by rw [←ha];exact E.x_sq hx,by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA⟩
    have A':(s+v')^2<1∧(s-v')^2<1∧ |R210.upperArc (s+v')+R210.upperArc (s-v')-z 1|≤2*C*δ^2:=by
      rcases Hside' with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact E.x_sq hx',by rw [←hb];exact E.x_sq hy',by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact E.x_sq hy',by rw [←ha];exact E.x_sq hx',by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA'⟩
    convert H A.1 A.2.1 A'.1 A'.2.1 A.2.2 A'.2.2 using 2 <;> ring
  convert hvbound using 2 <;> unfold v v' <;> ring

lemma ArcCells.pair_positions_sep {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0≤δ) (hC:0≤C) {z x y x' y':Plane} {i j k l:Fin M}
    (hx:x∈E.cell i) (hy:y∈E.cell j) (hx':x'∈E.cell k) (hy':y'∈E.cell l)
    (h:x+y=z) (h':x'+y'=z) {S:ℝ} (hS:0<S) (hSep:S≤|x 0-y 0|):
    (|x 0-x' 0|≤(8*C*δ^2/S) ∧ |y 0-y' 0|≤(8*C*δ^2/S)) ∨
      (|x 0-y' 0|≤(8*C*δ^2/S) ∧ |y 0-x' 0|≤(8*C*δ^2/S)):=by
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
  have hvbound:|v-v'|≤8*C*δ^2/S:=by
    have H:=E.pair_separation_square hδ hC hx hy hx' hy' h h'
    have he:|v^2-v'^2|≤4*C*δ^2:=by
      convert H using 2 <;> unfold v v' <;> ring
    rw [show v^2-v'^2=(v-v')*(v+v') by ring,abs_mul,abs_of_nonneg (add_nonneg hv hv')] at he
    have hS':S/2≤v+v':=by unfold v;linarith
    have H':|v-v'| * (S/2)≤4*C*δ^2:=(mul_le_mul_of_nonneg_left hS' (abs_nonneg _)).trans he
    apply (le_div_iff₀ hS).mpr
    nlinarith
  have hPlus:|s+v-(s+v')|≤(8*C*δ^2/S):=by
    rw [show s+v-(s+v')=v-v' by ring];exact hvbound
  have hMinus:|s-v-(s-v')|≤(8*C*δ^2/S):=by
    rw [show s-v-(s-v')= -(v-v') by ring,abs_neg];exact hvbound
  rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases Hside' with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩

end
end R210.Actual
