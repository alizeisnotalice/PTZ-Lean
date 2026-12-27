import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace PlanarFourier.OST
open Set Metric MeasureTheory Filter Real Function
open scoped ENNReal Classical Topology
noncomputable section

def maxBadBall (F:Set ℝ)(lam:ℝ)(z:ℝ×ℝ):Prop:=
  0<z.2 ∧ ENNReal.ofReal (lam*(2*z.2))<volume (F∩closedBall z.1 z.2)

def fullMaxBad (F:Set ℝ)(lam:ℝ):Set ℝ:=
  ⋃ z:{p:ℝ×ℝ // maxBadBall F lam p},ball z.val.1 z.val.2

lemma fullMaxBad_open (F:Set ℝ)(lam:ℝ):IsOpen (fullMaxBad F lam):=
  isOpen_iUnion (fun _=>isOpen_ball)

/-- Good point also controls closed intervals containing it,
including intervals whose endpoints are good. -/
theorem good_closedBall_bound {F:Set ℝ}{lam c r x:ℝ}(hlam:0<lam)(hr:0<r)
    (hx:x∈closedBall c r)(hgood:x∉fullMaxBad F lam):
    volume (F∩closedBall c r)≤ENNReal.ofReal (lam*(2*r)):=by
  by_contra! hn
  have hex : ∃ ε>0,ENNReal.ofReal (lam*(2*(r+ε)))<volume (F∩closedBall c r):=by
    have hcont:ContinuousAt (fun ε:ℝ=>ENNReal.ofReal (lam*(2*(r+ε)))) 0:=
      (ENNReal.continuous_ofReal.comp (by fun_prop:Continuous (fun ε:ℝ=>lam*(2*(r+ε))))).continuousAt
    have he : ENNReal.ofReal (lam*(2*(r+0)))<volume (F∩closedBall c r):=by simpa using hn
    have hev:=hcont.eventually_lt_const he
    have hray : ∃ ε>0,ENNReal.ofReal (lam*(2*(r+ε)))<volume (F∩closedBall c r):=by
      letI : NeBot (𝓝[>] (0:ℝ)):=inferInstance
      have hp : ∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),0<ε:=self_mem_nhdsWithin
      obtain ⟨ε,hε,hpos⟩:=((hev.filter_mono nhdsWithin_le_nhds).and hp).exists
      exact ⟨ε,hpos,hε⟩
    exact hray
  obtain ⟨ε,hε,hlt⟩:=hex
  have hbad:maxBadBall F lam (c,r+ε):=by
    change 0<r+ε ∧ ENNReal.ofReal (lam*(2*(r+ε)))<volume (F∩closedBall c (r+ε))
    exact ⟨by linarith,hlt.trans_le (measure_mono
      (inter_subset_inter_right _ (closedBall_subset_closedBall (show r≤r+ε by linarith))))⟩
  have hmem:x∈ball c (r+ε):=by
    change dist x c<r+ε
    change dist x c≤r at hx
    exact lt_of_le_of_lt hx (by linarith)
  exact hgood (mem_iUnion.mpr ⟨⟨(c,r+ε),hbad⟩,hmem⟩)

/-- Actual all-interval weak (1,1) maximal exceptional set. The
constant 5 is harmless in the two-restricted-exponent application. -/
theorem fullMaxBad_measure {F:Set ℝ}{lam:ℝ}(hF:volume F≠∞)(hlam:0<lam):
    volume (fullMaxBad F lam)≤ENNReal.ofReal (5/lam)*volume F:=by
  let A:={z:ℝ×ℝ | maxBadBall F lam z}
  let c (z:ℝ×ℝ):ℝ:=z.1
  let r (z:ℝ×ℝ):ℝ:=z.2
  let B:ℝ:=(volume F).toReal/(2*lam)
  have hR (z:ℝ×ℝ)(hz:z∈A):r z≤B:=by
    have hp:0<r z:=hz.1
    have h:=hz.2.le.trans (measure_mono inter_subset_left)
    have hh:=ENNReal.toReal_mono hF h
    rw [ENNReal.toReal_ofReal (mul_nonneg hlam.le (mul_nonneg (by norm_num) hp.le))] at hh
    unfold B r at *
    exact (le_div_iff₀ (by positivity:0<2*lam)).mpr (by linarith)
  obtain ⟨U,hU,hDis,hCover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    A c r B hR 5 (by norm_num)
  have hpos (z:U):0<r z.val:=(hU z.property).1
  have hcount:U.Countable:=hDis.countable_of_nonempty_interior
    (fun z hz=>⟨c z,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (hU hz).1)⟩)
  letI : Countable U:=hcount.to_subtype
  have hcover:fullMaxBad F lam⊆⋃ z:U,closedBall (c z.val) (5*r z.val):=by
    intro x hx
    obtain ⟨z,hz⟩:=mem_iUnion.mp hx
    have hzz:z.val∈A:=z.property
    obtain ⟨y,hy,he⟩:=hCover z.val hzz
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,he (ball_subset_closedBall hz)⟩
  have hd:Pairwise (Disjoint on (fun z:U=>F∩closedBall (c z.val) (r z.val))):=by
    intro z w hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hDis z.property w.property (fun he=>hne (Subtype.ext he))) hx.2 hy.2
  have hterm (z:U):volume (closedBall (c z.val) (5*r z.val))≤
      ENNReal.ofReal (5/lam)*volume (F∩closedBall (c z.val) (r z.val)):=by
    have h := (hU z.property).2.le
    rw [Real.volume_closedBall]
    calc
      _=ENNReal.ofReal (5/lam)*ENNReal.ofReal (lam*(2*r z.val)):=by
        rw [←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp [hlam.ne'];ring
      _≤_:=mul_le_mul_left' h _
  -- F need not be Borel in the weak bound: use measurable envelope
  -- or specialize to Borel F below. This theorem uses Borel F in
  -- all subsequent actual applications.
  calc
    _≤volume (⋃ z:U,closedBall (c z.val) (5*r z.val)):=measure_mono hcover
    _≤∑' z:U,volume (closedBall (c z.val) (5*r z.val)):=measure_iUnion_le _
    _≤∑' z:U,ENNReal.ofReal (5/lam)*volume (F∩closedBall (c z.val) (r z.val)):=ENNReal.tsum_le_tsum hterm
    _≤_:=by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul_left'
      -- Use disjoint closedBalls to compare actual restricted
      -- outer measure even for nonmeasurable F.
      let μ:=volume.restrict F
      have hEq (z:U):μ (closedBall (c z.val) (r z.val))=volume (F∩closedBall (c z.val) (r z.val)):=by
        rw [Measure.restrict_apply measurableSet_closedBall,inter_comm]
      simp_rw [←hEq]
      have hd' : Pairwise (Disjoint on (fun z:U=>closedBall (c z.val) (r z.val))):=by
        intro z w hne
        exact hDis z.property w.property (fun he=>hne (Subtype.ext he))
      rw [←measure_iUnion hd' (fun _=>measurableSet_closedBall)]
      exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ F)

theorem good_interval_bound {F:Set ℝ}{lam x a b:ℝ}(hlam:0<lam)(hab:a<b)
    (hx:x∈Icc a b)(hgood:x∉fullMaxBad F lam):
    volume (F∩Icc a b)≤ENNReal.ofReal (lam*(b-a)):=by
  have hEq:closedBall ((a+b)/2) ((b-a)/2)=Icc a b:=by
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> ring
  have h:=good_closedBall_bound hlam (show 0<(b-a)/2 by linarith) (by rw [hEq];exact hx) hgood
  simpa only [hEq,show 2*((b-a)/2)=b-a by ring] using h

end
end PlanarFourier.OST
