import Caloric.ActualGoodScaleReturn
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Actual sparse old-onset survivor count, counting distinct physical
onsets rather than summing all older levels at each scale. At most ONE
new onset can be assigned to each old retained interval. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter Real Function
set_option maxHeartbeats 1500000

def onsetBad (v:ℕ→ℤ→ℝ)(h:ℕ→ℝ)(m:ℕ)(t:ℝ):Prop:=
  ∃ i<m,∃j:ℤ,v i j∈Icc t (t+h m)

def badTimeStage (v:ℕ→ℤ→ℝ)(h:ℕ→ℝ)(L U:ℝ)(m0 m:ℕ):Set ℝ:=
  {t|t∈Icc L U∧∀k,m0≤k→k≤m→ onsetBad v h k t}

def retainedOnsets (v:ℕ→ℤ→ℝ)(h:ℕ→ℝ)(L U:ℝ)(m0 m:ℕ):Set ℝ:=
  {a|∃i<m,∃j:ℤ,a=v i j∧∃t∈badTimeStage v h L U m0 m,a∈Icc t (t+h m)}

theorem badTimeStage_antitone (v:ℕ→ℤ→ℝ)(h:ℕ→ℝ)(L U:ℝ)(m0:ℕ):
    Antitone (badTimeStage v h L U m0):=by
  intro m n hmn t ht
  exact ⟨ht.1,fun k hk hkm=>ht.2 k hk (hkm.trans hmn)⟩

theorem retainedOnsets_cover {v:ℕ→ℤ→ℝ}{h:ℕ→ℝ}{L U:ℝ}{m0 m:ℕ}(hm:m0≤m):
    badTimeStage v h L U m0 m⊆⋃a∈retainedOnsets v h L U m0 m,Icc (a-h m) a:=by
  intro t ht
  obtain ⟨i,hi,j,hj⟩:=ht.2 m hm le_rfl
  refine mem_iUnion.2 ⟨v i j,mem_iUnion.2 ⟨⟨i,hi,j,rfl,t,ht,hj⟩,?_⟩⟩
  exact ⟨by linarith [hj.2],hj.1⟩

theorem separated_real_bounded_finite {S:Set ℝ}{d L U:ℝ}(hd:0<d)
    (hB:S⊆Icc L U)(hSep:∀x∈S,∀y∈S,x<y→d≤y-x):S.Finite:=by
  let f(x:ℝ):ℤ:=⌊x/d⌋
  apply (finite_Icc (f L) (f U)).of_injOn (f:=f)
  · intro x hx
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (hB hx).1 hd.le),
      Int.floor_mono (div_le_div_of_nonneg_right (hB hx).2 hd.le)⟩
  · intro x hx y hy he
    by_contra hne
    have h1:=Int.floor_le (x/d)
    have h2:=Int.lt_floor_add_one (x/d)
    have h3:=Int.floor_le (y/d)
    have h4:=Int.lt_floor_add_one (y/d)
    change ⌊x/d⌋=⌊y/d⌋ at he
    rw [he] at h1 h2
    rcases lt_or_gt_of_ne hne with hxy|hyx
    · have h:=hSep x hx y hy hxy
      have hR:y/d-x/d<1:=by linarith
      rw [←sub_div] at hR
      exact (not_lt_of_ge h) (by simpa using (div_lt_iff₀ hd).1 hR)
    · have h:=hSep y hy x hx hyx
      have hR:x/d-y/d<1:=by linarith
      rw [←sub_div] at hR
      exact (not_lt_of_ge h) (by simpa using (div_lt_iff₀ hd).1 hR)

theorem separated_onset_range {v:ℤ→ℝ}{d:ℝ}(hd:0<d)
    (hSep:∀i j:ℤ,i<j→d≤v j-v i):
    ∀x∈range v,∀y∈range v,x<y→d≤y-x:=by
  rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ hxy
  apply hSep
  by_contra! hij
  rcases eq_or_lt_of_le hij with he|hlt
  · subst j;exact (lt_irrefl _) hxy
  · linarith [hSep j i hlt]

theorem retainedOnsets_finite {v:ℕ→ℤ→ℝ}{h d:ℕ→ℝ}{L U:ℝ}{m0 m:ℕ}
    (hd:∀i,0<d i)(hSep:∀i j k,j<k→d i≤v i k-v i j):
    (retainedOnsets v h L U m0 m).Finite:=by
  let S(i:Fin m):Set ℝ:=range (v i)∩Icc L (U+h m)
  have hF(i:Fin m):(S i).Finite:=separated_real_bounded_finite (hd _) inter_subset_right
    (fun x hx y hy hxy=>separated_onset_range (hd _) (hSep _) x hx.1 y hy.1 hxy)
  apply (finite_iUnion hF).subset
  rintro a ⟨i,hi,j,rfl,t,ht,ha⟩
  exact mem_iUnion.2 ⟨⟨i,hi⟩,⟨mem_range_self _,⟨ht.1.1.trans ha.1,by linarith [ht.1.2,ha.2]⟩⟩⟩

def newOnsetCandidates (v:ℕ→ℤ→ℝ)(h:ℕ→ℝ)(m:ℕ)(a:ℝ):Set ℝ:=
  range (v m)∩Icc (a-h m) (a+h (m+1))

theorem newOnsetCandidates_card {v:ℕ→ℤ→ℝ}{h d:ℕ→ℝ}{m:ℕ}
    (hd:0<d m)(hSep:∀j k,j<k→d m≤v m k-v m j)
    (hWidth:h m+h (m+1)<d m)(a:ℝ):
    (newOnsetCandidates v h m a).encard≤1:=by
  apply encard_le_one_iff.2
  intro x y hx hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · linarith [separated_onset_range hd hSep x hx.1 y hy.1 hxy,hx.2.1,hy.2.2]
  · linarith [separated_onset_range hd hSep y hy.1 x hx.1 hyx,hy.2.1,hx.2.2]

theorem retainedOnsets_succ_subset {v:ℕ→ℤ→ℝ}{h:ℕ→ℝ}{L U:ℝ}{m0 m:ℕ}
    (hm:m0≤m)(hMono:h (m+1)≤h m):
    retainedOnsets v h L U m0 (m+1)⊆
      retainedOnsets v h L U m0 m∪
        ⋃a∈retainedOnsets v h L U m0 m,newOnsetCandidates v h m a:=by
  rintro a' ⟨i,hi,j,rfl,t,ht,hj⟩
  have ht':t∈badTimeStage v h L U m0 m:=
    badTimeStage_antitone v h L U m0 (Nat.le_succ m) ht
  by_cases hi':i<m
  · exact Or.inl ⟨i,hi',j,rfl,t,ht',⟨hj.1,by linarith [hj.2]⟩⟩
  · have hei:i=m:=by omega
    subst i
    obtain ⟨k,hk,p,hp⟩:=ht'.2 m hm le_rfl
    let a:=v k p
    refine Or.inr (mem_iUnion.2 ⟨a,mem_iUnion.2 ⟨⟨k,hk,p,rfl,t,ht',hp⟩,?_⟩⟩)
    exact ⟨mem_range_self _,⟨by linarith [hp.2,hj.1],by linarith [hp.1,hj.2]⟩⟩

theorem retainedOnsets_succ_card {v:ℕ→ℤ→ℝ}{h d:ℕ→ℝ}{L U:ℝ}{m0 m:ℕ}
    (hm:m0≤m)(hd:∀i,0<d i)(hSep:∀i j k,j<k→d i≤v i k-v i j)
    (hMono:h (m+1)≤h m)(hWidth:h m+h (m+1)<d m):
    (retainedOnsets v h L U m0 (m+1)).encard≤2*(retainedOnsets v h L U m0 m).encard:=by
  let S:=retainedOnsets v h L U m0 m
  have hF:S.Finite:=retainedOnsets_finite hd hSep
  have hUnion:(⋃a∈S,newOnsetCandidates v h m a).encard≤S.encard:=by
    have hU:=hF.toFinset.set_encard_biUnion_le (newOnsetCandidates v h m)
    rw [Set.Finite.encard_eq_coe_toFinset_card hF]
    have hSum:∑a∈hF.toFinset,(newOnsetCandidates v h m a).encard≤(hF.toFinset.card:ℕ∞):=by
      calc
        _≤∑a∈hF.toFinset,(1:ℕ∞):=Finset.sum_le_sum fun a _=>newOnsetCandidates_card (hd m) (hSep m) hWidth a
        _=_:=by simp
    have hU':(⋃a∈S,newOnsetCandidates v h m a).encard≤
        ∑a∈hF.toFinset,(newOnsetCandidates v h m a).encard:=by
      simpa only [hF.mem_toFinset] using hU
    exact hU'.trans hSum
  calc
    _≤(S∪⋃a∈S,newOnsetCandidates v h m a).encard:=
      encard_mono (retainedOnsets_succ_subset hm hMono)
    _≤S.encard+(⋃a∈S,newOnsetCandidates v h m a).encard:=encard_union_le _ _
    _≤_:=by rw [two_mul];exact add_le_add le_rfl hUnion

theorem retainedOnsets_growth {v:ℕ→ℤ→ℝ}{h d:ℕ→ℝ}{L U:ℝ}{m0:ℕ}
    (hd:∀i,0<d i)(hSep:∀i j k,j<k→d i≤v i k-v i j)
    (hMono:Antitone h)(hWidth:∀m,h m+h (m+1)<d m):
    ∀k:ℕ,(retainedOnsets v h L U m0 (m0+k)).encard≤
      (2:ℕ∞)^k*(retainedOnsets v h L U m0 m0).encard:=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Nat.add_succ,pow_succ]
    calc
      _≤2*(retainedOnsets v h L U m0 (m0+k)).encard:=
        retainedOnsets_succ_card (Nat.le_add_right _ _) hd hSep (hMono (Nat.le_succ _)) (hWidth _)
      _≤2*((2:ℕ∞)^k*(retainedOnsets v h L U m0 m0).encard):=mul_le_mul_right ih _
      _=_:=by ring

end Caloric.Actual
