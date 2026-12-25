import R17.GeneralArbitraryBand
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I0:Type*} [Nonempty I0] {F:I0→GeneralPair d B ρ δ} {J:Set ℝ}

def prefixRadii (s:ℕ→GeneralParameter F J) (n:ℕ):Finset ℝ:=
  (Finset.range (n+1)).image fun j=>(s j).r

lemma prefixRadii_nonempty (s:ℕ→GeneralParameter F J) (n:ℕ):
    (prefixRadii s n).Nonempty:=⟨(s 0).r,Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩

def prefixLo (s:ℕ→GeneralParameter F J) (n:ℕ):ℝ:=(prefixRadii s n).min' (prefixRadii_nonempty s n)
def prefixHi (s:ℕ→GeneralParameter F J) (n:ℕ):ℝ:=(prefixRadii s n).max' (prefixRadii_nonempty s n)

lemma prefixLo_mem (s:ℕ→GeneralParameter F J) (n:ℕ):prefixLo s n∈J:=by
  obtain ⟨j,_,he⟩:=Finset.mem_image.mp (Finset.min'_mem (prefixRadii s n) (prefixRadii_nonempty s n))
  rw [prefixLo,←he]
  exact (s j).hr

lemma prefixHi_mem (s:ℕ→GeneralParameter F J) (n:ℕ):prefixHi s n∈J:=by
  obtain ⟨j,_,he⟩:=Finset.mem_image.mp (Finset.max'_mem (prefixRadii s n) (prefixRadii_nonempty s n))
  rw [prefixHi,←he]
  exact (s j).hr

lemma prefixRadius_mem (s:ℕ→GeneralParameter F J) {i n:ℕ}(hi:i≤n):
    (s i).r∈Set.Icc (prefixLo s n) (prefixHi s n):=by
  have h:(s i).r∈prefixRadii s n:=Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  exact ⟨Finset.min'_le _ _ h,Finset.le_max' _ _ h⟩

lemma prefixLo_le_hi (s:ℕ→GeneralParameter F J) (n:ℕ):prefixLo s n≤prefixHi s n:=
  (prefixRadius_mem s (show 0≤n from Nat.zero_le _)).1.trans
    (prefixRadius_mem s (show 0≤n from Nat.zero_le _)).2

lemma prefixRadius_interval_sub (s:ℕ→GeneralParameter F J) (hJ:OrdConnected J) (n:ℕ):
    Set.Icc (prefixLo s n) (prefixHi s n)⊆J:=
  hJ.out (prefixLo_mem s n) (prefixHi_mem s n)

lemma prefixRadii_mono (s:ℕ→GeneralParameter F J):Monotone (prefixRadii s):=by
  intro n m hnm r hr
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hr
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),rfl⟩

lemma prefixInterval_mono (s:ℕ→GeneralParameter F J):
    Monotone (fun n=>Set.Icc (prefixLo s n) (prefixHi s n)):=by
  intro n m hnm r hr
  have H:=prefixRadii_mono s hnm
  have hlo:prefixLo s m≤prefixLo s n:=Finset.min'_le _ _ (H (Finset.min'_mem _ _))
  have hhi:prefixHi s n≤prefixHi s m:=Finset.le_max' _ _ (H (Finset.max'_mem _ _))
  exact ⟨hlo.trans hr.1,hr.2.trans hhi⟩

def prefixFamily (s:ℕ→GeneralParameter F J) (n:ℕ):Fin (n+1)→GeneralPair d B ρ δ:=
  fun i=>F (s i.val).i

def prefixBand (s:ℕ→GeneralParameter F J) (g:X d→ℝ) (n:ℕ):X d→ℝ:=
  generalBand (prefixFamily s n) g (Set.Icc (prefixLo s n) (prefixHi s n))

lemma prefixBand_parameter_lift (s:ℕ→GeneralParameter F J) (hJ:OrdConnected J) (n:ℕ)
    (p:GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n))):
    ∃q:GeneralParameter F J,∀g x,generalParameterValue (prefixFamily s n) g x p=generalParameterValue F g x q:=by
  exact ⟨⟨(s p.i.val).i,p.r,prefixRadius_interval_sub s hJ n p.hr,p.b,p.hb⟩,fun _ _=>rfl⟩

lemma prefixBand_parameter_mono (s:ℕ→GeneralParameter F J) {n m:ℕ}(hnm:n ≤ m)
    (p:GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n))):
    ∃q:GeneralParameter (prefixFamily s m) (Set.Icc (prefixLo s m) (prefixHi s m)),
      ∀g x,generalParameterValue (prefixFamily s n) g x p=generalParameterValue (prefixFamily s m) g x q:=by
  let i:Fin (m+1):=⟨p.i.val,by have h:=p.i.isLt;omega⟩
  exact ⟨⟨i,p.r,prefixInterval_mono s hnm p.hr,p.b,p.hb⟩,fun _ _=>rfl⟩

lemma prefixBand_mono (s:ℕ→GeneralParameter F J) (hρ:0≤ρ) {g:X d→ℝ}
    (hg:Integrable g volume)(hJp:∀r∈J,0<r)(x:X d):
    Monotone (fun n=>prefixBand s g n x):=by
  intro n m hnm
  letI:Nonempty (GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n))):=
    generalParameter_nonempty _ hρ ⟨_,le_rfl,prefixLo_le_hi s n⟩
  have hB:=generalBand_value_bddAbove (prefixFamily s m) hg (hJp _ (prefixLo_mem s m))
    (J:=Set.Icc (prefixLo s m) (prefixHi s m)) (fun r hr=>hr.1) x
  unfold prefixBand generalBand
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,hq⟩:=prefixBand_parameter_mono s hnm p
  exact (le_of_eq (hq g x)).trans (le_csSup hB (Set.mem_range_self q))

lemma prefixBand_le_generalBand (s:ℕ→GeneralParameter F J) (hρ:0≤ρ)
    (hJ:OrdConnected J) {g:X d→ℝ}(hg:Integrable g volume)(hJp:∀r∈J,0<r)(x:X d)
    (hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤)(n:ℕ):
    prefixBand s g n x≤generalBand F g J x:=by
  letI:Nonempty (GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n))):=
    generalParameter_nonempty _ hρ ⟨_,le_rfl,prefixLo_le_hi s n⟩
  have hB:BddAbove (Set.range (generalParameterValue F g x (J:=J))):=by
    refine ⟨generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x,?_⟩
    rintro _ ⟨q,rfl⟩
    exact (le_abs_self _).trans (generalParameterValue_abs_le_max F hg hJp x q hM)
  unfold prefixBand generalBand
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,hq⟩:=prefixBand_parameter_lift s hJ n p
  exact (le_of_eq (hq g x)).trans (le_csSup hB (Set.mem_range_self q))

lemma prefixBand_ge_sample (s:ℕ→GeneralParameter F J) {g:X d→ℝ}(hg:Integrable g volume)
    (hJp:∀r∈J,0<r)(x:X d){i n:ℕ}(hi:i≤n):
    generalParameterValue F g x (s i)≤prefixBand s g n x:=by
  have hB:=generalBand_value_bddAbove (prefixFamily s n) hg (hJp _ (prefixLo_mem s n))
    (J:=Set.Icc (prefixLo s n) (prefixHi s n)) (fun r hr=>hr.1) x
  let p:GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n)):=
    ⟨⟨i,by omega⟩,(s i).r,prefixRadius_mem s hi,(s i).b,(s i).hb⟩
  exact le_csSup hB (Set.mem_range_self p)

/-- Monotone true prefix maxima, not a fixed artificial finite grid,
converge to the actual signed source operator at every finite point. -/
theorem prefixBand_tendsto (s:ℕ→GeneralParameter F J) (hρ:0≤ρ) (hJn:J.Nonempty)
    (hJ:OrdConnected J) (hJp:∀r∈J,0<r)
    {g:X d→ℝ}(hg:Integrable g volume)
    (hs:∀x t,(∃p:GeneralParameter F J,t<generalParameterValue F g x p)→
      ∃n,t<generalParameterValue F g x (s n))
    (x:X d)(hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    Tendsto (fun n=>prefixBand s g n x) atTop (𝓝 (generalBand F g J x)):=by
  let V:=fun n=>prefixBand s g n x
  have HMono:Monotone V:=prefixBand_mono s hρ hg hJp x
  have HUp:∀n,V n≤generalBand F g J x:=prefixBand_le_generalBand s hρ hJ hg hJp x hM
  have hVB:BddAbove (range V):=⟨_,by rintro _ ⟨n,rfl⟩;exact HUp n⟩
  have hEq:(⨆n:ℕ,V n)=generalBand F g J x:=by
    apply le_antisymm (ciSup_le HUp)
    letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
    unfold generalBand
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    by_contra hn
    obtain ⟨k,hk⟩:=hs x (⨆n:ℕ,V n) ⟨p,lt_of_not_ge hn⟩
    exact (not_lt_of_ge (le_ciSup hVB k)) (hk.trans_le (prefixBand_ge_sample s hg hJp x (le_refl k)))
  rw [←hEq]
  exact tendsto_atTop_ciSup HMono hVB
end
end R17
