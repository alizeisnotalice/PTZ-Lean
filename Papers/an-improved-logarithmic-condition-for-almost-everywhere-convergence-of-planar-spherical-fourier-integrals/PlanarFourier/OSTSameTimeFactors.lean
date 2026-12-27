import PlanarFourier.OSTEnergyPackets
namespace PlanarFourier.OST
open MeasureTheory Set Function
open scoped Classical BigOperators
noncomputable section

def tileSelect {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)(ξ:Fin (N+1)→ℝ→ℝ)(x:ℝ)(i:Fin N):Prop :=
  ξ i.castSucc x∈P.lowerBand ∧ ξ i.succ x∈P.highBand

def tileJumpFactor {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(x:ℝ):ℂ:=
  ∑i:Fin N,if tileSelect P ξ x i then a i x else 0

lemma tileSelect_measurable {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ){ξ:Fin (N+1)→ℝ→ℝ}
    (hξ:∀i,Measurable (ξ i))(i:Fin N):
    MeasurableSet {x:ℝ|tileSelect P ξ x i}:=
  (P.lowerCell.cell_measurable.preimage (hξ _)).inter
    ((upperSelector_measurable ρ P.freq).preimage (hξ _))
lemma tileJumpFactor_measurable {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i)):
    Measurable (tileJumpFactor P ξ a):=by
  unfold tileJumpFactor
  exact Finset.measurable_sum _ (fun i _=>Measurable.ite (tileSelect_measurable P hξ i) (ha i) measurable_const)

lemma lower_lt_high {ρ:TreeClass}(P:MultiTile ρ){u v:ℝ}
    (hu:u∈P.lowerBand)(hv:v∈P.highBand):u<v:=by
  have h₁:=lowerSelector_hi_le ρ P.freq hu
  have h₂:=upperSelector_lo_le ρ P.freq hv
  rw [P.freq.hi_eq_lo_add] at h₂
  linarith [P.freq.len_pos,h₁,h₂]

lemma tileSelect_unique {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)
    {ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}(hm:StrictMono (fun i=>ξ i x))
    {i j:Fin N}(hi:tileSelect P ξ x i)(hj:tileSelect P ξ x j):i=j:=by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hh:i.succ ≤ j.castSucc:=by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    exact (not_lt_of_ge (hm.monotone hh)) (lower_lt_high P hj.1 hi.2)
  · have hh:j.succ ≤ i.castSucc:=by exact_mod_cast (show j.val+1 ≤ i.val by omega)
    exact (not_lt_of_ge (hm.monotone hh)) (lower_lt_high P hi.1 hj.2)

lemma tileJumpFactor_eq {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{x:ℝ}(hm:StrictMono (fun i=>ξ i x))
    {i:Fin N}(hi:tileSelect P ξ x i):tileJumpFactor P ξ a x=a i x:=by
  unfold tileJumpFactor
  rw [Finset.sum_eq_single i,if_pos hi]
  · intro j _ hj
    exact if_neg (fun h=>hj (tileSelect_unique P hm h hi))
  · simp
lemma tileJumpFactor_zero {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{x:ℝ}
    (h:∀i,¬tileSelect P ξ x i):tileJumpFactor P ξ a x=0:=by
  unfold tileJumpFactor
  exact Finset.sum_eq_zero (fun i _=>if_neg (h i))

lemma tileJumpFactor_power {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{x:ℝ}(hm:StrictMono (fun i=>ξ i x))
    {q:ℝ}(hq:0<q):
    ‖tileJumpFactor P ξ a x‖^q=∑i:Fin N,if tileSelect P ξ x i then ‖a i x‖^q else 0:=by
  by_cases h:∃i,tileSelect P ξ x i
  · obtain ⟨i,hi⟩:=h
    rw [tileJumpFactor_eq P hm hi,Finset.sum_eq_single i,if_pos hi]
    · intro j _ hj;exact if_neg (fun h=>hj (tileSelect_unique P hm h hi))
    · simp
  · push_neg at h
    rw [tileJumpFactor_zero P h,norm_zero,Real.zero_rpow hq.ne']
    symm
    exact Finset.sum_eq_zero (fun i _=>if_neg (h i))

lemma tile_eq_of_time_freq {ρ:TreeClass}{P Q:MultiTile ρ}
    (ht:P.time=Q.time)(hf:P.freq=Q.freq):P=Q:=by
  cases P;cases Q; simp_all
lemma same_time_lower_disjoint {ρ:TreeClass}{P Q:MultiTile ρ}
    (ht:P.time=Q.time)(hn:P≠Q):Disjoint P.lowerBand Q.lowerBand:=by
  have hs:P.freq.scale=Q.freq.scale:=by
    have hP:=P.scale_eq
    have hQ:=Q.scale_eq
    rw [ht] at hP;omega
  have hneq:P.lowerCell≠Q.lowerCell:=by
    intro h
    apply hn
    apply tile_eq_of_time_freq ht
    have hidx:=congrArg Dyadic.index h
    change P.freq.index+(-(classM ρ:ℤ)-1)=Q.freq.index+(-(classM ρ:ℤ)-1) at hidx
    have hh:P.freq.index=Q.freq.index:=by omega
    have H:∀I J:Dyadic,I.scale=J.scale→I.index=J.index→I=J:=by
      intro I J h1 h2;cases I;cases J;simp_all
    exact H _ _ hs hh
  exact Dyadic.same_scale_disjoint hs hneq
lemma same_time_selector_unique {ρ:TreeClass}{N:ℕ}{P Q:MultiTile ρ}
    (ht:P.time=Q.time){ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}{i:Fin N}
    (hp:tileSelect P ξ x i)(hq:tileSelect Q ξ x i):P=Q:=by
  by_contra h
  exact Set.disjoint_left.mp (same_time_lower_disjoint ht h) hp.1 hq.1

theorem same_time_tileJumpFactor_budget {ρ:TreeClass}{N:ℕ}
    (B:Finset (MultiTile ρ))(I:Dyadic)(hB:∀P∈B,P.time=I)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{x:ℝ}
    (hm:StrictMono (fun i=>ξ i x)){q:ℝ}(hq:0<q)
    (ha:∑i:Fin N,‖a i x‖^q≤1):
    ∑P∈B,‖tileJumpFactor P ξ a x‖^q≤1:=by
  simp_rw [tileJumpFactor_power _ hm hq]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun i _=>?_)).trans ha
  by_cases h:∃P∈B,tileSelect P ξ x i
  · obtain ⟨P,hPB,hsel⟩:=h
    have he:(∑ Q∈B,if tileSelect Q ξ x i then ‖a i x‖^q else 0)=
        (if tileSelect P ξ x i then ‖a i x‖^q else 0):=
      Finset.sum_eq_single P (fun Q hQB hn=>if_neg (fun hq=>hn
        (same_time_selector_unique ((hB Q hQB).trans (hB P hPB).symm) hq hsel)))
        (fun hp=>False.elim (hp hPB))
    rw [he,if_pos hsel]
  · have hh:∀P∈B,¬tileSelect P ξ x i:=by simpa using h
    rw [Finset.sum_eq_zero (fun P hPB=>if_neg (hh P hPB))]
    exact Real.rpow_nonneg (norm_nonneg _) _

end
end PlanarFourier.OST
