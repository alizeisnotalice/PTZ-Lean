import Gilbert.LevelChoice
import Gilbert.SourceTransfer
import Gilbert.UniformUpper
noncomputable section
open Filter Set
namespace GS
/-- V2 Theorem 1.1: every optimal finite transport network obeys the upper
bound and genuine optimal stars attain the matching order, uniformly in
the outgoing mass spectrum restrictions. -/
theorem actual_fixed_exponent : FixedExponentClaim := by
  intro p hp p1
  obtain ⟨a,t,ap,tp,t1,lo⟩:=Multiscale.feasible_ladders hp p1
  obtain ⟨B,Bp,up⟩:=uniform_restricted_upper hp p1
  obtain ⟨A,Ap,glob⟩:=unrestricted_fixed_upper hp p1
  let h:=1/(2*(1-p));let c:=a*(t/8)/(2:ℝ)^h
  have pp:0<p:=by linarith
  have hh:0<h:=by dsimp only [h];have :=sub_pos.mpr p1;positivity
  have cp:0<c:=by dsimp only [c];positivity
  refine ⟨c,max A B,cp,Ap.trans_le (le_max_left _ _),?_⟩
  obtain ⟨q₀,Q⟩:=eventually_atTop.mp lo
  apply eventually_atTop.mpr;refine ⟨q₀+5,?_⟩;intro d hd
  let q:=d-1
  have q4:4≤q:=by dsimp only [q];omega
  have qd:q+1=d:=by dsimp only [q];omega
  have d2:2≤d:=by omega
  obtain ⟨k,Kl,lad⟩:=Q q (by dsimp only [q];omega)
  have q0:(0:ℝ)≤q:=Nat.cast_nonneg _
  have Dpos:0<(d:ℝ)^h:=Real.rpow_pos_of_pos (by exact_mod_cast (by omega:0<d)) _
  have kdim: (d:ℝ)^h≤(2:ℝ)^h*(q:ℝ)^h:=by
    rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) q0]
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hh.le
    exact_mod_cast (show d≤2*q by omega)
  have DL:0≤Real.log d:=Real.log_nonneg (by exact_mod_cast (by omega:1≤d))
  have sp:∀ H R,(∀ h∈H,1≤h) → (∀ r∈R,1≤r) →
      ∃ n∈starSinkCounts d p H R,c*((d:ℝ)^h*massFactor d H R)≤n:=by
    intro H R H1 R1
    obtain ⟨j,div,Hz,Rz,jl⟩:=Multiscale.choose_levels tp t1 q4 H R H1 R1
    rw [qd] at jl
    have M0:0≤ massFactor d H R:=by
      unfold massFactor;apply le_min DL;apply le_min
      · cases H with
        | none=>exact DL
        | some x=>exact Nat.cast_nonneg _
      · cases R with
        | none=>exact DL
        | some x=>have X:=Real.log_nonneg (R1 x rfl);change 0≤1+Real.log x;linarith
    have M:=mul_le_mul kdim jl (mul_nonneg (by positivity:0≤t/8) M0) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg q0 _))
    have F:0<(2:ℝ)^h:=Real.rpow_pos_of_pos (by norm_num) _
    have N:=lad j div H R Hz Rz
    rw [qd] at N
    refine ⟨(j+1)*(2*k),N,?_⟩
    have U:=mul_le_mul_of_nonneg_right Kl (show 0≤(j:ℝ)+1 by positivity)
    have V:=mul_le_mul_of_nonneg_left M (div_nonneg ap.le F.le)
    push_cast at *
    have M' :(a/(2:ℝ)^h)*((2:ℝ)^h*(q:ℝ)^h*((j:ℝ)+1)) = a*(q:ℝ)^h*((j:ℝ)+1):=by field_simp;ring
    rw [M'] at V
    dsimp only [c]
    calc
      _ = (a/(2:ℝ)^h)*((d:ℝ)^h*(t/8*massFactor d H R)):=by ring
      _ ≤ _ := V
      _ ≤ _ := by apply U.trans_eq;ring
  have pm : massFactor d none none=Real.log d:=by simp [massFactor]
  obtain ⟨n,ns,gm⟩:=sp none none (by simp) (by simp)
  rw [pm] at gm
  have source:=star_to_source pp p1 ns
  obtain ⟨G,z,v,op,star,_,eq⟩:=ns
  have br:n+1∈branchDegrees d p:=⟨G,v,op,star.2.1,eq⟩
  have bound (G:Network d) (v:Space d) (op:G.IsOptimal p):
      (G.degree v:ℝ)≤ max A B*((d:ℝ)^h*Real.log d):=by
    apply (glob d d2 G v op).trans
    rw [mul_assoc];gcongr;exact le_max_left _ _
  have lift:(n+1)∈(fun n:ℕ=>n+1) '' starSinkCounts d p none none:=⟨n,⟨G,z,v,op,star,by simp [Network.restricted],eq⟩,rfl⟩
  have nx:c*((d:ℝ)^h*Real.log d)≤((n+1:ℕ):ℝ):=by push_cast;linarith only [gm]
  refine ⟨⟨?_,n+1,br,nx⟩,⟨?_,n+1,lift,nx⟩,⟨?_,n,source,gm⟩,?_⟩
  · rintro m ⟨N,u,op,_,rfl⟩;exact bound N u op
  · rintro m ⟨s,⟨N,z,u,op,_,_,deg⟩,rfl⟩;change ((s+1:ℕ):ℝ)≤_;rw [←deg];exact bound N u op
  · rintro m ⟨N,u,op,_,_,rfl⟩;exact bound N u op
  · intro H R H1 R1
    obtain ⟨m,hs,lo⟩:=sp H R H1 R1
    have any (n:ℕ)(hn:n∈starSinkCounts d p H R ∨ n∈sourceDegrees d p H R):
        (n:ℝ)≤ max A B*((d:ℝ)^h*massFactor d H R):=by
      have U:=up d d2 H R R1 n hn
      have M0:0≤ massFactor d H R:=by
        apply le_of_not_gt;intro hnegative
        have Z:=mul_neg_of_pos_of_neg (mul_pos Bp Dpos) hnegative
        exact (not_lt_of_ge (Nat.cast_nonneg n)) (U.trans_lt Z)
      apply U.trans;rw [mul_assoc];gcongr;exact le_max_right _ _
    exact ⟨⟨fun n hn=>any n (Or.inl hn),m,hs,lo⟩,fun n hn=>any n (Or.inr hn),m,star_to_source pp p1 hs,lo⟩
end GS
