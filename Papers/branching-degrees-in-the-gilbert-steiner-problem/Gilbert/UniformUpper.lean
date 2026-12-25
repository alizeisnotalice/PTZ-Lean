import Gilbert.Attainment
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- A single constant for all outgoing-mass restrictions, including unlimited H or R. -/
theorem uniform_restricted_upper {p : ℝ} (hp : 1/2<p) (hp' : p<1) :
    ∃ C : ℝ, 0<C ∧ ∀ d : ℕ, 2≤d → ∀ H : Option ℕ, ∀ R : Option ℝ, (∀ r∈R,1≤r) →
      ∀ n : ℕ, n∈starSinkCounts d p H R ∨ n∈sourceDegrees d p H R →
      (n:ℝ) ≤ C*(d:ℝ)^(1/(2*(1-p)))*massFactor d H R := by
  classical
  obtain ⟨L,LP,LS⟩ := log_spacing hp hp'
  let W : ℝ := max L (2+1/Real.log 2)
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have wl : L ≤ W := le_max_left _ _
  have wb : 2+1/Real.log 2 ≤ W := le_max_right _ _
  have wp : 0<W := LP.trans_le wl
  have w1 : 1≤W := by linarith [show 0<1/Real.log 2 by positivity]
  let A := (2*blockK p)^(1/(2*(1-p)))
  have K := blockK_pos hp
  have Ap : 0<A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨W*A,mul_pos wp Ap,?_⟩
  intro d hd H R hR n hn
  have D : 0<d := by omega
  obtain ⟨G,v,opt,restr,num⟩ : ∃ (G : Network d) (v : Space d), G.IsOptimal p ∧ G.restricted v H R ∧
       (Finset.univ.filter fun j => G.tail j=v).card=n := by
    rcases hn with ⟨G,z,v,op,star,r,num⟩|⟨G,z,op,source,r,num⟩
    · refine ⟨G,v,op,r,?_⟩; have eq := G.star_outgoing_degree star; omega
    · exact ⟨G,z,op,r,(G.source_outgoing_degree (by linarith) op source).symm.trans num⟩
  let s := Finset.univ.filter (fun i => G.tail i=v)
  let f (j : Fin G.n) := classIndex d p (G.mass j)
  let Q : ℕ := (s.image f).card
  have sc : s.card=n := num
  have inc : ∀ j ∈ s, G.tail j=v ∨ G.head j=v := fun _ hj => Or.inl (Finset.mem_filter.mp hj).2
  have cap := G.count_by_occupied v hp hp' D opt s inc
  have eqCap : oneClassCap d p = A*(d:ℝ)^(1/(2*(1-p))) :=
    Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
  rw [sc,eqCap] at cap
  change (n:ℝ) ≤ Q*(A*(d:ℝ)^(1/(2*(1-p)))) at cap
  have allclasses : Q ≤ spacing d p := by
    have L := spacing_pos d p
    have incl : s.image f ⊆ Finset.Icc (0:ℤ) ((spacing d p:ℤ)-1) := by
      intro y hy; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ (by exact_mod_cast L.ne'),?_⟩
      change shellLabel (G.mass i) % (spacing d p:ℤ) ≤ _
      have := Int.emod_lt_of_pos (shellLabel (G.mass i)) (by exact_mod_cast L : (0:ℤ)<spacing d p)
      omega
    have z := Finset.card_le_card incl
    dsimp only [Q]; rw [Int.card_Icc] at z; omega
  have lognon : 0≤Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1≤d))
  have base : (Q:ℝ) ≤ W*Real.log d :=
    (show (Q:ℝ)≤(spacing d p:ℝ) by exact_mod_cast allclasses).trans
      ((LS _ hd).trans (mul_le_mul_of_nonneg_right wl lognon))
  have limH : (Q:ℝ) ≤ W*(H.elim (Real.log d) fun h => (h:ℝ)) := by
    cases H with
    | none => exact base
    | some h =>
      have qq : Q ≤ h := by
        have im : Q ≤ (s.image G.mass).card := by
          change (s.image ((classIndex d p) ∘ G.mass)).card ≤ _
          rw [←Finset.image_image]; exact Finset.card_image_le
        exact im.trans (restr.1 h (by simp))
      exact (show (Q:ℝ)≤(h:ℝ) by exact_mod_cast qq).trans (le_mul_of_one_le_left (Nat.cast_nonneg h) w1)
  have limR : (Q:ℝ) ≤ W*(R.elim (Real.log d) fun r => 1+Real.log r) := by
    cases R with
    | none => exact base
    | some r =>
      have r1 : 1≤r := hR _ (by simp)
      have lr := Real.log_nonneg r1
      let k (j : Fin G.n) := shellLabel (G.mass j)
      have qk : Q ≤ (s.image k).card := by
        change (s.image ((fun z : ℤ => z%(spacing d p:ℤ)) ∘ k)).card ≤ _
        rw [←Finset.image_image]; exact Finset.card_image_le
      have qq := qk.trans (shell_count_ratio s G.mass (fun i _ => G.positive i) r1 (fun i hi j hj =>
        restr.2 r (by simp) _ (Finset.mem_image_of_mem G.mass hi) _ (Finset.mem_image_of_mem G.mass hj)))
      have qq' : (Q:ℝ) ≤ 1+(⌈Real.logb 2 r⌉₊:ℝ) := by exact_mod_cast qq
      have ceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ)<2) r1)).le
      rw [Real.logb] at ceil qq'
      have slope : 1/Real.log 2 ≤ W := by linarith
      have offset : 2≤W := by linarith [show 0<1/Real.log 2 by positivity]
      change (Q:ℝ)≤W*(1+Real.log r)
      nlinarith only [qq',ceil,offset,mul_le_mul_of_nonneg_right slope lr,show Real.log r/Real.log 2=(1/Real.log 2)*Real.log r by ring]
  have Qbound : (Q:ℝ) ≤ W * massFactor d H R := by
    rw [massFactor,mul_min_of_nonneg _ _ wp.le,mul_min_of_nonneg _ _ wp.le]
    exact le_min base (le_min limH limR)
  apply cap.trans
  convert mul_le_mul_of_nonneg_right Qbound (mul_nonneg Ap.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) using 1
  ring
end GS
