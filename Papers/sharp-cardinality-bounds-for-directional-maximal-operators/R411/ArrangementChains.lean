import R411.ArrangementRay
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

/-- Finite strata whose closed chambers lie entirely in the parent cell.
The witness point belongs to the actual strict-sign stratum. -/
def Face := {σ:Fin F→Option Bool // (exactFace a c σ).Nonempty ∧ closedFace a c σ⊆C}

instance : Fintype (Face a c C) := by unfold Face;exact Fintype.ofFinite _

def center (s:Face a c C):DVec d := s.2.1.choose
lemma center_exact (s:Face a c C):center a c C s∈exactFace a c s.val:=s.2.1.choose_spec
lemma center_closed (s:Face a c C):center a c C s∈closedFace a c s.val :=
  exact_mem_closed a c (center_exact a c C s)
lemma center_parent (s:Face a c C):center a c C s∈C:=s.2.2 (center_closed a c C s)

def Proper (r s:Face a c C):Prop := strictBelow r.val s.val
def Chain (S:Finset (Face a c C)):Prop :=
  ∀ r∈S,∀ s∈S,r≠s → Proper a c C r s ∨ Proper a c C s r

lemma proper_rank {r s:Face a c C}(h:Proper a c C r s):
    normalRank a s.val<normalRank a r.val:=
  strict_normalRank a c (center_exact a c C s) (center_exact a c C r) h

lemma proper_trans {r s t:Face a c C}(h:Proper a c C r s)(h':Proper a c C s t):Proper a c C r t:=by
  refine ⟨below_trans h.1 h'.1,?_⟩
  intro E
  have H:=proper_rank a c C h;have I:=proper_rank a c C h'
  change r.val=t.val at E
  rw [E] at H
  omega

lemma chain_card {S:Finset (Face a c C)}(h:Chain a c C S):S.card≤d+1:=by
  let fn (s:Face a c C):ℕ:=normalRank a s.val
  have inj : Set.InjOn fn S:=by
    intro r hr s hs eq
    by_contra ne
    rcases h r hr s hs ne with E|E
    · have H:=proper_rank a c C E;change normalRank a r.val=normalRank a s.val at eq;omega
    · have H:=proper_rank a c C E;change normalRank a r.val=normalRank a s.val at eq;omega
  have subset:S.image fn⊆Finset.range (d+1):=by
    intro n hn
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hn
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (normalRank_le a _)
  rw [←Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card subset).trans_eq (Finset.card_range _)

def chainSimplex (S:Finset (Face a c C)):Set (DVec d) :=
  convexHull ℝ (center a c C '' (S:Set (Face a c C)))

lemma chainSimplex_closed (S:Finset (Face a c C)):IsClosed (chainSimplex a c C S) :=
  (S.finite_toSet.image _).isClosed_convexHull

lemma chainSimplex_mono {S T:Finset (Face a c C)}(h:S⊆T):
    chainSimplex a c C S⊆chainSimplex a c C T :=
  convexHull_mono (image_subset _ h)

lemma chainSimplex_subset {S:Finset (Face a c C)}(h:Convex ℝ C):
    chainSimplex a c C S⊆C:=convexHull_min (by rintro _ ⟨r,_,rfl⟩;exact center_parent a c C r) h

lemma chainSimplex_face {S:Finset (Face a c C)}{s:Face a c C}
    (h:∀ t∈S,below t.val s.val):
    chainSimplex a c C S⊆closedFace a c s.val:=by
  apply convexHull_min _ (closedFace_convex a c _)
  rintro v ⟨t,ht,rfl⟩
  exact closedFace_subset a c (h t ht) (center_closed a c C t)

/-- Every point of every bounded closed stratum is in the convex hull of
the centers of one actual nested sign-stratum chain. No triangulation
existence assumption or paper-level black box is used. -/
theorem chain_cover (R:ℝ)(hb:∀ z∈C,‖z‖≤R)(s:Face a c C)
    (x:DVec d)(hx:x∈closedFace a c s.val):
    ∃ S:Finset (Face a c C),s∈S ∧ Chain a c C S ∧
      (∀ t∈S,below t.val s.val) ∧ x∈chainSimplex a c C S :=by
  have H (n:ℕ): ∀ s:Face a c C, d-normalRank a s.val=n→
      ∀ x∈closedFace a c s.val,∃ S:Finset (Face a c C),s∈S ∧ Chain a c C S ∧
      (∀ t∈S,below t.val s.val) ∧ x∈chainSimplex a c C S :=by
    induction n using Nat.strong_induction_on with
    | h n IH =>
      intro s hn x hx
      by_cases X:x=center a c C s
      · subst x
        refine ⟨{s},Finset.mem_singleton_self _,?_,?_,subset_convexHull _ _ ⟨s,Finset.mem_singleton_self _,rfl⟩⟩
        · intro r hr t ht ne;exfalso;apply ne;rw [Finset.mem_singleton.mp hr,Finset.mem_singleton.mp ht]
        · intro t ht;rw [Finset.mem_singleton.mp ht];exact below_refl _
      · let u:=center a c C s
        obtain ⟨t,ht,hy,sb⟩ := ray_boundary a c (center_exact a c C s) hx X R
          (fun x hx=>hb x (s.2.2 hx))
        let y:=u+t•(x-u)
        let σ:=signVector a c y
        have hσ:below σ s.val:=sb.1
        let r:Face a c C:=⟨σ,⟨y,rfl⟩,fun z hz=>s.2.2 (closedFace_subset a c hσ hz)⟩
        have prop:Proper a c C r s:=sb
        have hrank:=proper_rank a c C prop
        have hrbound:=normalRank_le a r.val
        have lower:d-normalRank a r.val<n:=by omega
        have yr:y∈closedFace a c r.val:=exact_mem_closed a c (show y∈exactFace a c r.val from rfl)
        obtain ⟨S,hr,hch,hbelow,hS⟩:=IH _ lower r rfl y yr
        have hneq (v:Face a c C)(hv:v∈S):v≠s:=by
          intro eq
          have H:=normalSpan_mono a (hbelow v hv)
          have rank:=Submodule.finrank_mono H
          change normalRank a r.val≤normalRank a v.val at rank
          rw [eq] at rank;omega
        have hp (v:Face a c C)(hv:v∈S):Proper a c C v s:=
          ⟨below_trans (hbelow v hv) hσ,fun eq=>hneq v hv (Subtype.ext eq)⟩
        let T:=insert s S
        refine ⟨T,Finset.mem_insert_self _ _,?_,?_,?_⟩
        · intro v hv w hw ne
          change v∈insert s S at hv
          change w∈insert s S at hw
          rcases Finset.mem_insert.mp hv with eq|hv
          · subst v;right;exact hp w ((Finset.mem_insert.mp hw).resolve_left ne.symm)
          · rcases Finset.mem_insert.mp hw with eq|hw
            · subst w;exact Or.inl (hp v hv)
            · exact hch v hv w hw ne
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl|hv
          · exact below_refl _
          · exact (hp v hv).1
        · have uT:u∈chainSimplex a c C T:=subset_convexHull _ _ ⟨s,Finset.mem_insert_self _ _,rfl⟩
          have yT:y∈chainSimplex a c C T:=chainSimplex_mono a c C (Finset.subset_insert _ _) hS
          have t0:0<t:=by linarith
          have f1:0≤1-1/t:=sub_nonneg.mpr ((div_le_one t0).mpr ht)
          have f2:0≤1/t:=by positivity
          have Z: (1-1/t)•u+(1/t)•y=x:=by
            dsimp only [y]
            rw [smul_add,smul_smul,one_div,inv_mul_cancel₀ t0.ne',one_smul]
            module
          rw [←Z]
          exact (convex_convexHull ℝ _) uT yT f1 f2 (by ring)
  exact H _ s rfl x hx

end
end R411.Arrangement
