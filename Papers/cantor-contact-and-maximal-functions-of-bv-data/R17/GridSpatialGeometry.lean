import R17.FiniteGridBox
import R17.SpatialCharge

namespace R17
open Set Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ}

def coordNeighbor (L:ℕ) (p q:Fin d→ℤ):Prop :=
  ∀i,|(p i-q i)|≤(L:ℤ)

lemma coordNeighbor_refl (L:ℕ) (p:Fin d→ℤ):coordNeighbor L p p:=by
  unfold coordNeighbor
  simp
lemma coordNeighbor_symm {L:ℕ} {p q:Fin d→ℤ} (h:coordNeighbor L p q):coordNeighbor L q p:=by
  intro i
  rw [abs_sub_comm]
  exact h i
lemma coordNeighbor_trans {L T:ℕ} {p q r:Fin d→ℤ} (h:coordNeighbor L p q) (h':coordNeighbor T q r):
    coordNeighbor (L+T) p r:=by
  intro i
  have H:=abs_add_le (p i-q i) (q i-r i)
  rw [sub_add_sub_cancel] at H
  have h1:=h i
  have h2:=h' i
  exact H.trans (by omega)

def nearest11 (q:Fin d→ℤ):Fin d→ℤ:=fun i=>(q i+1024)/2048

lemma nearest11_interval (q:Fin d→ℤ) (i:Fin d):
    -1024≤q i-2048*nearest11 q i ∧ q i-2048*nearest11 q i≤1023:=by
  have h1:=Int.emod_nonneg (q i+1024) (by decide: (2048:ℤ)≠0)
  have h2:=Int.emod_lt_of_pos (q i+1024) (by decide:0<(2048:ℤ))
  have h3:=Int.emod_add_ediv (q i+1024) 2048
  unfold nearest11
  omega

lemma nearest11_mem {M:ℕ} {q:Fin d→ℤ} (hq:q∈gridBox d M):
    nearest11 q∈gridBox d M:=by
  rw [gridBox_mem] at hq ⊢
  intro i
  have H:=nearest11_interval q i
  have Hq:=hq i
  omega

def nearest11Index {M:ℕ} (q:↥(gridBox d M)):↥(gridBox d M):=
  ⟨nearest11 q.1,nearest11_mem q.2⟩

/-- The exact integer lattice coarse-parent fibre cardinal bound.
Encoding each of d remainders as an element of Fin 2048 proves the
bound without enumerating the entire finite grid. -/
theorem nearest11_fiber_card {M:ℕ} (p:↥(gridBox d M)):
    (univ.filter (fun q:↥(gridBox d M)=>nearest11Index q=p)).card≤2048^d := by
  let S:=univ.filter (fun q:↥(gridBox d M)=>nearest11Index q=p)
  let F:S→Fin d→Fin 2048:=fun q i=>⟨(q.1.1 i-2048*p.1 i+1024).toNat,by
    have h:=congrArg Subtype.val (mem_filter.mp q.2).2
    have H:=congrFun h i
    have Hi:=nearest11_interval q.1.1 i
    change nearest11 q.1.1 i=p.1 i at H
    rw [H] at Hi
    omega⟩
  have hF:Function.Injective F:=by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have Ha:=congrFun (congrArg Subtype.val (mem_filter.mp a.2).2) i
    have Hb:=congrFun (congrArg Subtype.val (mem_filter.mp b.2).2) i
    change nearest11 a.1.1 i=p.1 i at Ha
    change nearest11 b.1.1 i=p.1 i at Hb
    have H1:=nearest11_interval a.1.1 i
    have H2:=nearest11_interval b.1.1 i
    rw [Ha] at H1
    rw [Hb] at H2
    have HH:=congrArg Fin.val (congrFun h i)
    change (a.1.1 i-2048*p.1 i+1024).toNat=(b.1.1 i-2048*p.1 i+1024).toNat at HH
    omega
  have H:=Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using H

lemma neighbor208_coarse_hat_lower {M:ℕ} {q w:↥(gridBox d M)} (hqw:coordNeighbor 208 q.1 w.1)
    {s:ℝ} (hs:0<s):
    (1/3:ℝ)^d≤ tensorHat (s*2048) (nearest11Index q).1 (gridCenter s w.1) := by
  unfold tensorHat
  have H : ∀i, (1/3:ℝ)≤ hat (gridCenter s w.1 i/(s*2048)-((nearest11Index q).1 i:ℝ)) := by
    intro i
    have Hq:=nearest11_interval q.1 i
    have Hw:=abs_le.mp (hqw i)
    have Hq1 : (-1024:ℝ)≤(q.1 i:ℝ)-2048*(nearest11 q.1 i:ℝ):=by exact_mod_cast Hq.1
    have Hq2 : (q.1 i:ℝ)-2048*(nearest11 q.1 i:ℝ)≤1023:=by exact_mod_cast Hq.2
    have Hw1 : (-208:ℝ)≤(q.1 i:ℝ)-(w.1 i:ℝ):=by exact_mod_cast Hw.1
    have Hw2 : (q.1 i:ℝ)-(w.1 i:ℝ)≤208:=by exact_mod_cast Hw.2
    have he:gridCenter s w.1 i/(s*2048)-((nearest11Index q).1 i:ℝ)=
      ((w.1 i:ℝ)-2048*(nearest11 q.1 i:ℝ))/2048:=by
      unfold gridCenter nearest11Index
      field_simp [hs.ne']
      ring
    unfold hat
    rw [he]
    apply le_trans _ (le_max_right _ _)
    rw [abs_div,abs_of_pos (by norm_num:0<(2048:ℝ))]
    have HH:|(w.1 i:ℝ)-2048*(nearest11 q.1 i:ℝ)|≤1232:=abs_le.mpr (by constructor <;> linarith)
    linarith
  have Hprod:=prod_le_prod (s:=(univ:Finset (Fin d))) (fun i _=>(by norm_num : 0≤(1/3:ℝ))) (fun i _=>H i)
  simpa [Fintype.card_fin] using Hprod

end
end R17
