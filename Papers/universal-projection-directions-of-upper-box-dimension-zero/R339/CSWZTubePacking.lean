import R339.CSWZMultiscaleRankEntropy
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
local instance (priority:=2000) {d r:ℕ}:DecidableEq (Lattice d×Lattice r):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma orthGrid_neighbor_of_norm {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)
    {h:ℝ}(hh:0<h)(x y:E)(C:ℕ)(hxy:‖x-y‖≤(C:ℝ)*h):
    orthGridCode b a h y∈gridNeighbors ((C:ℤ)+1) (orthGridCode b a h x):=by
  apply gridNeighbors_mem
  intro i
  have hCoord:|basisCoord b i x-basisCoord b i y|≤(C:ℝ)*h:=by
    rw [←map_sub]
    have H:|basisCoord b i (x-y)|≤‖x-y‖:=by
      change |inner ℝ (b i) (x-y)|≤_
      simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) (x-y)
    exact H.trans hxy
  have Hx:=orthGrid_coordinate_bounds b a hh x i
  have Hy:=orthGrid_coordinate_bounds b a hh y i
  rw [abs_le] at hCoord ⊢
  constructor
  · by_contra H
    have hBad:=lt_of_not_ge H
    have H':((orthGridCode b a h y i:ℤ):ℝ)+(C:ℝ)+2≤(orthGridCode b a h x i:ℝ):=by
      exact_mod_cast (show orthGridCode b a h y i+(C:ℤ)+2≤orthGridCode b a h x i by omega)
    nlinarith [mul_le_mul_of_nonneg_right H' hh.le,Hx.1,Hy.2,hCoord.2]
  · by_contra H
    have hBad:=lt_of_not_ge H
    have H':((orthGridCode b a h x i:ℤ):ℝ)+(C:ℝ)+2≤(orthGridCode b a h y i:ℝ):=by
      exact_mod_cast (show orthGridCode b a h x i+(C:ℤ)+2≤orthGridCode b a h y i by omega)
    nlinarith [mul_le_mul_of_nonneg_right H' hh.le,Hx.2,Hy.1,hCoord.1]

lemma orthGrid_code_card_diameter {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)
    {h:ℝ}(hh:0<h)(S:Finset E)(C:ℕ)(hDiam:∀x∈S,∀y∈S,‖x-y‖≤(C:ℝ)*h):
    (S.image (orthGridCode b a h)).card≤(2*C+3)^d:=by
  by_cases hS:S.Nonempty
  · obtain ⟨x,hx⟩:=hS
    have hSub:S.image (orthGridCode b a h)⊆gridNeighbors ((C:ℤ)+1) (orthGridCode b a h x):=by
      intro u hu
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
      exact orthGrid_neighbor_of_norm b a hh x y C (hDiam x hx y hy)
    have H:=Finset.card_le_card hSub
    rw [gridNeighbors_card (by positivity)] at H
    simpa [show (2*((C:ℤ)+1)+1).toNat=2*C+3 by omega] using H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

lemma norm_sub_le_three {x y z u:E}:
    ‖x-y‖≤‖x-z‖+‖z-u‖+‖u-y‖:=by
  calc
    _≤‖x-z‖+‖z-y‖:=by simpa [dist_eq_norm] using dist_triangle x z y
    _≤_:=by linarith [show ‖z-y‖≤‖z-u‖+‖u-y‖ by simpa [dist_eq_norm] using dist_triangle z u y]

/-- Genuine finite tube cover in an arbitrary affine subspace.
At scale h, a set of diameter D*h lying T*h from an affine
r-plane has at most O_d,T((D+1)^r) actual occupied native cells.
The proof covers orthogonal-plane coordinates and counts
the actual finite projection fibers. -/
theorem orthGrid_tube_bound {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)
    {h:ℝ}(hh:0<h)(S:Finset E)(D T:ℕ)(hDiam:∀x∈S,∀y∈S,‖x-y‖≤(D:ℝ)*h)
    (W:Submodule ℝ E)(c:E)(hTube:∀x∈S,∃z:W,‖x-(c+(z:E))‖≤(T:ℝ)*h):
    (S.image (orthGridCode b a h)).card≤
      (2*(D+2*T)+3)^(Module.finrank ℝ W)*(2*(2*T+Module.finrank ℝ W)+3)^d:=by
  let r:=Module.finrank ℝ W
  let bW:OrthonormalBasis (Fin r) ℝ W:=stdOrthonormalBasis ℝ W
  have hExist:∀x:E,∃z:W,x∈S→‖x-(c+(z:E))‖≤(T:ℝ)*h:=by
    intro x
    by_cases hx:x∈S
    · obtain ⟨z,hz⟩:=hTube x hx
      exact ⟨z,fun _=>hz⟩
    · exact ⟨0,fun H=>False.elim (hx H)⟩
  choose z hz using hExist
  let f:=orthGridCode b a h
  let g:=fun x:E=>orthGridCode bW (fun _=>0) h (z x)
  let F:=S.image (fun x=>(f x,g x))
  have hProjDiam:∀x∈S.image z,∀y∈S.image z,‖x-y‖≤((D+2*T:ℕ):ℝ)*h:=by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
    have H:‖(z x:E)-(z y:E)‖=‖(c+(z x:E))-(c+(z y:E))‖:=by congr 1;abel
    change ‖(z x:E)-(z y:E)‖≤_
    rw [H]
    have HH:=norm_sub_le_three (x:=c+(z x:E)) (z:=x) (u:=y) (y:=c+(z y:E))
    rw [norm_sub_rev (c+(z x:E)) x] at HH
    push_cast
    linarith [hz x hx,hz y hy,hDiam x hx y hy]
  have hG:(S.image g).card≤(2*(D+2*T)+3)^r:=by
    have he:S.image g=(S.image z).image (orthGridCode bW (fun _=>0) h):=by rw [Finset.image_image];rfl
    rw [he]
    exact orthGrid_code_card_diameter bW _ hh _ _ hProjDiam
  have hFiber:∀v∈S.image g,((F.filter fun p=>p.2=v).card)≤(2*(2*T+r)+3)^d:=by
    intro v hv
    let Q:=S.filter (fun x=>g x=v)
    have hEq:F.filter (fun p=>p.2=v)=Q.image (fun x=>(f x,g x)):=by
      ext p
      simp only [F,Q,Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,h⟩;exact ⟨x,⟨hx,h⟩,rfl⟩
      · rintro ⟨x,⟨hx,h⟩,rfl⟩;exact ⟨⟨x,hx,rfl⟩,h⟩
    have hRepr:∀x∈Q,(f x,g x)=(f x,v):=fun x hx=>by rw [(Finset.mem_filter.mp hx).2]
    have hCard:(Q.image (fun x=>(f x,g x))).card=(Q.image f).card:=by
      rw [Finset.image_congr hRepr,show Q.image (fun x=>(f x,v))=(Q.image f).image (fun u=>(u,v)) by rw [Finset.image_image];rfl,
        Finset.card_image_of_injective _ (fun u w h=>congrArg Prod.fst h)]
    have hQD:∀x∈Q,∀y∈Q,‖x-y‖≤((2*T+r:ℕ):ℝ)*h:=by
      intro x hx y hy
      have hxy:g x=g y:=(Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      have H:=orthGrid_same_cell_norm bW (fun _=>0) hh (z x) (z y) hxy
      change ‖(z x:E)-(z y:E)‖≤(r:ℝ)*h at H
      have H':‖(c+(z x:E))-(c+(z y:E))‖=‖(z x:E)-(z y:E)‖:=by congr 1;abel
      have HH:=norm_sub_le_three (x:=x) (z:=c+(z x:E)) (u:=c+(z y:E)) (y:=y)
      rw [H',norm_sub_rev (c+(z y:E)) y] at HH
      push_cast
      linarith [hz x (Finset.mem_filter.mp hx).1,hz y (Finset.mem_filter.mp hy).1]
    rw [hEq,hCard]
    exact orthGrid_code_card_diameter b a hh Q _ hQD
  have hF:F.card≤(S.image g).card*(2*(2*T+r)+3)^d:=by
    rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=S.image g) (fun p hp=>by
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
      exact Finset.mem_image_of_mem _ hx)]
    calc
      _≤∑v∈S.image g,(2*(2*T+r)+3)^d:=Finset.sum_le_sum hFiber
      _=_:=by simp
  have hNative:(S.image f).card≤F.card:=by
    rw [show S.image f=F.image Prod.fst by unfold F;rw [Finset.image_image];rfl]
    exact Finset.card_image_le
  exact hNative.trans (hF.trans (Nat.mul_le_mul_right _ hG))

end
end R339.CSWZ
