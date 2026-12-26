import R339.CSWZBSGPaths
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4000000

/-- Exact fully finite Balog–Szemerédi–Gowers: a large energy set
contains an actual large subset with small difference set. Our
explicit constants come from length-four path multiplicity; no
external BSG theorem is used. -/
theorem symmetric_BSG {G:Type*}[AddCommGroup G](A:Finset G)(hA:A.Nonempty)
    {θ:ℝ}(hθ:0<θ)(hθ1:θ≤1)
    (hE:2*θ*(A.card:ℝ)^3≤(Finset.addEnergy A A:ℝ)):
    ∃V⊆A,V.Nonempty∧θ*(A.card:ℝ)/4≤V.card∧
      ((V-V).card:ℝ)≤16384*θ^(-9:ℤ)*(A.card:ℝ):=by
  let N:ℝ:=A.card
  let D:=symmetrySet A θ
  let E:=fun a b:G=>a-b∈D
  have hN:0<N:=by unfold N;exact_mod_cast hA.card_pos
  have hD:((D.card:ℝ))*θ≤N:=symmetry_card_bound A hA hθ
  have hEdges:θ*N^2≤(edges A E).card:=by
    have H:=energy_popular_pairs A A hA (show 0<2*θ by positivity) (show 2*θ*(A.card:ℝ)*(A.card:ℝ)^2≤Finset.addEnergy A A by linarith)
    have he:edges A E=(A×ˢA).filter fun p=>p.1-p.2∈symmetrySet A (2*θ/2):=by
      ext p
      simp only [edges,E,D,Finset.mem_filter,show 2*θ/2=θ by ring]
    rw [he]
    simpa [N,show 2*θ/2=θ by ring] using H
  obtain ⟨v,hv,hUlow,hBad⟩:=choose_dense_neighborhood A hA E hθ hθ1 hEdges
  let U:=neighbors A E v
  let l:=θ^2/64
  have hl:0<l:=by unfold l;positivity
  have hU:U.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0<θ*N/2 by positivity).trans_le hUlow)
  obtain ⟨hVU,hVlow,hCommon⟩:=prune_dense_neighborhood A U hU E l hBad
  let V:=goodCore A U E l
  have hsub:∀(E:G→G→Prop)(v:G),neighbors A E v⊆A:=fun E v=>Finset.filter_subset _ _
  have hVsub:V⊆A:=hVU.trans (hsub E v)
  have hVL:θ*N/4≤(V.card:ℝ):=by nlinarith [hUlow,hVlow]
  have hVN:V.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0<θ*N/4 by positivity).trans_le hVL)
  let L:ℝ:=θ^5*N^3/16384
  have hL:∀a∈V,∀b∈V,L≤(fourPath A U E a b).card:=by
    intro a ha b hb
    have H:=fourPath_lower A U E a b hl.le (hCommon a ha b hb)
    refine le_trans ?_ H
    calc
      L=θ*N/4*(l*N)^2:=by unfold L l;ring
      _≤((U.card:ℝ)/2)*(l*N)^2:=mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hMain:=four_path_difference_bound A U D V hL
  have hD':(D.card:ℝ)≤N/θ:=(le_div_iff₀ hθ).mpr hD
  have hP:L*((V-V).card:ℝ)≤(N/θ)^4:=hMain.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hD' _)
  have hLP:0<L:=by unfold L;positivity
  refine ⟨V,hVsub,hVN,hVL,?_⟩
  apply le_of_mul_le_mul_left _ hLP
  refine hP.trans_eq ?_
  unfold L
  rw [zpow_neg]
  change (N/θ)^4=θ^5*N^3/16384*(16384*(θ^9)⁻¹*N)
  field_simp [hθ.ne']
  ring <;> rfl
end
end R339.CSWZ
