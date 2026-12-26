import Directional.BorsukSupport
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {A:Type*}[DecidableEq A][Fintype A]

/-- The augmented mod-two chain tower for a centrally symmetric sphere. -/
def Tower (e:A≃A)(H:ℕ→Chain A)(n:ℕ):Prop:=
  (∀ j≤n,Supported (fun s=>s.card=j+1 ∧ Admissible e s) (H j)) ∧
  boundary (H 0)=simplex ∅ ∧
  (∀ j<n,boundary (H (j+1))=H j+relabel e (H j))

/-- Parity descends from any invariant top chain; it contradicts the
nonzero augmentation of the initial hemisphere. -/
theorem tower_top_not_invariant (e:A≃A)(he:∀ a,e (e a)=a)
    {n:ℕ}{H:ℕ→Chain A}(hT:Tower e H n):relabel e (H n)≠H n:=by
  classical
  induction n generalizing H with
  |zero=>
    intro hInv
    obtain ⟨b,hb,hbEq⟩:=invariant_chain_split e he (hT.1 0 (by omega))
      (fun s hs=>admissible_not_fixed e hs.2 (Finset.card_pos.mp (by omega))) hInv
    have hD:Supported (fun s=>s.card=0) (boundary b):=supported_boundary hb _
      (fun s hs a ha=>by rw [Finset.card_erase_of_mem ha,hs.1])
    have hInvD:relabel e (boundary b)=boundary b:=by
      nth_rewrite 1 2 [supported_degree_zero hD]
      simp
    have hbot:=hT.2.1
    rw [hbEq,map_add,←relabel_boundary,hInvD,ZModModule.add_self] at hbot
    have H0:=congrArg (fun c:Chain A=>c ∅) hbot
    simp [simplex] at H0
  |succ n ih=>
    intro hInv
    obtain ⟨b,hb,hbEq⟩:=invariant_chain_split e he (hT.1 (n+1) (by omega))
      (fun s hs=>admissible_not_fixed e hs.2 (Finset.card_pos.mp (by omega))) hInv
    have hD:Supported (fun s=>s.card=n+1 ∧ Admissible e s) (boundary b):=
      supported_boundary hb _ (fun s hs a ha=>⟨by rw [Finset.card_erase_of_mem ha,hs.1];omega,
        admissible_mono e hs.2 (Finset.erase_subset _ _)⟩)
    let H':ℕ→Chain A:=fun j=>if j=n then H j+boundary b else H j
    have hAt:H' n=H n+boundary b:=by simp [H']
    have hBefore:∀ j<n,H' j=H j:=fun j hj=>by simp [H',ne_of_lt hj]
    have hT':Tower e H' n:=by
      refine ⟨?_,?_,?_⟩
      · intro j hj
        rcases lt_or_eq_of_le hj with hlt|rfl
        · rw [hBefore j hlt];exact hT.1 _ (by omega)
        · rw [hAt];exact supported_add (hT.1 _ (by omega)) hD
      · by_cases hn:n=0
        · subst n; rw [hAt,map_add,boundary_sq,add_zero];exact hT.2.1
        · rw [hBefore 0 (by omega)];exact hT.2.1
      · intro j hj
        rw [hBefore j hj]
        rcases lt_or_eq_of_le (show j+1≤n by omega) with hh|hh
        · rw [hBefore _ hh];exact hT.2.2 j (by omega)
        · rw [show H' (j+1)=H (j+1)+boundary b by rw [hh,hAt],map_add,boundary_sq,add_zero]
          exact hT.2.2 j (by omega)
    apply ih hT'
    have hc:=congrArg (fun z:Chain A=>boundary z) hbEq
    change boundary (H (n+1))=boundary (b+relabel e b) at hc
    rw [hT.2.2 n (by omega),map_add,←relabel_boundary] at hc
    rw [hAt,map_add]
    have hc':H n+relabel e (H n)+boundary b+relabel e (boundary b)=0:=by
      calc
        _=(H n+relabel e (H n))+(boundary b+relabel e (boundary b)):=by ac_rfl
        _=0:=by rw [hc,ZModModule.add_self]
    apply add_left_cancel (a:=H n+boundary b)
    conv_rhs => rw [ZModModule.add_self]
    rw [←hc']
    ac_rfl
end
end Directional.Borsuk
