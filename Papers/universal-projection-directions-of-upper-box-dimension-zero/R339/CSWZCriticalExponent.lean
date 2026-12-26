import R339.CSWZAffineNormalization
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- A genuine critical-exponent estimate at a fixed pair of chart
dimensions and block scale; this is source II §3.1 Furst(s;η),
retaining the full underlying finite point-shading configurations. -/
def CriticalFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0<ρ→∃ε:ℝ,∃J:ℕ,0<ε∧
    ∀N≥J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,p∈unitCube (k+m))→GridPoints (baseScale B N) P→
    LiteralGridFrostman (baseScale B N) (k:ℝ) ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η+ρ-k)*(M:ℝ)≤(affineCellCount (B:=B) (N:=N) F P S).card

lemma affineCellCount_lower_by_shading {B N k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)){p:Param (k+m)}(hp:p∈P)(hS:S p⊆F):
    (S p).card≤(affineCellCount (B:=B) (N:=N) F P S).card:=by
  let f:=fun g:Fin (k*m)→ℕ=>(g,gridIndex (baseScale B N) (graphOffset (directionCenter B N g) p))
  have hf:Function.Injective f:=fun _ _ h=>congrArg Prod.fst h
  have hSub:(S p).image f⊆affineCellCount (B:=B) (N:=N) F P S:=by
    intro q hq
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hq
    apply Finset.mem_biUnion.mpr
    refine ⟨g,hS hg,?_⟩
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hg⟩,rfl⟩,rfl⟩,rfl⟩
  rw [←Finset.card_image_of_injective _ hf]
  exact Finset.card_le_card hSub

theorem criticalFurst_trivial (B k m:ℕ)(s:ℝ):CriticalFurst B k m s k:=by
  intro ρ hρ
  refine ⟨1,0,by norm_num,?_⟩
  intro N hN F hF hCube P hP hPU hPg hPF M hM S hS
  obtain ⟨p,hp⟩:=hP
  have H:=affineCellCount_lower_by_shading (B:=B) (N:=N) F P S hp (hS p hp).1
  rw [(hS p hp).2.1] at H
  have hδ:baseScale B N≤1:=by unfold baseScale dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
  have hPwr:(baseScale B N)^((k:ℝ)+ρ-k)≤1:=by
    rw [show (k:ℝ)+ρ-k=ρ by ring]
    exact Real.rpow_le_one (baseScale_pos B N).le hδ hρ.le
  exact (mul_le_of_le_one_left (Nat.cast_nonneg M) hPwr).trans (by exact_mod_cast H)

lemma criticalFurst_approx {B k m:ℕ}{s η:ℝ}
    (h:∀ρ:ℝ,0<ρ→∃η':ℝ,η'<η+ρ∧CriticalFurst B k m s η'):
    CriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨η',hη',hP⟩:=h ρ hρ
  obtain ⟨ε,J,he,hEst⟩:=hP (η+ρ-η') (by linarith)
  refine ⟨ε,J,he,?_⟩
  intro N hN F hF hCube P hPn hPU hPg hPF M hM S hS
  have H:=hEst N hN F hF hCube P hPn hPU hPg hPF M hM S hS
  rwa [show η'+(η+ρ-η')-(k:ℝ)=η+ρ-k by ring] at H

lemma criticalFurst_mono {B k m:ℕ}{s η η':ℝ}(h:η≤η')(hP:CriticalFurst B k m s η):CriticalFurst B k m s η':=
  criticalFurst_approx fun ρ hρ=>⟨η,by linarith,hP⟩

/-- Exact exponent-closedness part of CSWZ II Lemma 3.3. The
self-improvement premise is separated because it demands the
substantive sticky/nonsticky geometry; this does not assume the
final bound in any unconditional theorem. -/
theorem criticalFurst_zero_of_selfImprovement {B k m:ℕ}(s:ℝ)
    (hImprove:∀η:ℝ,0<η→η≤k→CriticalFurst B k m s η→
      ∃η':ℝ,0≤η'∧η'<η∧CriticalFurst B k m s η'):
    CriticalFurst B k m s 0:=by
  let A:Set ℝ:={η|0≤η∧CriticalFurst B k m s η}
  have hA:A.Nonempty:=⟨k,Nat.cast_nonneg k,criticalFurst_trivial B k m s⟩
  have hBound:BddBelow A:=⟨0,fun x hx=>hx.1⟩
  let η0:=sInf A
  have hη0:0≤η0:=le_csInf hA fun η hη=>hη.1
  have hηk:η0≤k:=csInf_le hBound ⟨Nat.cast_nonneg k,criticalFurst_trivial B k m s⟩
  have hη:CriticalFurst B k m s η0:=by
    apply criticalFurst_approx
    intro ρ hρ
    obtain ⟨η,hη,hLT⟩:=exists_lt_of_csInf_lt hA (show sInf A<η0+ρ by dsimp [η0];linarith)
    exact ⟨η,hLT,hη.2⟩
  have he:η0=0:=by
    by_contra! h
    obtain ⟨η',hη',hLt,hP⟩:=hImprove η0 (lt_of_le_of_ne hη0 h.symm) hηk hη
    exact hLt.not_le (csInf_le hBound ⟨hη',hP⟩)
  simpa [he] using hη
end
end R339.CSWZ
