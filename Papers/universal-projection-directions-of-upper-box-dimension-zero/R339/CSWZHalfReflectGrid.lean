import R339.CSWZKatzTaoThinning
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Reflection of the output coordinate block around (1-δ)/2.
Unlike reflection around 1/2, this preserves half-open dyadic points
and exactly permutes all their coarser dyadic cell labels. -/
def halfReflectOutput {k m:ℕ}(δ:ℝ)(p:Param (k+m)):Param (k+m):=
  Fin.addCases (fun i=>1-δ-p (Fin.castAdd m i)) (fun j=>p (Fin.natAdd k j))

lemma halfReflect_left {k m:ℕ}(δ:ℝ)(p:Param (k+m))(i:Fin k):
    halfReflectOutput δ p (Fin.castAdd m i)=1-δ-p (Fin.castAdd m i):=by simp [halfReflectOutput]
lemma halfReflect_right {k m:ℕ}(δ:ℝ)(p:Param (k+m))(i:Fin m):
    halfReflectOutput δ p (Fin.natAdd k i)=p (Fin.natAdd k i):=by simp [halfReflectOutput]
lemma halfReflect_invol {k m:ℕ}(δ:ℝ):Function.Involutive (halfReflectOutput (k:=k) (m:=m) δ):=by
  intro p
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [halfReflect_left,halfReflect_right]

/-- Reflection of the integer label at any coarser dyadic scale. -/
def halfReflectLabel {k m:ℕ}(j:ℕ)(u:Lattice (k+m)):Lattice (k+m):=
  Fin.addCases (fun i=>(2:ℤ)^j-1-u (Fin.castAdd m i)) (fun j=>u (Fin.natAdd k j))

lemma halfReflectLabel_left {k m:ℕ}(j:ℕ)(u:Lattice (k+m))(i:Fin k):
    halfReflectLabel j u (Fin.castAdd m i)=(2:ℤ)^j-1-u (Fin.castAdd m i):=by simp [halfReflectLabel]
lemma halfReflectLabel_right {k m:ℕ}(j:ℕ)(u:Lattice (k+m))(i:Fin m):
    halfReflectLabel j u (Fin.natAdd k i)=u (Fin.natAdd k i):=by simp [halfReflectLabel]
lemma halfReflectLabel_invol {k m:ℕ}(j:ℕ):Function.Involutive (halfReflectLabel (k:=k) (m:=m) j):=by
  intro u
  funext i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i <;> simp [halfReflectLabel_left,halfReflectLabel_right]

lemma halfReflect_gridCenter {k m J:ℕ}(u:Lattice (k+m)):
    halfReflectOutput (dyScale J) (gridCenter (dyScale J) u)=
      gridCenter (dyScale J) (halfReflectLabel J u):=by
  have H:(2:ℝ)^J*dyScale J=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  funext i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · rw [halfReflect_left]
    change 1-dyScale J-(u (Fin.castAdd m a):ℝ)*dyScale J =
      ((halfReflectLabel J u (Fin.castAdd m a):ℤ):ℝ)*dyScale J
    rw [halfReflectLabel_left]
    push_cast
    nlinarith only [H]
  · rw [halfReflect_right]
    unfold gridCenter
    rw [halfReflectLabel_right]

lemma halfReflect_grid {k m J:ℕ}{P:Finset (Param (k+m))}(hP:GridPoints (dyScale J) P):
    GridPoints (dyScale J) (P.image (halfReflectOutput (k:=k) (m:=m) (dyScale J))):=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨u,rfl⟩:=hP p hp
  exact ⟨halfReflectLabel J u,halfReflect_gridCenter u⟩

lemma halfReflect_half {k m J:ℕ}{p:Param (k+m)}(hG:∃u:Lattice (k+m),p=gridCenter (dyScale J) u)
    (hp:∀i,0≤p i∧p i<1):
    ∀i,0≤halfReflectOutput (dyScale J) p i∧halfReflectOutput (dyScale J) p i<1:=by
  have hδ:=dyScale_pos J
  have H:(2:ℝ)^J*dyScale J=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  obtain ⟨u,rfl⟩:=hG
  intro i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · rw [halfReflect_left]
    have hP:=hp (Fin.castAdd m a)
    change 0≤(u (Fin.castAdd m a):ℝ)*dyScale J∧(u (Fin.castAdd m a):ℝ)*dyScale J<1 at hP
    have H1:(u (Fin.castAdd m a):ℝ)<(2:ℝ)^J:=(mul_lt_mul_right hδ).mp (hP.2.trans_eq H.symm)
    have H2:u (Fin.castAdd m a)+1≤(2:ℤ)^J:=by
      have hZ:u (Fin.castAdd m a)<(2:ℤ)^J:=by exact_mod_cast H1
      omega
    have H3:(u (Fin.castAdd m a):ℝ)+1≤(2:ℝ)^J:=by exact_mod_cast H2
    have H4:=mul_le_mul_of_nonneg_right H3 hδ.le
    change 0≤1-dyScale J-(u (Fin.castAdd m a):ℝ)*dyScale J∧
      1-dyScale J-(u (Fin.castAdd m a):ℝ)*dyScale J<1
    exact ⟨by nlinarith only [H,H4],by linarith only [hP.1,hδ]⟩
  · rw [halfReflect_right]
    exact hp _

/-- Grid reflection maps each occupied coarse cell onto its exact
reflected label, for actual fine lattice points. -/
theorem halfReflect_cell {k m J i:ℕ}(hi:i≤J){p:Param (k+m)}{v:Lattice (k+m)}
    (hG:∃u:Lattice (k+m),p=gridCenter (dyScale J) u)
    (hp:p∈gridCell (dyScale i) v):
    halfReflectOutput (dyScale J) p∈gridCell (dyScale i) (halfReflectLabel i v):=by
  have hδ:=dyScale_pos J
  have hr:=dyScale_pos i
  have hRatio:dyScale i=(2:ℝ)^(J-i)*dyScale J:=dyScale_ratio hi
  have hI:(2:ℝ)^i*dyScale i=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  obtain ⟨u,rfl⟩:=hG
  intro j
  refine Fin.addCases (fun a=>?_) (fun a=>?_) j
  · let u0:=u (Fin.castAdd m a)
    let v0:=v (Fin.castAdd m a)
    have H:=hp (Fin.castAdd m a)
    change (v0:ℝ)*dyScale i≤(u0:ℝ)*dyScale J∧
      (u0:ℝ)*dyScale J<((v0:ℝ)+1)*dyScale i at H
    have hTop:(u0:ℝ)<((v0:ℝ)+1)*(2:ℝ)^(J-i):=by
      apply (mul_lt_mul_right hδ).mp
      rw [mul_assoc,←hRatio]
      exact H.2
    have hZ:u0+1≤(v0+1)*(2:ℤ)^(J-i):=by
      have HZ:u0<(v0+1)*(2:ℤ)^(J-i):=by exact_mod_cast hTop
      omega
    have hZr:(u0:ℝ)+1≤((v0:ℝ)+1)*(2:ℝ)^(J-i):=by exact_mod_cast hZ
    have hTop':(u0:ℝ)*dyScale J+dyScale J≤((v0:ℝ)+1)*dyScale i:=by
      rw [hRatio]
      nlinarith only [mul_le_mul_of_nonneg_right hZr hδ.le]
    change ((halfReflectLabel i v (Fin.castAdd m a):ℤ):ℝ)*dyScale i≤
       halfReflectOutput (dyScale J) (gridCenter (dyScale J) u) (Fin.castAdd m a)∧
      halfReflectOutput (dyScale J) (gridCenter (dyScale J) u) (Fin.castAdd m a)<
        (((halfReflectLabel i v (Fin.castAdd m a):ℤ):ℝ)+1)*dyScale i
    rw [halfReflectLabel_left,halfReflect_left]
    change (((2:ℤ)^i-1-v0:ℤ):ℝ)*dyScale i≤1-dyScale J-(u0:ℝ)*dyScale J∧
      1-dyScale J-(u0:ℝ)*dyScale J<((((2:ℤ)^i-1-v0:ℤ):ℝ)+1)*dyScale i
    push_cast
    exact ⟨by nlinarith only [hTop',hI],by nlinarith only [H.1,hI,hδ]⟩
  · change ((halfReflectLabel i v (Fin.natAdd k a):ℤ):ℝ)*dyScale i≤
       halfReflectOutput (dyScale J) (gridCenter (dyScale J) u) (Fin.natAdd k a)∧
      halfReflectOutput (dyScale J) (gridCenter (dyScale J) u) (Fin.natAdd k a)<
        (((halfReflectLabel i v (Fin.natAdd k a):ℤ):ℝ)+1)*dyScale i
    rw [halfReflectLabel_right,halfReflect_right]
    exact hp _

lemma halfReflect_cell_iff {k m J i:ℕ}(hi:i≤J){p:Param (k+m)}{v:Lattice (k+m)}
    (hG:∃u:Lattice (k+m),p=gridCenter (dyScale J) u):
    halfReflectOutput (dyScale J) p∈gridCell (dyScale i) v↔
      p∈gridCell (dyScale i) (halfReflectLabel i v):=by
  constructor
  · intro hp
    have hG':∃u:Lattice (k+m),halfReflectOutput (dyScale J) p=gridCenter (dyScale J) u:=by
      obtain ⟨u,rfl⟩:=hG
      exact ⟨halfReflectLabel J u,halfReflect_gridCenter u⟩
    have H:=halfReflect_cell hi hG' hp
    rwa [halfReflect_invol (dyScale J) p] at H
  · intro hp
    have H:=halfReflect_cell hi hG hp
    rwa [halfReflectLabel_invol i v] at H

theorem halfReflect_KT_exact {k m J:ℕ}{P:Finset (Param (k+m))}(hP:GridPoints (dyScale J) P)
    {t C:ℝ}(hKT:LiteralGridKatzTao (dyScale J) t C J P):
    LiteralGridKatzTao (dyScale J) t C J (P.image (halfReflectOutput (dyScale J))):=by
  intro i hi v
  let R:=halfReflectOutput (k:=k) (m:=m) (dyScale J)
  have HE:(P.image R).filter (fun x=>x∈gridCell (dyScale i) v)=
      (P.filter fun p=>p∈gridCell (dyScale i) (halfReflectLabel i v)).image R:=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hx⟩:=Finset.mem_filter.mp hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hxP
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(halfReflect_cell_iff hi (hP p hp)).mp hx⟩,rfl⟩
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨hpP,hpV⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,(halfReflect_cell_iff hi (hP p hpP)).mpr hpV⟩
  have H:=hKT i hi (halfReflectLabel i v)
  rw [gridPoint_card (dyScale_pos J) (gridPoint_subset hP (Finset.filter_subset _ _))] at H
  rw [gridPoint_card (dyScale_pos J) (gridPoint_subset (halfReflect_grid hP) (Finset.filter_subset _ _)),HE,
    Finset.card_image_of_injective _ (halfReflect_invol (dyScale J)).injective]
  exact H

end
end R339.CSWZ
