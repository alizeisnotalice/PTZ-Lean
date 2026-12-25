import R210.ActualDyadicMax
namespace R210.Actual
open Finset Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def clip (a b x:ℝ):ℝ := max a (min b x)

lemma clip_monotone (a b:ℝ):Monotone (clip a b):=fun _ _ h=>max_le_max_left _ (min_le_min_left _ h)
lemma clip_mem {a b:ℝ} (hab:a≤b) (x:ℝ):clip a b x∈Icc a b:=⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
lemma clip_of_mem {a b x:ℝ} (h:x∈Icc a b):clip a b x=x:=by simp [clip,min_eq_right h.2,max_eq_right h.1]
lemma clip_below {a b x:ℝ} (h:x≤a):clip a b x=a:=by simp [clip,max_eq_left ((min_le_right b x).trans h)]
lemma clip_above {a b x:ℝ} (hab:a≤b) (h:b≤x):clip a b x=b:=by simp [clip,min_eq_left h,max_eq_right hab]

def variation {E:Type*} [NormedAddCommGroup E] (r:ℕ→E) (K:ℕ):ℝ:=
  ∑ j∈range K,‖r (j+1)-r j‖

lemma variation_nonneg {E:Type*} [NormedAddCommGroup E] (r:ℕ→E) (K:ℕ):0≤variation r K:=sum_nonneg (fun _ _=>norm_nonneg _)

lemma variation_mono_sequence (r:ℕ→ℝ) (hr:Monotone r) (K:ℕ):variation r K=r K-r 0:=by
  unfold variation
  induction K with
  | zero=>simp
  | succ K ih=>rw [sum_range_succ,ih,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hr (Nat.le_succ K)))];ring

lemma variation_anti_sequence (r:ℕ→ℝ) (hr:Antitone r) (K:ℕ):variation r K=r 0-r K:=by
  unfold variation
  induction K with
  | zero=>simp
  | succ K ih=>rw [sum_range_succ,ih,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hr (Nat.le_succ K)))];ring

lemma variation_bounded_monotonic (r:ℕ→ℝ) (K:ℕ) (a b:ℝ)
    (hr:Monotone r∨Antitone r) (ha:∀ j,a≤r j) (hb:∀ j,r j≤b):variation r K≤b-a:=by
  rcases hr with h|h
  · rw [variation_mono_sequence r h]; linarith [ha 0,hb K]
  · rw [variation_anti_sequence r h]; linarith [ha K,hb 0]

/-- A five-interval telescoping identity, including discontinuous functions. -/
lemma split_five {E:Type*} [AddCommGroup E] (f:ℝ→E) {t:ℝ}
    (ht:t∈Icc (-Real.pi) (4*Real.pi)):
    f t=f (-Real.pi)+
      (f (clip (-Real.pi) 0 t)-f (-Real.pi))+
      (f (clip 0 Real.pi t)-f 0)+
      (f (clip Real.pi (2*Real.pi) t)-f Real.pi)+
      (f (clip (2*Real.pi) (3*Real.pi) t)-f (2*Real.pi))+
      (f (clip (3*Real.pi) (4*Real.pi) t)-f (3*Real.pi)):=by
  have p:=Real.pi_pos
  by_cases h0:t≤0
  · rw [clip_of_mem ⟨ht.1,h0⟩,clip_below h0,clip_below (by linarith:t≤Real.pi),
      clip_below (by linarith:t≤2*Real.pi),clip_below (by linarith:t≤3*Real.pi)]; abel
  by_cases h1:t≤Real.pi
  · rw [clip_above (by linarith:-Real.pi≤0) (by linarith:0≤t),clip_of_mem ⟨by linarith,h1⟩,
      clip_below h1,clip_below (by linarith:t≤2*Real.pi),clip_below (by linarith:t≤3*Real.pi)];abel
  by_cases h2:t≤2*Real.pi
  · rw [clip_above (by linarith:-Real.pi≤0) (by linarith:0≤t),
      clip_above (by linarith:0≤Real.pi) (by linarith:Real.pi≤t),
      clip_of_mem ⟨by linarith,h2⟩,clip_below h2,clip_below (by linarith:t≤3*Real.pi)];abel
  by_cases h3:t≤3*Real.pi
  · rw [clip_above (by linarith:-Real.pi≤0) (by linarith:0≤t),
      clip_above (by linarith:0≤Real.pi) (by linarith:Real.pi≤t),
      clip_above (by linarith:Real.pi≤2*Real.pi) (by linarith:2*Real.pi≤t),
      clip_of_mem ⟨by linarith,h3⟩,clip_below h3];abel
  · rw [clip_above (by linarith:-Real.pi≤0) (by linarith:0≤t),
      clip_above (by linarith:0≤Real.pi) (by linarith:Real.pi≤t),
      clip_above (by linarith:Real.pi≤2*Real.pi) (by linarith:2*Real.pi≤t),
      clip_above (by linarith:2*Real.pi≤3*Real.pi) (by linarith:3*Real.pi≤t),
      clip_of_mem ⟨by linarith,ht.2⟩];abel

lemma variation_split_five (f:ℝ→ℝ) (t:ℕ→ℝ) (K:ℕ)
    (ht:∀ j,t j∈Icc (-Real.pi) (4*Real.pi)):
    variation (f∘t) K ≤
      variation (f∘clip (-Real.pi) 0∘t) K+
      variation (f∘clip 0 Real.pi∘t) K+
      variation (f∘clip Real.pi (2*Real.pi)∘t) K+
      variation (f∘clip (2*Real.pi) (3*Real.pi)∘t) K+
      variation (f∘clip (3*Real.pi) (4*Real.pi)∘t) K:=by
  unfold variation
  simp only [←sum_add_distrib,Function.comp_apply]
  apply sum_le_sum
  intro j hj
  rw [split_five f (ht (j+1)),split_five f (ht j)]
  let d0 := f (clip (-Real.pi) 0 (t (j+1)))-f (clip (-Real.pi) 0 (t j))
  let d1 := f (clip 0 Real.pi (t (j+1)))-f (clip 0 Real.pi (t j))
  let d2 := f (clip Real.pi (2*Real.pi) (t (j+1)))-f (clip Real.pi (2*Real.pi) (t j))
  let d3 := f (clip (2*Real.pi) (3*Real.pi) (t (j+1)))-f (clip (2*Real.pi) (3*Real.pi) (t j))
  let d4 := f (clip (3*Real.pi) (4*Real.pi) (t (j+1)))-f (clip (3*Real.pi) (4*Real.pi) (t j))
  have he: f (-Real.pi)+(f (clip (-Real.pi) 0 (t (j+1)))-f (-Real.pi))+
      (f (clip 0 Real.pi (t (j+1)))-f 0)+(f (clip Real.pi (2*Real.pi) (t (j+1)))-f Real.pi)+
      (f (clip (2*Real.pi) (3*Real.pi) (t (j+1)))-f (2*Real.pi))+
      (f (clip (3*Real.pi) (4*Real.pi) (t (j+1)))-f (3*Real.pi))-
    (f (-Real.pi)+(f (clip (-Real.pi) 0 (t j))-f (-Real.pi))+
      (f (clip 0 Real.pi (t j))-f 0)+(f (clip Real.pi (2*Real.pi) (t j))-f Real.pi)+
      (f (clip (2*Real.pi) (3*Real.pi) (t j))-f (2*Real.pi))+
      (f (clip (3*Real.pi) (4*Real.pi) (t j))-f (3*Real.pi)))=d0+d1+d2+d3+d4:=by dsimp [d0,d1,d2,d3,d4];ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)) _)

lemma cos_mono_negative : MonotoneOn Real.cos (Icc (-Real.pi) 0):=by
  intro x hx y hy h
  rw [←Real.cos_neg x,←Real.cos_neg y]
  exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hy.2],by linarith [hy.1]⟩ ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)

lemma cos_anti_positive : AntitoneOn Real.cos (Icc 0 Real.pi):=Real.strictAntiOn_cos.antitoneOn

lemma cos_mono_second : MonotoneOn Real.cos (Icc Real.pi (2*Real.pi)):=by
  intro x hx y hy h
  have hx':x-Real.pi∈Icc 0 Real.pi:=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy':y-Real.pi∈Icc 0 Real.pi:=⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H:=cos_anti_positive hx' hy' (show x-Real.pi≤y-Real.pi by linarith)
  rw [Real.cos_sub_pi,Real.cos_sub_pi] at H
  linarith

lemma cos_anti_third : AntitoneOn Real.cos (Icc (2*Real.pi) (3*Real.pi)):=by
  intro x hx y hy h
  have hx':x-2*Real.pi∈Icc 0 Real.pi:=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy':y-2*Real.pi∈Icc 0 Real.pi:=⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H:=cos_anti_positive hx' hy' (show x-2*Real.pi≤y-2*Real.pi by linarith)
  simpa [Real.cos_sub_two_pi] using H

lemma cos_mono_fourth : MonotoneOn Real.cos (Icc (3*Real.pi) (4*Real.pi)):=by
  intro x hx y hy h
  have hx':x-2*Real.pi∈Icc Real.pi (2*Real.pi):=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy':y-2*Real.pi∈Icc Real.pi (2*Real.pi):=⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H:=cos_mono_second hx' hy' (show x-2*Real.pi≤y-2*Real.pi by linarith)
  simpa [Real.cos_sub_two_pi] using H

/-- Actual bounded monotone observable of a sinusoid, with arbitrary amplitude:
the entire turn has a fixed variation budget after clipping. -/
theorem cosine_monotone_observable_variation (φ:ℝ→ℝ) (A a b:ℝ)
    (hA:0≤A) (hφ:Monotone φ) (ha:∀ x,a≤φ x) (hb:∀ x,φ x≤b)
    (t:ℕ→ℝ) (htm:Monotone t) (ht:∀ j,t j∈Icc (-Real.pi) (4*Real.pi)) (K:ℕ):
    variation (fun j=>φ (A*Real.cos (t j))) K≤5*(b-a):=by
  let f:ℝ→ℝ:=fun s=>φ (A*Real.cos s)
  have H:=variation_split_five f t K ht
  have hMono {l r:ℝ} (hlr:l≤r) (hc:MonotoneOn Real.cos (Icc l r)):
      Monotone (f∘clip l r∘t):=by
    intro i j hij
    exact hφ (mul_le_mul_of_nonneg_left (hc (clip_mem hlr _) (clip_mem hlr _) (clip_monotone l r (htm hij))) hA)
  have hAnti {l r:ℝ} (hlr:l≤r) (hc:AntitoneOn Real.cos (Icc l r)):
      Antitone (f∘clip l r∘t):=by
    intro i j hij
    exact hφ (mul_le_mul_of_nonneg_left (hc (clip_mem hlr _) (clip_mem hlr _) (clip_monotone l r (htm hij))) hA)
  have hB {l r:ℝ} (hm:Monotone (f∘clip l r∘t)∨Antitone (f∘clip l r∘t)):
      variation (f∘clip l r∘t) K≤b-a:=variation_bounded_monotonic _ _ _ _ hm (fun _=>ha _) (fun _=>hb _)
  have p:=Real.pi_pos
  have h0:=hB (Or.inl (hMono (by linarith:-Real.pi≤0) cos_mono_negative))
  have h1:=hB (Or.inr (hAnti (by linarith:0≤Real.pi) cos_anti_positive))
  have h2:=hB (Or.inl (hMono (by linarith:Real.pi≤2*Real.pi) cos_mono_second))
  have h3:=hB (Or.inr (hAnti (by linarith:2*Real.pi≤3*Real.pi) cos_anti_third))
  have h4:=hB (Or.inl (hMono (by linarith:3*Real.pi≤4*Real.pi) cos_mono_fourth))
  change variation (f∘t) K≤_
  linarith

end
end R210.Actual
