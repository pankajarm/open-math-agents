import OMAStatements.S_arxiv_2411_17909
import Mathlib
open OMA.S_arxiv_2411_17909
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17909.main := by
  intro I h e
  constructor
  · intro w
    let d := w.min ⟨1,e⟩
    have hd : 0 < d := (h (w.min_mem ⟨1,e⟩)).1
    let S := AddSubmonoid.closure I
    have splitS : ∀ x ∈ S, x = 0 ∨ ∃ a ∈ I, ∃ b ∈ S, x = a + b := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | zero => exact Or.inl rfl
      | mem a ha => exact Or.inr ⟨a,ha,0,S.zero_mem,by simp⟩
      | add x y hx hy ix iy =>
        rcases ix with rfl | ⟨a,ha,b,hb,rfl⟩
        · simpa using iy
        · exact Or.inr ⟨a,ha,b+y,S.add_mem hb hy,add_assoc ..⟩
    have H : ∀ n : ℕ, Set.IsPWO {x ∈ (S : Set ℝ) | x ≤ n * d} := by
      intro n
      induction n with
      | zero =>
        apply (Set.finite_singleton (0:ℝ)).isPWO.mono
        rintro x ⟨hx,hx'⟩
        exact le_antisymm (by simpa using hx') (AddSubmonoid.closure_induction (motive := fun x _ => 0 ≤ x) (fun a ha => (h ha).1.le) le_rfl (fun _ _ _ _ => add_nonneg) hx)
      | succ n ih =>
        apply ((Set.finite_singleton (0:ℝ)).isPWO |>.union ((Set.isPWO_iff_isWF.mpr w |>.prod ih).image_of_monotone (f := fun p => p.1 + p.2) (fun _ _ l => add_le_add l.1 l.2))).mono
        rintro x ⟨hx,hx'⟩
        rcases splitS x hx with rfl | ⟨a,ha,b,hb,rfl⟩
        · exact Or.inl rfl
        · have l : d ≤ a := w.min_le _ ha
          exact Or.inr ⟨(a,b),⟨ha,hb,by push_cast at hx'; linarith⟩,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
    have B := (H n).mono (s := (S : Set ℝ) ∩ Set.Icc 0 1) (fun x hx => ⟨hx.1,hx.2.2.trans ((div_lt_iff₀ hd).mp hn).le⟩)
    apply ((Set.isPWO_of_wellQuasiOrderedLE (Set.Ici (1:ℕ))).prod B |>.image_of_monotoneOn (f := fun p => ((p.1:ℝ)-1+p.2)/p.1) ?_).isWF
    rintro ⟨m,x⟩ hm ⟨k,y⟩ hk ⟨l,t⟩
    have u : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm.1)
    have v : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk.1)
    have z : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k from l)
    change x ≤ y at t
    change ((m:ℝ)-1+x)/m ≤ ((k:ℝ)-1+y)/k
    rw [div_le_div_iff₀ u v]
    nlinarith [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr hm.2.2.2), mul_nonneg u.le (sub_nonneg.mpr t)]
  · intro w
    apply w.mono
    intro x hx
    exact ⟨(1,x),⟨show (1:ℕ) ≤ 1 from le_rfl,AddSubmonoid.subset_closure hx,(h hx).1.le,(h hx).2⟩,by simp⟩
