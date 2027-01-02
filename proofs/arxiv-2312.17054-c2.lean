import OMAStatements.S_arxiv_2312_17054_c2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2312_17054_c2

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_17054_c2.main := by
  intro I _ _
  have comm (f : Finset I → ℝ) (s : Finset I) :
      lower (wedge f) s - wedge (lower f) s =
        ((Fintype.card I : ℝ) - 2*s.card) * f s := by
    have up : lower (wedge f) s =
        ∑ i ∈ sᶜ, (f s + ∑ j ∈ s, f (insert i (s.erase j))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_compl.mp hi
      rw [wedge,Finset.sum_insert h,Finset.erase_insert h]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction)]
    have down : wedge (lower f) s =
        ∑ j ∈ s, (f s + ∑ i ∈ sᶜ, f (insert i (s.erase j))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hh : j ∉ sᶜ := by simpa using hj
      rw [lower,Finset.compl_erase,Finset.sum_insert hh,Finset.insert_erase hj]
    rw [up,down,Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_comm (s := sᶜ) (t := s),Finset.sum_const,Finset.sum_const]
    have hn : (s.card:ℝ) + (sᶜ.card:ℝ) = Fintype.card I := by
      exact_mod_cast Finset.card_add_card_compl s
    rw [nsmul_eq_mul,nsmul_eq_mul,← hn]
    ring
  have solve (r : ℕ) (hr : 2*r < Fintype.card I) (c : ℝ) (hc : 0 ≤ c)
      (g : Finset I → ℝ) :
      ∃ h : Finset I → ℝ,
        (∀ s : Finset I, s.card = r → lower (wedge h) s + c*h s = g s) ∧
        (∀ f : Finset I → ℝ,
          (∀ s : Finset I, s.card = r → lower (wedge f) s + c*f s = g s) →
          ∀ s : Finset I, s.card = r → f s = h s) := by
    induction r using Nat.strong_induction_on generalizing c g with
    | h r ih =>
      let b : ℝ := (Fintype.card I : ℝ) - 2*r + c
      have hb : 0 < b := by
        have h0 : 2*(r:ℝ) < Fintype.card I := by exact_mod_cast hr
        unfold b
        linarith
      have shift (f : Finset I → ℝ) (s : Finset I) (hs : s.card = r) :
          lower (wedge f) s + c*f s = wedge (lower f) s + b*f s := by
        have hm := comm f s
        rw [hs] at hm
        unfold b
        linarith
      obtain ⟨v,hv,huniq⟩ : ∃ v : Finset I → ℝ,
          (∀ t : Finset I, t.card+1 = r → lower (wedge v) t + b*v t = lower g t) ∧
          (∀ f : Finset I → ℝ,
            (∀ t : Finset I, t.card+1 = r → lower (wedge f) t + b*f t = lower g t) →
            ∀ t : Finset I, t.card+1 = r → f t = v t) := by
        by_cases hz : r = 0
        · exact ⟨fun _ => 0, by intros; omega, by intros; omega⟩
        · obtain ⟨v,hv,hu⟩ := ih (r-1) (by omega) (by omega) b hb.le (lower g)
          refine ⟨v,fun t ht => hv t (by omega),?_⟩
          exact fun f hf t ht => hu f (fun u _ => hf u (by omega)) t (by omega)
      let h : Finset I → ℝ := fun s => (g s - wedge v s)/b
      have wh (s : Finset I) (hs : s.card = r) : wedge (lower h) s = wedge v s := by
        apply Finset.sum_congr rfl
        intro i hi
        have ht : (s.erase i).card+1 = r := (Finset.card_erase_add_one hi).trans hs
        have he := hv (s.erase i) ht
        unfold lower at he ⊢
        dsimp only [h]
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul,← div_eq_mul_inv,Finset.sum_sub_distrib]
        apply (div_eq_iff hb.ne').mpr
        linarith
      refine ⟨h,?_,?_⟩
      · intro s hs
        rw [shift h s hs,wh s hs,show b*h s = g s - wedge v s from
          mul_div_cancel₀ _ hb.ne']
        ring
      · intro f hf s hs
        have he (t : Finset I) (ht : t.card + 1 = r) :
            lower (wedge (lower f)) t + b*lower f t = lower g t := by
          simp only [lower,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          have hi0 := Finset.mem_compl.mp hi
          have hi' : (insert i t).card = r := (Finset.card_insert_of_notMem hi0).trans ht
          exact (shift f _ hi').symm.trans (hf _ hi')
        have he' : wedge (lower f) s = wedge v s := by
          apply Finset.sum_congr rfl
          intro i hi
          exact huniq _ he _ ((Finset.card_erase_add_one hi).trans hs)
        have hm := hf s hs
        rw [shift f s hs,he'] at hm
        apply (eq_div_iff hb.ne').mpr
        linarith
  have onto (r : ℕ) (hr : 2*r < Fintype.card I) (g : Finset I → ℝ) :
      ∃ h : Finset I → ℝ, ∀ s : Finset I, s.card = r → lower h s = g s := by
    obtain ⟨h,hh,_⟩ := solve r hr 0 le_rfl g
    exact ⟨wedge h,fun s hs => by simpa using hh s hs⟩
  refine ⟨comm,?_,?_⟩
  · intro r hr
    refine ⟨?_,onto r hr⟩
    intro f hf s hs
    obtain ⟨h,_,hu⟩ := solve r hr 0 le_rfl (fun _ => 0)
    have h0 := hu (fun _ => 0) (by simp [lower,wedge]) s hs
    refine (hu f ?_ s hs).trans h0.symm
    intro t ht
    rw [zero_mul,add_zero]
    apply Finset.sum_eq_zero
    intro i hi
    exact hf _ ((Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)).trans
      (by rw [ht]))
  · intro r hr hmid g
    obtain ⟨h,hh⟩ := onto (Fintype.card I-r) (by omega) (fun s => g sᶜ)
    refine ⟨fun s => h sᶜ,?_⟩
    intro s hs
    have h0 := hh sᶜ (by rw [Finset.card_compl,hs])
    simpa [wedge,lower,Finset.compl_erase] using h0
