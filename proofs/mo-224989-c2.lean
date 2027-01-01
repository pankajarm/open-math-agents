import OMAStatements.S_mo_224989_c2
import Mathlib

namespace MO224989C2

open OMA.S_mo_224989_c2

variable {p : ℕ} {L G R : Type} [AddCommGroup L] [AddCommGroup G] [AddCommGroup R]

theorem powers_succ_le (A : Type) [AddCommGroup A] (n : ℕ) :
    powers p A (n + 1) ≤ powers p A n := by
  rintro _ ⟨y, rfl⟩
  exact ⟨p • y, by rw [← mul_nsmul, ← pow_succ']⟩

theorem mem_powers_zero (A : Type) [AddCommGroup A] (a : A) : a ∈ powers p A 0 :=
  ⟨a, by simp⟩

theorem smul_mem_powers (A : Type) [AddCommGroup A] (n : ℕ) (a : A) :
    (p ^ n) • a ∈ powers p A n := ⟨a, rfl⟩

theorem cmap_apply {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (x : completion p A) (n : ℕ) (a : A) (h : (a : A ⧸ powers p A n) = x.1 n) :
    (cmap f x).1 n = ((f a : B) : B ⧸ powers p B n) := by
  show QuotientAddGroup.map _ _ f _ (x.1 n) = _
  rw [← h]; rfl

theorem tf (htf : ∀ r : R, p • r = 0 → r = 0) : ∀ n (r : R), (p ^ n) • r = 0 → r = 0 := by
  intro n
  induction n with
  | zero => intro r h; simpa using h
  | succ n ih =>
    intro r h
    rw [pow_succ, mul_nsmul] at h
    exact ih r (htf _ h)

theorem lemA (i : L →+ G) (q : G →+ R) (hi : Function.Injective i) (hex : i.range = q.ker)
    (htf : ∀ r : R, p • r = 0 → r = 0) (n : ℕ) (l : L) (h : i l ∈ powers p G n) :
    l ∈ powers p L n := by
  obtain ⟨g, hg⟩ := h
  have h0 : q (i l) = 0 := by
    have : i l ∈ q.ker := hex ▸ AddMonoidHom.mem_range.2 ⟨l, rfl⟩
    exact this
  rw [← hg, map_nsmul] at h0
  have hqg : g ∈ q.ker := tf htf n _ h0
  rw [← hex] at hqg
  obtain ⟨l', rfl⟩ := hqg
  exact ⟨l', hi (by rw [map_nsmul, hg])⟩

theorem lemB (i : L →+ G) (q : G →+ R) (hq : Function.Surjective q) (hex : i.range = q.ker)
    (n : ℕ) (g : G) (h : q g ∈ powers p R n) : ∃ l, g - i l ∈ powers p G n := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨g', rfl⟩ := hq r
  have : g - (p ^ n) • g' ∈ q.ker := by
    show q (g - (p ^ n) • g') = 0
    rw [map_sub, map_nsmul, hr, sub_self]
  rw [← hex] at this
  obtain ⟨l, hl⟩ := this
  exact ⟨l, by rw [hl, sub_sub_cancel]; exact smul_mem_powers G n g'⟩

theorem ext_step (q : G →+ R) (hq : Function.Surjective q) (z : completion p R) (n : ℕ) (g : G)
    (hg : ((q g : R) : R ⧸ powers p R n) = z.1 n) :
    ∃ g' : G, ((q g' : R) : R ⧸ powers p R (n + 1)) = z.1 (n + 1) ∧ g' - g ∈ powers p G n := by
  obtain ⟨r, h1, h2⟩ := z.2 n
  rw [← h1, QuotientAddGroup.eq_iff_sub_mem] at hg
  obtain ⟨r'', hr''⟩ := hg
  obtain ⟨g'', rfl⟩ := hq r''
  refine ⟨g - (p ^ n) • g'', ?_, ?_⟩
  · rw [← h2, map_sub, map_nsmul, hr'', sub_sub_cancel]
  · rw [sub_sub_cancel_left]
    exact neg_mem (smul_mem_powers G n g'')

noncomputable def lift (q : G →+ R) (hq : Function.Surjective q) (z : completion p R) :
    ∀ n : ℕ, {g : G // ((q g : R) : R ⧸ powers p R n) = z.1 n}
  | 0 => ⟨0, by
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z.1 0)
      rw [← hr, QuotientAddGroup.eq_iff_sub_mem]
      exact mem_powers_zero R _⟩
  | n + 1 =>
      ⟨Classical.choose (ext_step q hq z n (lift q hq z n).1 (lift q hq z n).2),
        (Classical.choose_spec (ext_step q hq z n (lift q hq z n).1 (lift q hq z n).2)).1⟩

theorem lift_diff (q : G →+ R) (hq : Function.Surjective q) (z : completion p R) (n : ℕ) :
    (lift q hq z (n + 1)).1 - (lift q hq z n).1 ∈ powers p G n :=
  (Classical.choose_spec (ext_step q hq z n (lift q hq z n).1 (lift q hq z n).2)).2

theorem surj (q : G →+ R) (hq : Function.Surjective q) :
    Function.Surjective (cmap (p := p) q) := by
  intro z
  refine ⟨⟨fun n => ((lift q hq z n).1 : G ⧸ powers p G n), fun n => ⟨(lift q hq z (n + 1)).1, ?_, rfl⟩⟩, ?_⟩
  · rw [QuotientAddGroup.eq_iff_sub_mem]
    exact lift_diff q hq z n
  · apply Subtype.ext
    funext n
    rw [cmap_apply q _ n (lift q hq z n).1 rfl]
    exact (lift q hq z n).2

theorem inj (i : L →+ G) (q : G →+ R) (hi : Function.Injective i) (hex : i.range = q.ker)
    (htf : ∀ r : R, p • r = 0 → r = 0) : Function.Injective (cmap (p := p) i) := by
  intro x x' hxx
  apply Subtype.ext
  funext n
  obtain ⟨a, ha, -⟩ := x.2 n
  obtain ⟨b, hb, -⟩ := x'.2 n
  have := congrArg (fun y : completion p G => y.1 n) hxx
  rw [cmap_apply i x n a ha, cmap_apply i x' n b hb, QuotientAddGroup.eq_iff_sub_mem,
    ← map_sub] at this
  rw [← ha, ← hb, QuotientAddGroup.eq_iff_sub_mem]
  exact lemA i q hi hex htf n _ this

theorem exact (i : L →+ G) (q : G →+ R) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hex : i.range = q.ker)
    (htf : ∀ r : R, p • r = 0 → r = 0) (y : completion p G) :
    cmap q y = 0 ↔ ∃ x, cmap i x = y := by
  constructor
  · intro hy
    have hg : ∀ n, ∃ g : G, (g : G ⧸ powers p G n) = y.1 n := fun n =>
      QuotientAddGroup.mk_surjective (y.1 n)
    choose g hg using hg
    have hl : ∀ n, ∃ l : L, g n - i l ∈ powers p G n := by
      intro n
      apply lemB i q hq hex n
      have := congrArg (fun w : completion p R => w.1 n) hy
      rw [cmap_apply q y n (g n) (hg n)] at this
      have h0 : ((0 : completion p R).1 n) = ((0 : R) : R ⧸ powers p R n) := rfl
      rw [h0, QuotientAddGroup.eq_iff_sub_mem, sub_zero] at this
      exact this
    choose l hl using hl
    refine ⟨⟨fun n => ((l n : L) : L ⧸ powers p L n), fun n => ⟨l (n + 1), ?_, rfl⟩⟩, ?_⟩
    · rw [QuotientAddGroup.eq_iff_sub_mem]
      apply lemA i q hi hex htf n
      obtain ⟨c, hc1, hc2⟩ := y.2 n
      rw [← hg n, QuotientAddGroup.eq_iff_sub_mem] at hc1
      rw [← hg (n + 1), QuotientAddGroup.eq_iff_sub_mem] at hc2
      have e : i (l (n + 1) - l n) = -(g (n + 1) - i (l (n + 1))) + -(c - g (n + 1)) + (c - g n)
          + (g n - i (l n)) := by rw [map_sub]; abel
      rw [e]
      exact add_mem (add_mem (add_mem (neg_mem (powers_succ_le G n (hl (n + 1))))
        (neg_mem (powers_succ_le G n hc2))) hc1) (hl n)
    · apply Subtype.ext
      funext n
      rw [cmap_apply i _ n (l n) rfl, ← hg n, QuotientAddGroup.eq_iff_sub_mem]
      rw [← neg_sub]
      exact neg_mem (hl n)
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    funext n
    obtain ⟨a, ha, -⟩ := x.2 n
    have h1 : (cmap i x).1 n = ((i a : G) : G ⧸ powers p G n) := cmap_apply i x n a ha
    rw [cmap_apply q (cmap i x) n (i a) h1.symm]
    have : i a ∈ q.ker := hex ▸ AddMonoidHom.mem_range.2 ⟨a, rfl⟩
    rw [show q (i a) = 0 from this]
    rfl

end MO224989C2

theorem OMA.solution : type_of% @OMA.S_mo_224989_c2.main := by
  intro p L G R _ _ _ i q hi hq hex htf
  exact ⟨MO224989C2.inj i q hi hex htf, MO224989C2.surj q hq, MO224989C2.exact i q hi hq hex htf⟩
