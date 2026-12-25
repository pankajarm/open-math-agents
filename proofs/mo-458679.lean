import OMAStatements.S_mo_458679
import Mathlib

namespace OMA_H_S
open OMA.S_mo_458679 Finset

lemma mc (μ : Shape) (i : ℕ) : i ∈ corners μ ↔ μ (i+1) < μ i := by
  simp only [corners, mem_filter, Finsupp.mem_support_iff]
  omega

lemma mp (μ : Shape) (p : ℕ) : p ∈ places μ ↔ p = 0 ∨ μ p < μ (p-1) := by
  simp only [places, mem_insert, mem_image, mc]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hi)
  · rintro (h | h)
    · exact Or.inl h
    · rcases p with _ | i
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by simpa using h, rfl⟩

lemma ua (μ : Shape) (p i : ℕ) : up μ p i = μ i + if p = i then 1 else 0 := by
  simp [up, Finsupp.single_apply]

lemma da (μ : Shape) (p i : ℕ) : down μ p i = μ i - if p = i then 1 else 0 := by
  simp [down, Finsupp.single_apply]

lemma dd (μ : Shape) (hμ : diagram μ) (r : ℕ) (hr : r ∈ corners μ) : diagram (down μ r) := by
  intro i
  rw [mc] at hr
  have := hμ i
  rw [da, da]
  split_ifs <;> subst_vars <;> omega

lemma tc (n : ℕ) : ∀ (μ : Shape) (f g : Word → ℕ), (∀ w, w.length = n → f w = g w) →
    tableaux n μ f = tableaux n μ g := by
  induction n with
  | zero =>
    intro μ f g h
    simp only [tableaux, h [] rfl]
  | succ n ih =>
    intro μ f g h
    simp only [tableaux]
    exact sum_congr rfl (fun r _ => ih _ _ _ (fun w hw => h _ (by simp [hw])))

lemma tadd (n : ℕ) : ∀ (μ : Shape) (f g : Word → ℕ),
    tableaux n μ (fun w => f w + g w) = tableaux n μ f + tableaux n μ g := by
  induction n with
  | zero =>
    intro μ f g
    simp only [tableaux]
    split_ifs <;> rfl
  | succ n ih =>
    intro μ f g
    simp only [tableaux]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun r _ => ih _ _ _)

lemma tr_cons (r : ℕ) (w : Word) (F : Test) :
    trials (r::w) F = F 0 (0::r::w) + trials w (pull r F) := rfl

lemma claim1 (n : ℕ) : ∀ μ F, diagram μ →
    enlarged n μ F = tableaux n μ (fun w => trials w F) := by
  induction n with
  | zero =>
    intro μ F hμ
    by_cases h0 : μ = 0
    · subst h0
      have hp : places (0 : Shape) = {0} := by
        ext p; rw [mp]; simp
      have hc : corners (up (0:Shape) 0) = {0} := by
        ext c; rw [mc, ua, ua, mem_singleton]; simp
        split_ifs <;> omega
      have hd : down (up (0:Shape) 0) 0 = 0 := by
        ext i; rw [da, ua]; simp
      simp [enlarged, tableaux, hp, hc, hd, trials, older]
    · have h1 : 0 < μ 0 := by
        by_contra h
        apply h0
        have : ∀ i, μ i = 0 := by
          intro i
          induction i with
          | zero => omega
          | succ i ih => have := hμ i; omega
        ext i; simp [this i]
      simp only [enlarged, tableaux, if_neg h0]
      apply sum_eq_zero
      intro p _
      apply sum_eq_zero
      intro c _
      rw [if_neg]
      intro h
      have a := DFunLike.congr_fun h 0
      have b := DFunLike.congr_fun h p
      rw [da, ua] at a b
      simp only [Finsupp.coe_zero, Pi.zero_apply] at a b
      rcases eq_or_ne p 0 with hp | hp
      · subst hp
        split_ifs at a b <;> omega
      · split_ifs at a b <;> omega
  | succ n ih =>
    intro μ F hμ
    have R : tableaux (n+1) μ (fun w => trials w F) =
        tableaux (n+1) μ (fun w => F 0 (0::w)) +
        ∑ r ∈ corners μ, enlarged n (down μ r) (pull r F) := by
      simp only [tableaux]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      rw [ih _ _ (dd μ hμ r hr), ← tadd]
      rfl
    rw [R]
    unfold enlarged
    have E : ∀ p, tableaux (n+1+1) (up μ p) (F p) =
        ∑ c ∈ corners (up μ p), tableaux (n+1) (down (up μ p) c) (fun w => F p (c::w)) :=
      fun _ => rfl
    rw [sum_congr rfl (fun p _ => E p), sum_sigma', sum_sigma']
    have h00 : (⟨0, 0⟩ : Σ _ : ℕ, ℕ) ∈ (places μ).sigma (fun p => corners (up μ p)) := by
      rw [mem_sigma, mp, mc, ua, ua]
      refine ⟨Or.inl rfl, ?_⟩
      have := hμ 0
      simp
      omega
    rw [← add_sum_erase _ _ h00]
    congr 1
    · have : down (up μ 0) 0 = μ := by
        ext i; rw [da, ua]; omega
      simp only [this]
    · symm
      refine sum_bij' (fun x _ => ⟨mark x.1 x.2, row x.1 x.2⟩)
        (fun y _ => if y.1 = y.2 then ⟨y.1 - 1, y.1 - 1⟩ else ⟨y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨r, q⟩ hx
        rw [mem_sigma] at hx
        obtain ⟨hr, hq⟩ := hx
        rw [mc] at hr
        rw [mp, da, da] at hq
        dsimp only at hr hq
        rw [mem_erase, mem_sigma, mp, mc, ua, ua]
        by_cases h : q = r
        · subst h
          simp only [mark, row, if_true]
          refine ⟨by simp, Or.inr (by simpa using hr), ?_⟩
          have := hμ (q+1)
          ((try dsimp only at *); (try subst_vars); (try simp only [if_true] at *); first | omega | (split_ifs at * <;> (try subst_vars) <;> (try simp only [Nat.add_sub_cancel] at *) <;> omega))
        · simp only [mark, row, if_neg h]
          refine ⟨?_, ?_, ?_⟩
          · intro e
            simp only [Sigma.mk.injEq, heq_eq_eq] at e
            ((try dsimp only at *); (try subst_vars); (try simp only [if_true] at *); first | omega | (split_ifs at * <;> (try subst_vars) <;> (try simp only [Nat.add_sub_cancel] at *) <;> omega))
          · try dsimp only at hq ⊢
            rw [if_neg (Ne.symm h)] at hq
            rcases hq with hq | hq
            · exact Or.inl hq
            · right; split_ifs at hq <;> omega
          · try dsimp only at hq ⊢
            by_cases e : q = r+1
            · subst e
              rcases hq with hq | hq
              · omega
              · rw [if_neg (by omega), Nat.add_sub_cancel, if_pos rfl] at hq
                rw [if_pos rfl]; omega
            · rw [if_neg e]; omega
      · rintro ⟨p, c⟩ hy
        rw [mem_erase, mem_sigma, mp, mc, ua, ua] at hy
        obtain ⟨hne, hp, hc⟩ := hy
        dsimp only at hne hp hc ⊢
        by_cases h : p = c
        · subst h
          have p0 : p ≠ 0 := by
            intro e; subst e; exact hne rfl
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p0
          simp only [if_true, Nat.succ_eq_add_one, Nat.add_sub_cancel]
          have hr : μ (r+1) < μ r := by
            rcases hp with hp | hp
            · ((try dsimp only at *); (try subst_vars); (try simp only [if_true] at *); first | omega | (split_ifs at * <;> (try subst_vars) <;> (try simp only [Nat.add_sub_cancel] at *) <;> omega))
            · simpa using hp
          rw [mem_sigma, mc, mp, da, da]
          refine ⟨hr, ?_⟩
          rcases r with _ | s
          · exact Or.inl rfl
          · right
            have := hμ s
            simp only [Nat.add_sub_cancel]
            ((try dsimp only at *); (try subst_vars); (try simp only [if_true] at *); first | omega | (split_ifs at * <;> (try subst_vars) <;> (try simp only [Nat.add_sub_cancel] at *) <;> omega))
        · simp only [if_neg h]
          rw [mem_sigma, mc, mp, da, da]
          refine ⟨by ((try dsimp only at *); (try subst_vars); (try simp only [if_true] at *); first | omega | (split_ifs at * <;> (try subst_vars) <;> (try simp only [Nat.add_sub_cancel] at *) <;> omega)), ?_⟩
          rcases hp with hp | hp
          · exact Or.inl hp
          · by_cases p0 : p = 0
            · exact Or.inl p0
            · right
              rw [if_neg (Ne.symm h)]
              ((try dsimp only at *); (try subst_vars); (try simp only [if_true] at *); first | omega | (split_ifs at * <;> (try subst_vars) <;> (try simp only [Nat.add_sub_cancel] at *) <;> omega))
      · rintro ⟨r, q⟩ _
        by_cases h : q = r
        · subst h
          simp [mark, row]
        · simp [mark, row, h]
      · rintro ⟨p, c⟩ hy
        rw [mem_erase] at hy
        by_cases h : p = c
        · subst h
          have p0 : p ≠ 0 := by
            intro e; subst e; exact hy.1 rfl
          have e : p - 1 + 1 = p := by omega
          simp [mark, row, e]
        · simp [mark, row, h]
      · rintro ⟨r, q⟩ hx
        have : down (up μ (mark r q)) (row r q) = up (down μ r) q := by
          rw [mem_sigma, mc] at hx
          have hr : μ (r+1) < μ r := hx.1
          ext i
          rw [da, ua, ua, da]
          unfold mark row
          split_ifs <;> subst_vars <;> omega
        simp only [this]
        rfl

lemma trc (w : Word) : ∀ F G : Test, (∀ p u, u.length = w.length+1 → F p u = G p u) →
    trials w F = trials w G := by
  induction w with
  | nil =>
    intro F G h
    simp [trials, older, h 0 [0] rfl]
  | cons r w ih =>
    intro F G h
    rw [tr_cons, tr_cons, h 0 (0::r::w) (by simp)]
    congr 1
    exact ih _ _ (fun p u hu => h _ _ (by simp [hu]))

lemma trm (w : Word) : ∀ F G : Test, (∀ p u, F p u ≤ G p u) → trials w F ≤ trials w G := by
  induction w with
  | nil =>
    intro F G h
    simpa [trials, older] using h 0 [0]
  | cons r w ih =>
    intro F G h
    rw [tr_cons, tr_cons]
    exact add_le_add (h _ _) (ih _ _ (fun p u => h _ _))

lemma maj (r : ℕ) (w : Word) : major (r::w) = major w + if rise w r then w.length else 0 := rfl

lemma maj0 (w : Word) : major (0::w) = major w := by
  rw [maj]
  cases w <;> simp [rise]

lemma claim2 (w : Word) : ∀ f : ℕ → ℕ, trials w (fun _ u => f (major u)) =
    ∑ j ∈ range (w.length+1), f (major w + j) := by
  induction w with
  | nil => intro f; simp [trials, older, major, rise]
  | cons r w ih =>
    intro f
    set c := if rise w r then w.length+1 else 0 with hc
    have old : older w (pull r (fun _ u => f (major u))) =
        ∑ j ∈ range w.length, f (major w + (j+1) + c) := by
      cases w with
      | nil => simp [older]
      | cons s v =>
        have e : older (s::v) (pull r (fun _ u => f (major u))) =
            older (s::v) (fun _ u => f (major u + c)) := by
          apply trc v
          intro p u hu
          have key : rise (row s p :: u) (row r (mark s p)) = rise (s::v) r := by
            simp only [rise, row, mark]
            apply decide_eq_decide.2
            split_ifs <;> omega
          show f (major (row r (mark s p) :: row s p :: u)) = f (major (row s p :: u) + c)
          rw [maj, key, hc]
          simp [hu]
        rw [e]
        have h := ih (fun x => f (x + c))
        have t : trials (s::v) (fun _ u => f (major u + c)) =
            f (major (s::v) + c) + older (s::v) (fun _ u => f (major u + c)) := by
          unfold trials
          simp only [maj0]
        rw [t, sum_range_succ'] at h
        simp only [Nat.add_zero] at h
        omega
    have endt : pull r (fun _ u => f (major u)) 0 (0::w) = f (major w + (w.length+1)) := by
      show f (major (row r 0 :: 0 :: w)) = _
      have : rise (0::w) (row r 0) = true := by
        simp only [rise, row, decide_eq_true_eq]
        split_ifs <;> simp <;> omega
      rw [maj, this, maj0]
      simp
    have t : trials w (pull r (fun _ u => f (major u))) =
        pull r (fun _ u => f (major u)) 0 (0::w) +
        older w (pull r (fun _ u => f (major u))) := rfl
    rw [tr_cons, t, endt, old, maj0, List.length_cons]
    by_cases h : rise w r = true
    · have m : major (r::w) = major w + w.length := by rw [maj, if_pos h]
      rw [m, hc, if_pos h, sum_range_succ' _ (w.length+1), sum_range_succ' _ w.length]
      have : ∑ j ∈ range w.length, f (major w + (j+1) + (w.length+1)) =
          ∑ k ∈ range w.length, f (major w + w.length + (k+1+1)) :=
        sum_congr rfl (fun j _ => by congr 1; omega)
      rw [this]
      simp only [Nat.add_zero, Nat.zero_add, Nat.add_assoc]
      omega
    · have m : major (r::w) = major w := by rw [maj, if_neg h, Nat.add_zero]
      rw [m, hc, if_neg h, sum_range_succ _ (w.length+1), sum_range_succ' _ w.length]
      simp only [Nat.add_zero]
      omega

lemma rot (h : ℕ → ℕ) (N : ℕ) (per : ∀ x, h (x+N) = h x) (M : ℕ) :
    ∑ j ∈ range N, h (M+j) = ∑ j ∈ range N, h j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← ih]
    have a := sum_range_succ (fun j => h (M+j)) N
    have b := sum_range_succ' (fun j => h (M+j)) N
    simp only [Nat.add_zero, per] at a b
    have : ∑ j ∈ range N, h (M+1+j) = ∑ j ∈ range N, h (M+(j+1)) :=
      sum_congr rfl (fun j _ => by congr 1; omega)
    omega

lemma claim3 (w : Word) (r : ℕ) (hr : r ≤ w.length) : trials w (residue w.length r) = 1 := by
  have h := claim2 w (fun x => if x % (w.length+1) = r then 1 else 0)
  unfold residue
  rw [h, rot (fun x => if x % (w.length+1) = r then 1 else 0) (w.length+1)
    (fun x => by simp only [Nat.add_mod_right])]
  rw [sum_eq_single r]
  · rw [if_pos (Nat.mod_eq_of_lt (by omega))]
  · intro b hb hne
    rw [mem_range] at hb
    rw [if_neg]
    rw [Nat.mod_eq_of_lt hb]; exact hne
  · intro h
    exact absurd (mem_range.2 (by omega)) h

end OMA_H_S

open OMA.S_mo_458679 Finset OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_458679.main := by
  refine ⟨fun n μ F h => claim1 n μ F h, claim2, claim3, ?_, ?_⟩
  · intro n μ r hμ hr
    rw [claim1 n μ _ hμ]
    apply tc
    intro w hw
    subst hw
    exact claim3 w r hr
  · intro n μ d r hμ hr
    rw [claim1 n μ _ hμ]
    apply tc
    intro w hw
    subst hw
    have h1 : trials w (firstRows w.length d r) ≤ trials w (residue w.length r) := by
      apply trm
      intro p u
      unfold firstRows
      split_ifs <;> omega
    rw [claim3 w r hr] at h1
    split_ifs <;> omega
