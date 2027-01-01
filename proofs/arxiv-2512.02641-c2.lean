import OMAStatements.S_arxiv_2512_02641_c2
import Mathlib

namespace W28c
open OMA.S_arxiv_2512_02641_c2

noncomputable def G {k : ℕ} (ρ : ℝ) (t : Fin k → ℝ) (F : Finset (Fin k)) : ℝ :=
  ∑ m ∈ F, t m * ρ ^ (F.filter (· < m)).card

lemma G_map {k : ℕ} (ρ : ℝ) (t : Fin (k + 1) → ℝ) (F : Finset (Fin k)) :
    G ρ t (F.map (Fin.succEmb k)) = G ρ (fun m => t m.succ) F := by
  unfold G
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.filter_map, Finset.card_map]
  simp [Function.comp_def]

lemma G_cons {k : ℕ} (ρ : ℝ) (t : Fin (k + 1) → ℝ) (F : Finset (Fin k)) :
    G ρ t (insert 0 (F.map (Fin.succEmb k))) = t 0 + ρ * G ρ (fun m => t m.succ) F := by
  have h0 : (0 : Fin (k + 1)) ∉ F.map (Fin.succEmb k) := by
    simp [Fin.succ_ne_zero]
  rw [← G_map]
  unfold G
  rw [Finset.sum_insert h0, Finset.mul_sum]
  congr 1
  · have : (insert 0 (F.map (Fin.succEmb k))).filter (· < (0 : Fin (k + 1))) = ∅ := by
      ext z; simp
    rw [this]; simp
  · apply Finset.sum_congr rfl
    intro m hm
    have hm0 : (0 : Fin (k + 1)) < m := by
      rw [Fin.pos_iff_ne_zero]; rintro rfl; exact h0 hm
    rw [Finset.filter_insert, if_pos hm0, Finset.card_insert_of_notMem
      (fun h => h0 (Finset.mem_filter.1 h).1), pow_succ]
    ring

/-- The upper bound: if all forms are at most `r`, then `∑ b t` is at most `r/p` times some `G F`. -/
lemma upper (p c : ℝ) (hp : 0 < p) :
    ∀ (k : ℕ) (t b : Fin k → ℝ) (r : ℝ), (∀ m, 0 ≤ b m) →
      (∀ m, p * b m + c * ∑ j ∈ Finset.univ.filter (· < m), b j ≤ r) →
      ∃ F : Finset (Fin k), ∑ m, b m * t m ≤ r / p * G (1 - c / p) t F := by
  intro k
  induction k with
  | zero => intro t b r _ _; exact ⟨∅, by simp [G]⟩
  | succ k ih =>
    intro t b r hb hr
    obtain ⟨F, hF⟩ := ih (fun m => t m.succ) (fun m => b m.succ) (r - c * b 0)
      (fun m => hb _) (fun m => by
        have h := hr m.succ
        have e : ∑ j ∈ Finset.univ.filter (· < m.succ), b j
            = b 0 + ∑ j ∈ Finset.univ.filter (· < m), b j.succ := by
          rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
          simp
        rw [e] at h
        linarith)
    have h0 : p * b 0 ≤ r := by
      have h := hr 0
      have e : Finset.univ.filter (· < (0 : Fin (k + 1))) = ∅ := by ext z; simp
      rw [e] at h
      simpa using h
    have hb0 := hb 0
    set g := G (1 - c / p) (fun m => t m.succ) F with hg
    rw [Fin.sum_univ_succ]
    have hbp : b 0 ≤ r / p := by rw [le_div_iff₀ hp]; linarith
    have e1 : (r - c * b 0) / p * g = r / p * g - b 0 * (c / p * g) := by field_simp
    rw [e1] at hF
    by_cases hc : c / p * g ≤ t 0
    · refine ⟨insert 0 (F.map (Fin.succEmb k)), ?_⟩
      rw [G_cons, ← hg]
      have := mul_le_mul_of_nonneg_right hbp (sub_nonneg.2 hc)
      nlinarith
    · refine ⟨F.map (Fin.succEmb k), ?_⟩
      rw [G_map, ← hg]
      have := mul_nonneg hb0 (sub_nonneg.2 (not_le.1 hc).le)
      nlinarith

/-- Telescoping along a finite set. -/
lemma tele {k : ℕ} (ρ : ℝ) (F : Finset (Fin k)) :
    (1 - ρ) * ∑ m ∈ F, ρ ^ (F.filter (· < m)).card = 1 - ρ ^ F.card := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has]
    have e1 : (insert a s).filter (· < a) = s := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 (lt_irrefl _)
        · exact h
      · exact fun h => ⟨Or.inr h, ha z h⟩
    have e2 : ∑ m ∈ s, ρ ^ ((insert a s).filter (· < m)).card
        = ∑ m ∈ s, ρ ^ (s.filter (· < m)).card := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.filter_insert, if_neg (not_lt.2 (ha m hm).le)]
    rw [e1, e2, mul_add, ih, pow_succ]
    ring

/-- The extremal point for `F`. -/
noncomputable def pt {k : ℕ} (ρ q : ℝ) (F : Finset (Fin k)) (m : Fin k) : ℝ :=
  if m ∈ F then q * ρ ^ (F.filter (· < m)).card else 0

lemma pt_form {k : ℕ} {p c r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (h0 : 0 ≤ 1 - c / p)
    (F : Finset (Fin k)) (m : Fin k) :
    p * pt (1 - c / p) (r / p) F m
      + c * ∑ j ∈ Finset.univ.filter (· < m), pt (1 - c / p) (r / p) F j ≤ r := by
  have e : ∑ j ∈ Finset.univ.filter (· < m), pt (1 - c / p) (r / p) F j
      = r / p * ∑ j ∈ F.filter (· < m), (1 - c / p) ^ ((F.filter (· < m)).filter (· < j)).card := by
    unfold pt
    rw [← Finset.sum_filter, Finset.mul_sum]
    have e0 : (Finset.univ.filter (· < m)).filter (· ∈ F) = F.filter (· < m) := by
      ext z; simp [and_comm]
    rw [e0]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := (Finset.mem_filter.1 hj).2
    congr 3
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hjm⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have ht := tele (1 - c / p) (F.filter (· < m))
  rw [sub_sub_cancel] at ht
  have e2 : c * ∑ j ∈ Finset.univ.filter (· < m), pt (1 - c / p) (r / p) F j
      = r * (1 - (1 - c / p) ^ (F.filter (· < m)).card) := by
    rw [e, ← ht]; field_simp
  rw [e2]
  have hpw := pow_nonneg h0 (F.filter (· < m)).card
  unfold pt
  split_ifs
  · have : p * (r / p * (1 - c / p) ^ (F.filter (· < m)).card)
        = r * (1 - c / p) ^ (F.filter (· < m)).card := by field_simp
    rw [this]; linarith
  · nlinarith

lemma pt_sum {k : ℕ} (ρ q : ℝ) (t : Fin k → ℝ) (F : Finset (Fin k)) :
    ∑ m, pt ρ q F m * t m = q * G ρ t F := by
  unfold pt G
  rw [Finset.mul_sum]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro m _
  ring

lemma G_pos {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {t : Fin k → ℝ} (ht : ∀ m, 0 < t m) {F : Finset (Fin k)}
    (hF : F.Nonempty) : 0 < G ρ t F :=
  Finset.sum_pos (fun m _ => mul_pos (ht m) (pow_pos hρ _)) hF

theorem least {k : ℕ} (hk : 0 < k) {d s : ℝ} (hd : 1 < d) (hs : 1 / d < s) (hs1 : s < 1)
    (t : Fin k → ℝ) (ht : ∀ m, 0 < t m) :
    IsLeast (bigA d s '' simplex t)
      (⨅ F : {F : Finset (Fin k) // F.Nonempty}, value d s t F.1) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty {F : Finset (Fin k) // F.Nonempty} := ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have hp : 0 < (d - 1) * s := mul_pos (by linarith) hs0
  have hd1 : d - 1 ≠ 0 := by linarith
  have hρ : 1 - (d * s - 1) / ((d - 1) * s) = rho d s := by
    unfold rho; field_simp; ring
  have hρ0 : 0 < rho d s := div_pos (by linarith) hp
  have low : ∀ b ∈ simplex t,
      (⨅ F : {F : Finset (Fin k) // F.Nonempty}, value d s t F.1) ≤ bigA d s b := by
    intro b hb
    obtain ⟨F, hF⟩ := upper ((d - 1) * s) (d * s - 1) hp k t b (bigA d s b) hb.1
      (fun m => le_ciSup (f := form d s b) (Set.finite_range _).bddAbove m)
    rw [hb.2, hρ] at hF
    have hne : F.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp [G] at hF
      linarith
    have hG := G_pos hρ0 ht hne
    refine (ciInf_le (Set.finite_range _).bddBelow (⟨F, hne⟩ : {F : Finset (Fin k) // F.Nonempty})).trans ?_
    change (d - 1) * s / G (rho d s) t F ≤ _
    rw [div_le_iff₀ hG]
    rw [div_mul_eq_mul_div, le_div_iff₀ hp] at hF
    linarith
  refine ⟨?_, by rintro _ ⟨b, hb, rfl⟩; exact low b hb⟩
  obtain ⟨⟨F, hne⟩, hF⟩ := exists_eq_ciInf_of_finite
    (f := fun F : {F : Finset (Fin k) // F.Nonempty} => value d s t F.1)
  have hG := G_pos hρ0 ht hne
  have hv : value d s t F = (d - 1) * s / G (rho d s) t F := rfl
  have hr : 0 ≤ value d s t F := by rw [hv]; positivity
  have hmem : pt (rho d s) (value d s t F / ((d - 1) * s)) F ∈ simplex t := by
    refine ⟨fun m => ?_, ?_⟩
    · unfold pt; split_ifs <;> positivity
    · rw [pt_sum, hv, div_right_comm, div_self hp.ne', one_div, inv_mul_cancel₀ hG.ne']
  refine ⟨_, hmem, le_antisymm ?_ (low _ hmem)⟩
  simp only at hF
  rw [← hF]
  refine ciSup_le fun m => ?_
  have := pt_form (k := k) (c := d * s - 1) hp hr (by rw [hρ]; exact hρ0.le) F m
  rw [hρ] at this
  exact this

theorem equal {k : ℕ} (hk : 0 < k) {d s : ℝ} (hd : 1 < d) (hs : 1 / d < s) (hs1 : s < 1) :
    (⨅ F : {F : Finset (Fin k) // F.Nonempty}, value d s (fun _ : Fin k => (1 : ℝ)) F.1)
      = (d * s - 1) / (1 - rho d s ^ k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty {F : Finset (Fin k) // F.Nonempty} := ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have hp : 0 < (d - 1) * s := mul_pos (by linarith) hs0
  have hd1 : d - 1 ≠ 0 := by linarith
  have hc : 0 < d * s - 1 := by
    rw [div_lt_iff₀ (by linarith)] at hs; linarith
  have hρ0 : 0 < rho d s := div_pos (by linarith) hp
  have hρ1 : rho d s < 1 := by
    unfold rho; rw [div_lt_one hp]; linarith
  have hcp : (d - 1) * s * (1 - rho d s) = d * s - 1 := by
    unfold rho; field_simp; ring
  have hv : ∀ F : Finset (Fin k), F.Nonempty →
      value d s (fun _ : Fin k => (1 : ℝ)) F = (d * s - 1) / (1 - rho d s ^ F.card) := by
    intro F hF
    have h1 := tele (rho d s) F
    have h2 : 0 < 1 - rho d s ^ F.card :=
      sub_pos.2 (pow_lt_one₀ hρ0.le hρ1 (Finset.card_pos.2 hF).ne')
    have h3 := G_pos hρ0 (t := fun _ : Fin k => (1 : ℝ)) (fun _ => one_pos) hF
    unfold G at h3
    unfold value
    simp only [one_mul] at h3 ⊢
    rw [div_eq_div_iff h3.ne' h2.ne', ← h1, ← hcp]
    ring
  apply le_antisymm
  · refine (ciInf_le (Set.finite_range _).bddBelow
      (⟨Finset.univ, Finset.univ_nonempty⟩ : {F : Finset (Fin k) // F.Nonempty})).trans ?_
    rw [hv _ Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]
  · refine le_ciInf fun F => ?_
    rw [hv _ F.2]
    have h2 : 0 < 1 - rho d s ^ F.1.card :=
      sub_pos.2 (pow_lt_one₀ hρ0.le hρ1 (Finset.card_pos.2 F.2).ne')
    have h3 : rho d s ^ k ≤ rho d s ^ F.1.card :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (by simpa using Finset.card_le_univ F.1)
    exact div_le_div_of_nonneg_left hc.le h2 (by linarith)

end W28c

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02641_c2.main := by
  intro k d s hk hd hs hs1
  refine ⟨W28c.least hk hd hs hs1, ?_⟩
  rw [← W28c.equal hk hd hs hs1]
  exact W28c.least hk hd hs hs1 _ (fun _ => one_pos)
