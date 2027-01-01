import OMAStatements.S_mo_179005_c2
import Mathlib

namespace P179005
open OMA.S_mo_179005_c2

private lemma exists_word {G : Type} [Group G] {S : Set G} (h : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g := by
  have hg : g ∈ Subgroup.closure S := by rw [h]; trivial
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hg
  obtain ⟨w, h1, h2⟩ := Submonoid.exists_list_of_mem_closure hg
  exact ⟨w, fun a ha => by simpa using h1 a ha, h2⟩

private lemma wd_le {G : Type} [Group G] {S : Set G} {x y : G} {w : List G}
    (h1 : ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) (h2 : w.prod = x⁻¹ * y) : wd S x y ≤ w.length :=
  Nat.sInf_le ⟨w, h1, h2, rfl⟩

private lemma wd_word {G : Type} [Group G] {S : Set G} (h : Subgroup.closure S = ⊤) (x y : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = x⁻¹ * y ∧ w.length = wd S x y := by
  obtain ⟨w, h1, h2⟩ := exists_word h (x⁻¹ * y)
  exact Nat.sInf_mem (s := {n | ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
    w.prod = x⁻¹ * y ∧ w.length = n}) ⟨_, w, h1, h2, rfl⟩

private lemma lip {G H : Type} [Group G] [Group H] {S : Set G} {T : Set H} (hS : FinGen S)
    (hT : FinGen T) (ψ : G →* H) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y, (wd T (ψ x) (ψ y) : ℝ) ≤ K * wd S x y := by
  choose u hu1 hu2 using fun g : G => exists_word hT.2 (ψ g)
  obtain ⟨K, hK⟩ := (hS.1.image fun g => (u g).length).bddAbove
  have hK' : ∀ g ∈ S, (u g).length ≤ K := fun g hg => hK ⟨g, hg, rfl⟩
  have key : ∀ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) → ∃ v : List H,
      (∀ a ∈ v, a ∈ T ∨ a⁻¹ ∈ T) ∧ v.prod = ψ w.prod ∧ v.length ≤ K * w.length := by
    intro w
    induction w with
    | nil => intro _; exact ⟨[], by simp, by simp, by simp⟩
    | cons a w ih =>
      intro h
      obtain ⟨v, hv1, hv2, hv3⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      have ha : ∃ t : List H, (∀ b ∈ t, b ∈ T ∨ b⁻¹ ∈ T) ∧ t.prod = ψ a ∧ t.length ≤ K := by
        rcases h a List.mem_cons_self with h | h
        · exact ⟨u a, hu1 a, hu2 a, hK' a h⟩
        · refine ⟨((u a⁻¹).map fun b => b⁻¹).reverse, ?_, ?_, ?_⟩
          · intro b hb
            simp only [List.mem_reverse, List.mem_map] at hb
            obtain ⟨d, hd, rfl⟩ := hb
            rw [inv_inv]
            exact (hu1 _ d hd).symm
          · rw [← List.prod_inv_reverse, hu2, map_inv, inv_inv]
          · simpa using hK' _ h
      obtain ⟨t, ht1, ht2, ht3⟩ := ha
      refine ⟨t ++ v, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact ht1 b hb
        · exact hv1 b hb
      · rw [List.prod_append, ht2, hv2, List.prod_cons, map_mul]
      · rw [List.length_append, List.length_cons, mul_add, mul_one]; omega
  refine ⟨K + 1, by positivity, fun x y => ?_⟩
  obtain ⟨w, h1, h2, h3⟩ := wd_word hS.2 x y
  obtain ⟨v, hv1, hv2, hv3⟩ := key w h1
  have h4 : wd T (ψ x) (ψ y) ≤ v.length := wd_le hv1 (by rw [hv2, h2, map_mul, map_inv])
  have h5 : wd T (ψ x) (ψ y) ≤ K * wd S x y := by rw [← h3]; exact h4.trans hv3
  have h6 : (wd T (ψ x) (ψ y) : ℝ) ≤ K * wd S x y := by exact_mod_cast h5
  have h7 : (0 : ℝ) ≤ wd S x y := Nat.cast_nonneg _
  linarith

private lemma pull {G H : Type} [Group G] [Group H] (φ : G →* H) {S : Set G} {T : Set H}
    (hS : FinGen S) (hT : FinGen T) (hD : ∃ D : ℝ, ∀ x y, (wd S x y : ℝ) ≤ D * wd T (φ x) (φ y))
    (h : Embeds T) : Embeds S := by
  obtain ⟨D, hD⟩ := hD
  obtain ⟨K, hK0, hK⟩ := lip hS hT φ
  obtain ⟨f, C, hC, hf⟩ := h
  refine ⟨fun g => f (φ g), C * (|D| + K), by positivity, fun x y => ⟨?_, ?_⟩⟩
  · have h1 := (hf (φ x) (φ y)).1
    have h2 : (0:ℝ) ≤ dist (f (φ x)) (f (φ y)) := dist_nonneg
    calc (wd S x y : ℝ) ≤ D * wd T (φ x) (φ y) := hD x y
      _ ≤ |D| * wd T (φ x) (φ y) := mul_le_mul_of_nonneg_right (le_abs_self D) (Nat.cast_nonneg _)
      _ ≤ |D| * (C * dist (f (φ x)) (f (φ y))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg D)
      _ ≤ _ := by
        have : 0 ≤ C * K * dist (f (φ x)) (f (φ y)) := by positivity
        linarith
  · have h1 := (hf (φ x) (φ y)).2
    have h3 : (0:ℝ) ≤ wd S x y := Nat.cast_nonneg _
    calc dist (f (φ x)) (f (φ y)) ≤ C * wd T (φ x) (φ y) := h1
      _ ≤ C * (K * wd S x y) := mul_le_mul_of_nonneg_left (hK x y) hC.le
      _ ≤ _ := by
        have : 0 ≤ C * |D| * (wd S x y : ℝ) := by positivity
        linarith

private lemma retr {G H : Type} [Group G] [Group H] (φ : G →* H) (ρ : H →* G)
    (h : ∀ g, ρ (φ g) = g) {S : Set G} {T : Set H} (hS : FinGen S) (hT : FinGen T)
    (hn : ¬ Embeds S) : ¬ Embeds T := by
  intro hE
  obtain ⟨K, _, hK⟩ := lip hT hS ρ
  exact hn (pull φ hS hT ⟨K, fun x y => by simpa [h] using hK (φ x) (φ y)⟩ hE)

end P179005

theorem OMA.solution : type_of% @OMA.S_mo_179005_c2.main := by
  open OMA.S_mo_179005_c2 P179005 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ S S' hS hS'
    constructor
    · intro h
      obtain ⟨K, _, hK⟩ := lip hS hS' (MonoidHom.id G)
      exact pull (MonoidHom.id G) hS' hS ⟨K, hK⟩ h
    · intro h
      obtain ⟨K, _, hK⟩ := lip hS' hS (MonoidHom.id G)
      exact pull (MonoidHom.id G) hS hS' ⟨K, hK⟩ h
  · intro G H _ _ φ S T hS hT hD hn hE
    exact hn (pull φ hS hT hD hE)
  · intro G H _ _ φ ρ h S T hS hT hn
    exact retr φ ρ h hS hT hn
  · intro G H _ _ S T hS hT hn
    exact retr (Monoid.Coprod.inl) (Monoid.Coprod.fst) (fun g => by simp) hS hT hn
  · intro G N _ _ α S T hS hT hn
    exact retr (SemidirectProduct.inr) (SemidirectProduct.rightHom) (fun g => by simp) hS hT hn
