import OMAStatements.S_no_three_in_line_in_three_dimensional_grid

namespace OMA.S_no_three_in_line_in_three_dimensional_grid.SolK2
open OMA.S_no_three_in_line_in_three_dimensional_grid

def g (t : ℕ × ℕ × ℕ) : Space := gridPoint t.1 t.2.1 t.2.2

lemma g0 (t : ℕ × ℕ × ℕ) : (g t) 0 = t.1 := by simp [g, gridPoint]
lemma g1 (t : ℕ × ℕ × ℕ) : (g t) 1 = t.2.1 := by simp [g, gridPoint]
lemma g2 (t : ℕ × ℕ × ℕ) : (g t) 2 = t.2.2 := by simp [g, gridPoint]

lemma g_inj : Function.Injective g := by
  intro a b h
  have h0 := congrArg (fun p : Space => p 0) h
  have h1 := congrArg (fun p : Space => p 1) h
  have h2 := congrArg (fun p : Space => p 2) h
  simp only [g0, g1, g2, Nat.cast_inj] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

lemma col_cross (a b c : ℕ × ℕ × ℕ) (h : Collinear ℝ ({g a, g b, g c} : Set Space)) :
    ∀ i j : Fin 3, ((g b) i - (g a) i) * ((g c) j - (g a) j) =
      ((g b) j - (g a) j) * ((g c) i - (g a) i) := by
  rw [collinear_iff_of_mem (p₀ := g a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, hs⟩ := hv (g b) (by simp)
  obtain ⟨t, ht⟩ := hv (g c) (by simp)
  intro i j
  have e1 : ∀ k, (g b) k - (g a) k = s * v k := by
    intro k; rw [hs]; simp
  have e2 : ∀ k, (g c) k - (g a) k = t * v k := by
    intro k; rw [ht]; simp
  rw [e1, e1, e2, e2]; ring

def ncol (a b c : ℕ × ℕ × ℕ) : Bool :=
  let u0 : ℤ := (b.1 : ℤ) - a.1
  let u1 : ℤ := (b.2.1 : ℤ) - a.2.1
  let u2 : ℤ := (b.2.2 : ℤ) - a.2.2
  let v0 : ℤ := (c.1 : ℤ) - a.1
  let v1 : ℤ := (c.2.1 : ℤ) - a.2.1
  let v2 : ℤ := (c.2.2 : ℤ) - a.2.2
  !((u0 * v1 == u1 * v0) && (u0 * v2 == u2 * v0) && (u1 * v2 == u2 * v1))

lemma ncol_spec (a b c : ℕ × ℕ × ℕ) (h : ncol a b c = true) :
    ¬ Collinear ℝ ({g a, g b, g c} : Set Space) := by
  intro hc
  have h01 := col_cross a b c hc 0 1
  have h02 := col_cross a b c hc 0 2
  have h12 := col_cross a b c hc 1 2
  simp only [g0, g1, g2] at h01 h02 h12
  have i01 : ((b.1 : ℤ) - a.1) * ((c.2.1 : ℤ) - a.2.1) = ((b.2.1 : ℤ) - a.2.1) * ((c.1 : ℤ) - a.1) := by
    exact_mod_cast h01
  have i02 : ((b.1 : ℤ) - a.1) * ((c.2.2 : ℤ) - a.2.2) = ((b.2.2 : ℤ) - a.2.2) * ((c.1 : ℤ) - a.1) := by
    exact_mod_cast h02
  have i12 : ((b.2.1 : ℤ) - a.2.1) * ((c.2.2 : ℤ) - a.2.2) = ((b.2.2 : ℤ) - a.2.2) * ((c.2.1 : ℤ) - a.2.1) := by
    exact_mod_cast h12
  simp [ncol, i01, i02, i12] at h

def pairB {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (f a) && pairB f as

lemma pairB_spec {α : Type} (f : α → α → Bool) (xs : List α) (h : pairB f xs = true) :
    xs.Pairwise (fun a b => f a b = true) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [pairB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, ih h.2⟩

def chk : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | a :: l => pairB (ncol a) l && chk l

def Tri {α : Type} (R : α → α → α → Prop) : List α → Prop
  | [] => True
  | p :: l => l.Pairwise (R p) ∧ Tri R l

lemma chk_tri (l : List (ℕ × ℕ × ℕ)) (h : chk l = true) :
    Tri (fun a b c => ¬ Collinear ℝ ({g a, g b, g c} : Set Space)) l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    simp only [chk, Bool.and_eq_true] at h
    exact ⟨(pairB_spec _ _ h.1).imp (fun hh => ncol_spec _ _ _ hh), ih h.2⟩

lemma pw_mem {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) : R a b := by
  induction l with
  | nil => simp at ha
  | cons p l ih =>
    obtain ⟨hd, tl⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ma
    · rcases List.mem_cons.1 hb with rfl | mb
      · exact absurd rfl ne
      · exact hd b mb
    · rcases List.mem_cons.1 hb with rfl | mb
      · exact hs _ _ (hd a ma)
      · exact ih tl ma mb

lemma tri_all {α : Type} (R : α → α → α → Prop) (h12 : ∀ a b c, R a b c → R b a c)
    (h23 : ∀ a b c, R a b c → R a c b) (l : List α) (h : Tri R l) :
    ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a ≠ b → b ≠ c → a ≠ c → R a b c := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons p l ih =>
    obtain ⟨hd, tl⟩ := h
    have hp : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → R p u v := fun u hu v hv huv =>
      pw_mem (fun x y hxy => h23 _ _ _ hxy) hd hu hv huv
    intro a ha b hb c hc ab bc ac
    rcases List.mem_cons.1 ha with rfl | ma
    · exact hp b ((List.mem_cons.1 hb).resolve_left (Ne.symm ab)) c
        ((List.mem_cons.1 hc).resolve_left (Ne.symm ac)) bc
    · rcases List.mem_cons.1 hb with rfl | mb
      · exact h12 _ _ _ (hp a ma c ((List.mem_cons.1 hc).resolve_left (Ne.symm bc)) ac)
      · rcases List.mem_cons.1 hc with rfl | mc
        · exact h23 _ _ _ (h12 _ _ _ (hp a ma b mb ab))
        · exact ih tl a ma b mb c mc ab bc ac

def L : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 5), (0, 1, 1), (0, 1, 3), (0, 2, 4), (0, 2, 5), (0, 3, 0), (0, 3, 4), (0, 4, 1), (0, 4, 2), (0, 5, 3), (0, 5, 6), (1, 0, 1), (1, 0, 3), (1, 1, 3), (1, 2, 2), (1, 2, 6), (1, 3, 0), (1, 4, 4), (1, 4, 5), (1, 5, 2), (1, 5, 4), (1, 6, 1), (1, 6, 5), (2, 0, 4), (2, 0, 5), (2, 1, 2), (2, 1, 6), (2, 4, 0), (2, 4, 3), (2, 5, 0), (2, 5, 3), (3, 0, 0), (3, 0, 4), (3, 1, 0), (3, 3, 6), (3, 4, 6), (3, 5, 1), (3, 5, 5), (3, 6, 3), (3, 6, 5), (4, 0, 1), (4, 0, 2), (4, 1, 4), (4, 1, 5), (4, 2, 0), (4, 2, 3), (4, 3, 6), (4, 4, 0), (4, 4, 2), (4, 6, 3), (4, 6, 6), (5, 0, 3), (5, 0, 6), (5, 1, 2), (5, 1, 4), (5, 2, 0), (5, 2, 3), (5, 3, 1), (5, 3, 5), (5, 5, 4), (5, 5, 5), (5, 6, 0), (5, 6, 2), (6, 1, 1), (6, 1, 5), (6, 3, 3), (6, 3, 5), (6, 4, 3), (6, 4, 6), (6, 5, 0), (6, 5, 2), (6, 6, 2), (6, 6, 4)]

lemma L_chk : chk L = true := by decide +kernel

lemma L_nodup : L.Nodup := by decide +kernel

lemma L_lt : ∀ t ∈ L, t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7 := by decide +kernel

lemma L_len : L.length = 74 := by decide +kernel

end OMA.S_no_three_in_line_in_three_dimensional_grid.SolK2

open OMA.S_no_three_in_line_in_three_dimensional_grid.SolK2 in
theorem OMA.solution : type_of% @OMA.S_no_three_in_line_in_three_dimensional_grid.main := by
  open OMA.S_no_three_in_line_in_three_dimensional_grid in
  · let S : Finset Space := (L.map g).toFinset
    have hcard : S.card = 74 := by
      rw [List.toFinset_card_of_nodup (L_nodup.map g_inj), List.length_map, L_len]
    have hsub : S ⊆ grid 7 := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      obtain ⟨h0, h1, h2⟩ := L_lt t ht
      exact Finset.mem_image.2 ⟨t, by simp [h0, h1, h2], rfl⟩
    have hR : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({g a, g b, g c} : Set Space) :=
      tri_all (fun a b c => ¬ Collinear ℝ ({g a, g b, g c} : Set Space))
        (fun a b c h => by rwa [Set.insert_comm]) (fun a b c h => by rwa [Set.pair_comm])
        L (chk_tri L L_chk)
    have hnc : NoThreeCollinear S := by
      intro p hp q hq r hr pq qr pr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hr)
      exact hR a ha b hb c hc (fun e => pq (e ▸ rfl)) (fun e => qr (e ▸ rfl)) (fun e => pr (e ▸ rfl))
    have hbdd : BddAbove {k : ℕ | ∃ S : Finset Space, S ⊆ grid 7 ∧ NoThreeCollinear S ∧ S.card = k} := by
      refine ⟨(grid 7).card, ?_⟩
      rintro k ⟨T, hT, -, rfl⟩
      exact Finset.card_le_card hT
    exact le_csSup hbdd ⟨S, hsub, hnc, hcard⟩
