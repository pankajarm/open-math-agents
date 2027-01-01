import OMAStatements.S_oeis_a019319_c2
import Mathlib

namespace W19319
open OMA.S_oeis_a019319_c2

instance : Finite Kind :=
  Finite.of_injective (fun k : Kind => (match k with
    | .king => 0 | .queen => 1 | .rook => 2 | .bishop => 3 | .knight => 4 | .pawn => 5 : Fin 6))
    (by intro x y h; cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

instance : Finite Pos :=
  Finite.of_injective (fun p : Pos => (p.board, p.turn, p.castle, p.ep))
    (by
      rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl)

/-- a knight move of colour `c` seen from `p` -/
def kn (p : Pos) (s t : Sq) : Pos :=
  { board := put p.board s t (p.turn, .knight), turn := !p.turn, castle := rights p s t, ep := none }

def p1 := kn start (6, 0) (5, 2)
def p2 := kn p1 (6, 7) (5, 5)
def p3 := kn p2 (5, 2) (6, 0)

lemma h1 : p1 ∈ next start := by decide +kernel
lemma h2 : p2 ∈ next p1 := by decide +kernel
lemma h3 : p3 ∈ next p2 := by decide +kernel
def p4 := kn p3 (5, 5) (6, 7)
lemma h4' : p4 ∈ next p3 := by decide +kernel
lemma p4_eq : p4 = start := by
  have hb : p4.board = start.board := by
    funext x
    revert x
    decide +kernel
  have hc : p4.castle = start.castle := by decide +kernel
  have ht : p4.turn = start.turn := by decide +kernel
  have he : p4.ep = start.ep := by decide +kernel
  calc p4 = ⟨p4.board, p4.turn, p4.castle, p4.ep⟩ := rfl
    _ = ⟨start.board, start.turn, start.castle, start.ep⟩ := by rw [hb, hc, ht, he]
    _ = start := rfl
lemma h4 : start ∈ next p3 := p4_eq ▸ h4'

/-- the abstract form of the argument: a loop of four steps at the initial state -/
lemma loop {α : Type} [DecidableEq α] (nx : α → List α) (S : ℕ → Finset α) (s q1 q2 q3 : α)
    (S0 : S 0 = {s}) (S1 : ∀ n, S (n + 1) = (S n).biUnion fun p => (nx p).toFinset)
    (a1 : q1 ∈ nx s) (a2 : q2 ∈ nx q1) (a3 : q3 ∈ nx q2) (a4 : s ∈ nx q3) :
    ∀ n, S n ⊆ S (n + 4) := by
  have step : ∀ n p q, p ∈ S n → q ∈ nx p → q ∈ S (n + 1) := by
    intro n p q hp h
    rw [S1, Finset.mem_biUnion]
    exact ⟨p, hp, List.mem_toFinset.2 h⟩
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [S0, Finset.mem_singleton] at hp
    rw [hp]
    exact step 3 _ _ (step 2 _ _ (step 1 _ _ (step 0 s _ (by rw [S0]; exact Finset.mem_singleton_self s) a1) a2) a3) a4
  | succ n ih =>
    intro q hq
    rw [S1, Finset.mem_biUnion] at hq
    obtain ⟨p, hp, h⟩ := hq
    exact step (n + 4) p q (ih hp) (List.mem_toFinset.1 h)

lemma mono4 : ∀ n, positions n ⊆ positions (n + 4) :=
  loop next positions start p1 p2 p3 rfl (fun _ => rfl) h1 h2 h3 h4

lemma stab (r : ℕ) : ∃ K, ∀ k, K ≤ k → positions (r + 4 * k) = positions (r + 4 * K) := by
  classical
  let f : ℕ →o Finset Pos := ⟨fun k => positions (r + 4 * k), monotone_nat_of_le_succ fun k => mono4 (r + 4 * k)⟩
  obtain ⟨K, hK⟩ := WellFoundedGT.monotone_chain_condition f
  exact ⟨K, fun k hk => (hK k hk).symm⟩

lemma evt : ∃ N, ∀ n, N ≤ n → positions (n + 4) = positions n := by
  choose K hK using stab
  refine ⟨4 * (K 0 + K 1 + K 2 + K 3) + 4, fun n hn => ?_⟩
  have key : ∀ r, r < 4 → n % 4 = r → K r ≤ n / 4 → positions (n + 4) = positions n := by
    intro r _ h1 h2
    have e1 := hK r (n / 4) h2
    have e2 := hK r (n / 4 + 1) (by omega)
    rw [show r + 4 * (n / 4) = n by omega] at e1
    rw [show r + 4 * (n / 4 + 1) = n + 4 by omega] at e2
    rw [e1, e2]
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h | h | h | h
  · exact key 0 (by omega) h (by omega)
  · exact key 1 (by omega) h (by omega)
  · exact key 2 (by omega) h (by omega)
  · exact key 3 (by omega) h (by omega)

end W19319

theorem OMA.solution : type_of% @OMA.S_oeis_a019319_c2.main := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, fun n => Finset.image_subset_image (W19319.mono4 n), ?_⟩
  obtain ⟨N, hN⟩ := W19319.evt
  refine ⟨N, fun n hn => ?_⟩
  have h : OMA.S_oeis_a019319_c2.diagrams (n + 4) = OMA.S_oeis_a019319_c2.diagrams n := by
    unfold OMA.S_oeis_a019319_c2.diagrams
    rw [hN n hn]
  exact ⟨h, by unfold OMA.S_oeis_a019319_c2.a; rw [h]⟩
