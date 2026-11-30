import Mathlib

/-!
# Transalate of a Richardson Variety

Source: https://mathoverflow.net/questions/173139
Credit: @pankajarm

What is stated:
We refute the first of the asker's two questions: for Weyl group elements `v ≤ w` in Bruhat order
and a Weyl group element `σ`, it is NOT always true that the translate `σ • X_v^w` of the
Richardson variety `X_v^w = X^w ∩ X_v` is itself a Richardson variety `X_s^t`.

Reading choices:
- We work in the type `A_{n-1}` complete flag variety `Fl(n) = GL_n(ℂ)/B`, whose points are
  complete flags `0 = V_0 ⊆ V_1 ⊆ ... ⊆ V_n = ℂ^n` with `dim_ℂ V_i = i`, and whose Weyl group
  is the symmetric group `S_n = Equiv.Perm (Fin n)` acting by permuting coordinates.
- Schubert varieties `X^w` and opposite Schubert varieties `X_v` are defined via Fulton's
  standard incidence/rank inequalities against the standard coordinate flag
  `E_j = span {e_k : k < j}` and the opposite coordinate flag `E_j^- = span {e_k : k ≥ n - j}`:
  `X^w = {V | ∀ i j, #{k < i : w(k) < j} ≤ dim (V_i ∩ E_j)}` and
  `X_v = {V | ∀ i j, #{k < i : v(k) ≥ n - j} ≤ dim (V_i ∩ E_j^-)}`.
  This agrees with the Zariski closures of the Bruhat cells `B • F_w` and `B^- • F_v`, and
  satisfies the asker's convention `X_v^w ⊆ X_s^t ↔ s ≤ v ≤ w ≤ t`.
- Bruhat order `BruhatLE v w` on `S_n` is defined as the reflexive-transitive closure of
  length-increasing right multiplication by transpositions.

Asks left out:
- The second bulleted question (characterizing all necessary relations on `v, w, s, t` for
  `σ • X_v^w ⊆ X_s^t`) is left out; the first bulleted yes/no question is settled completely.

How it is settled:
Disproved using the explicit counterexample from the posted answer in `Fl(3)` (type `A_2`):
take `σ = s_1`, `v = s_1`, and `w = s_2 * s_1` in `S_3`. The Richardson variety `X_{s_1}^{s_2 s_1}`
contains the coordinate flags `F_{s_1}` and `F_{s_2 s_1}` but not `F_1`, so its translate
`s_1 • X_{s_1}^{s_2 s_1}` contains the identity flag `F_1` and the longest-element flag `F_{w_0}`
while omitting `F_{s_1}`. Any Richardson variety `X_s^t` containing both `F_1` and `F_{w_0}` must
have `s = 1` and `t = w_0`, hence contains `F_{s_1}`, a contradiction.
-/

namespace OMA.S_mo_173139

/-- A complete flag in `ℂ^n` is a monotone chain of subspaces `V_0 ⊆ V_1 ⊆ ... ⊆ V_n` with
`dim_ℂ V_i = i`. -/
structure CompleteFlag (n : ℕ) where
  sub : Fin (n + 1) → Submodule ℂ (Fin n → ℂ)
  mono : Monotone sub
  finrank_eq : ∀ i : Fin (n + 1), Module.finrank ℂ (sub i) = i.val

/-- The `j`-th subspace `E_j = span {e_k : k < j}` of the standard coordinate flag in `ℂ^n`. -/
def stdSubspace (n : ℕ) (j : Fin (n + 1)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {f | ∀ k : Fin n, j.val ≤ k.val → f k = 0}
  add_mem' {a b} ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' _ _ := rfl
  smul_mem' c {a} ha k hk := by simp [ha k hk]

/-- The `j`-th subspace `E_j^- = span {e_k : k ≥ n - j}` of the opposite coordinate flag in `ℂ^n`. -/
def oppSubspace (n : ℕ) (j : Fin (n + 1)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {f | ∀ k : Fin n, k.val + j.val < n → f k = 0}
  add_mem' {a b} ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' _ _ := rfl
  smul_mem' c {a} ha k hk := by simp [ha k hk]

/-- The rank lower bound `#{k < i : w(k) < j}` defining the Schubert variety `X^w`. -/
def rankBound (n : ℕ) (w : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun k : Fin n => k.val < i.val ∧ (w k).val < j.val).card

/-- The opposite rank lower bound `#{k < i : v(k) ≥ n - j}` defining `X_v`. -/
def oppRankBound (n : ℕ) (v : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun k : Fin n => k.val < i.val ∧ n ≤ (v k).val + j.val).card

/-- The Schubert variety `X^w` in the complete flag variety `Fl(n)`. -/
def SchubertVar (n : ℕ) (w : Equiv.Perm (Fin n)) : Set (CompleteFlag n) :=
  {F | ∀ i j : Fin (n + 1),
    rankBound n w i j ≤ Module.finrank ℂ ↥(F.sub i ⊓ stdSubspace n j)}

/-- The opposite Schubert variety `X_v` in the complete flag variety `Fl(n)`. -/
def OppSchubertVar (n : ℕ) (v : Equiv.Perm (Fin n)) : Set (CompleteFlag n) :=
  {F | ∀ i j : Fin (n + 1),
    oppRankBound n v i j ≤ Module.finrank ℂ ↥(F.sub i ⊓ oppSubspace n j)}

/-- The Richardson variety `X_v^w = X^w ∩ X_v` in `Fl(n)`. -/
def RichardsonVar (n : ℕ) (v w : Equiv.Perm (Fin n)) : Set (CompleteFlag n) :=
  SchubertVar n w ∩ OppSchubertVar n v

/-- The left action of a Weyl group element `σ ∈ S_n` on `ℂ^n` by permuting coordinates:
`(σ • f)(k) = f(σ⁻¹ k)`, so `σ • e_m = e_{σ m}`. -/
def weylLinEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ σ.symm

/-- The left action of `σ ∈ S_n` on complete flags in `Fl(n)`. -/
def weylActFlag (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : CompleteFlag n) : CompleteFlag n where
  sub i := (F.sub i).map (weylLinEquiv n σ).toLinearMap
  mono _ _ h := Submodule.map_mono (F.mono h)
  finrank_eq i := by
    rw [LinearEquiv.finrank_map_eq, F.finrank_eq i]

/-- Number of inversions (Coxeter length) of a permutation `w ∈ S_n`. -/
def invCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ w p.2 < w p.1).card

/-- A covering/generating step in the strong Bruhat order on `S_n`. -/
def BruhatStep {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b : Fin n, a < b ∧ v = u * Equiv.swap a b ∧ invCount u < invCount v

/-- The strong Bruhat order on `S_n`. -/
def BruhatLE {n : ℕ} (v w : Equiv.Perm (Fin n)) : Prop :=
  Relation.ReflTransGen BruhatStep v w

theorem main :
    ¬ (∀ (n : ℕ) (σ v w : Equiv.Perm (Fin n)),
        BruhatLE v w →
        ∃ s t : Equiv.Perm (Fin n),
          BruhatLE s t ∧
          (weylActFlag n σ '' RichardsonVar n v w) = RichardsonVar n s t) := by
  sorry

end OMA.S_mo_173139
