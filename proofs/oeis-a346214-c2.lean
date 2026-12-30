import OMAStatements.S_oeis_a346214_c2

/-!
Proof of the corrected edition of A346214 (nilpotent binary matrices by index).

Everything is counted from the definitions; no count of nilpotent matrices is assumed.

1. Chains. If the top images N^k x_s of some vectors are independent and N^(k+1) x_s = 0,
   then all images N^i x_s are independent (`ind`). One vector gives the independence of a
   chain (`chain_indep`); two vectors show that a matrix with N^(k+1) = 0 on fewer than
   2(k+1) coordinates has at most one independent top image (`two_chains`).
2. Pairs. Pairs (N, v) with a conjugation-invariant condition on N and a chain
   v, Nv, ..., N^k v of exact length k+1 are counted as (independent families of k+1 vectors)
   times (matrices whose chain is the standard one on the first block) (`pairs`), by moving
   the chain to the standard one with an invertible matrix (`exG`).
3. Blocks. A matrix with the standard chain is a block matrix with the shift in the upper
   left and zero in the lower left (`chain_iff`); its powers are read off row by row
   (`row_pow`, `blk_pow_zero`). This gives the two counts `S_std` and `S_std_top`.
4. Fine and Herstein. Splitting all pairs (nilpotent N, any v) by the length of the chain of v
   (`pairs_split`) gives a recursion for the number of nilpotent matrices, solved by the
   telescoping identity `tel`: there are 2^(r^2-r) nilpotent r by r matrices (`nil_card`).
5. The table. For index m = k+1 with n < 2m, exactly half of all vectors have a chain of full
   length (`half`), so T(n,m) * 2^n is twice the number of pairs, which step 3 gives
   (`pairs_T`, `finite`). The limit follows since the n-th partial product of
   prod (1 - 2^-i) is |GL_n| / 2^(n^2) (`glOrder_real`, `prob_eq`, `limit`).
6. The failing case n = 2, j = 1 is a direct count (`fail`).
-/

open Matrix

namespace A346214Proof

abbrev F := ZMod 2


/-- Chains under a linear map: if the top images are independent, all images are. -/
lemma ind {V : Type*} [AddCommGroup V] [Module F V] (N : V →ₗ[F] V) {σ : Type*} [Fintype σ] :
    ∀ (k : ℕ) (x : σ → V), (∀ s, (N ^ (k + 1)) (x s) = 0) →
      LinearIndependent F (fun s => (N ^ k) (x s)) →
      LinearIndependent F (fun p : Fin (k + 1) × σ => (N ^ (p.1 : ℕ)) (x p.2)) := by
  intro k
  induction k with
  | zero =>
    intro x _ h
    have h' : LinearIndependent F x := by simpa using h
    have := h'.comp (Prod.snd : Fin 1 × σ → σ) (by
      intro a b hab
      exact Prod.ext (Subsingleton.elim _ _) hab)
    convert this using 2 with p
    have : (p.1 : ℕ) = 0 := by omega
    simp
  | succ k ih =>
    intro x hx h
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at hg
    simp only [Fin.val_zero, pow_zero, Module.End.one_apply, Fin.val_succ] at hg
    have kill : ∀ (i : Fin (k + 1)) (s : σ), (N ^ (k + 1)) ((N ^ ((i : ℕ) + 1)) (x s)) = 0 := by
      intro i s
      rw [← Module.End.mul_apply, ← pow_add, show k + 1 + ((i : ℕ) + 1) = (i : ℕ) + (k + 1 + 1) by ring,
        pow_add, Module.End.mul_apply, hx s, map_zero]
    have h0 : ∀ s, g (0, s) = 0 := by
      have e := congrArg (N ^ (k + 1)) hg
      simp only [map_add, map_sum, map_smul, map_zero, kill, smul_zero, Finset.sum_const_zero,
        add_zero] at e
      exact Fintype.linearIndependent_iff.1 h (fun s => g (0, s)) e
    simp only [h0, zero_smul, Finset.sum_const_zero, zero_add] at hg
    have hy : ∀ s, (N ^ (k + 1)) (N (x s)) = 0 := by
      intro s
      have := hx s
      rwa [pow_succ, Module.End.mul_apply] at this
    have hLI : LinearIndependent F (fun s => (N ^ k) (N (x s))) := by
      convert h using 2 with s
      rw [pow_succ, Module.End.mul_apply]
    have key := ih (fun s => N (x s)) hy hLI
    rw [Fintype.linearIndependent_iff] at key
    have e2 : ∑ q : Fin (k + 1) × σ, g (q.1.succ, q.2) • (N ^ (q.1 : ℕ)) (N (x q.2)) = 0 := by
      rw [Fintype.sum_prod_type]
      convert hg using 4 with i _ s _
      rw [pow_succ, Module.End.mul_apply]
    have h1 := key (fun q => g (q.1.succ, q.2)) e2
    rintro ⟨i, s⟩
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact h0 s
    · exact h1 (i', s)

lemma tl {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (k : ℕ) (v : ι → F) :
    ((Matrix.toLin' N) ^ k) v = (N ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← pow_succ]

/-- A single chain: if `N^k v ≠ 0` and `N^(k+1) v = 0` then `v, N v, ..., N^k v` are independent. -/
lemma chain_indep {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (k : ℕ) (v : ι → F)
    (h0 : (N ^ (k + 1)) *ᵥ v = 0) (h1 : (N ^ k) *ᵥ v ≠ 0) :
    LinearIndependent F (fun i : Fin (k + 1) => (N ^ (i : ℕ)) *ᵥ v) := by
  have := ind (Matrix.toLin' N) (σ := Unit) k (fun _ => v) (by intro _; rw [tl]; exact h0)
    (by
      rw [linearIndependent_unique_iff]
      rw [tl]; exact h1)
  have h2 := this.comp (fun i : Fin (k + 1) => (i, ())) (by intro a b hab; simpa using hab)
  have e : (fun i : Fin (k + 1) => (N ^ (i : ℕ)) *ᵥ v)
      = (fun p : Fin (k + 1) × Unit => (toLin' N ^ (p.1 : ℕ)) v) ∘ fun i => (i, ()) := by
    funext i; simp [tl]
  rw [e]; exact h2

/-- Two chains of length `k+1` with independent tops need `2(k+1)` dimensions. -/
lemma two_chains {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (k : ℕ)
    (hN : N ^ (k + 1) = 0) (x y : ι → F)
    (h : LinearIndependent F ![(N ^ k) *ᵥ x, (N ^ k) *ᵥ y]) :
    2 * (k + 1) ≤ Fintype.card ι := by
  have := ind (Matrix.toLin' N) (σ := Fin 2) k ![x, y]
    (by intro s; rw [tl, hN]; simp)
    (by
      have e : (fun s : Fin 2 => (toLin' N ^ k) (![x, y] s)) = ![(N ^ k) *ᵥ x, (N ^ k) *ᵥ y] := by
        funext s
        fin_cases s <;> simp [tl]
      rw [e]; exact h)
  have c := this.fintype_card_le_finrank
  simpa [mul_comm] using c



section pairs
variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The standard vectors on the first block. -/
def e (k : ℕ) (κ : Type) [DecidableEq κ] (i : Fin (k + 1)) : Fin (k + 1) ⊕ κ → F :=
  Pi.single (Sum.inl i) 1

def nxt {V : Type} [Zero V] (w : Fin (k + 1) → V) (i : Fin (k + 1)) : V :=
  if h : (i : ℕ) + 1 < k + 1 then w ⟨(i : ℕ) + 1, h⟩ else 0

def Chain {ι : Type} [Fintype ι] (N : Matrix ι ι F) (w : Fin (k + 1) → ι → F) : Prop :=
  ∀ i, N *ᵥ w i = nxt w i

lemma chain_pow {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι F}
    {w : Fin (k + 1) → ι → F} (h : Chain N w) :
    ∀ (i : ℕ) (hi : i < k + 1), w ⟨i, hi⟩ = (N ^ i) *ᵥ w 0 := by
  intro i
  induction i with
  | zero => intro hi; simp
  | succ i ih =>
    intro hi
    have h1 := h ⟨i, by omega⟩
    rw [nxt, dif_pos (by simpa using hi)] at h1
    rw [← h1, ih (by omega), Matrix.mulVec_mulVec, ← pow_succ']

lemma chain_top {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι F}
    {w : Fin (k + 1) → ι → F} (h : Chain N w) : (N ^ (k + 1)) *ᵥ w 0 = 0 := by
  have h1 := h ⟨k, by omega⟩
  rw [nxt, dif_neg (by simp), chain_pow h k (by omega), Matrix.mulVec_mulVec, ← pow_succ'] at h1
  exact h1

lemma chain_of {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (v : ι → F)
    (h : (N ^ (k + 1)) *ᵥ v = 0) : Chain N (fun i : Fin (k + 1) => (N ^ (i : ℕ)) *ᵥ v) := by
  intro i
  rw [nxt]
  split_ifs with hi
  · simp only [Matrix.mulVec_mulVec, ← pow_succ']
  · have : (i : ℕ) = k := by omega
    simp only [Matrix.mulVec_mulVec, ← pow_succ', this]
    exact h

lemma exG (w : Fin (k + 1) → (Fin (k + 1) ⊕ κ → F)) (hw : LinearIndependent F w) :
    ∃ G G' : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F, G * G' = 1 ∧ G' * G = 1 ∧
      ∀ i, G *ᵥ e k κ i = w i := by
  classical
  let b0 := Module.Basis.sumExtend hw
  have : Finite (Fin (k + 1) ⊕ ↑(Module.Basis.sumExtendIndex hw)) := Module.Finite.finite_basis b0
  have : Finite ↑(Module.Basis.sumExtendIndex hw) := Finite.sum_right (Fin (k + 1))
  have hc := Module.finrank_eq_nat_card_basis b0
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_sum] at hc
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.card_eq_fintype_card (α := Fin (k + 1))] at hc
  have hc' : Nat.card ↑(Module.Basis.sumExtendIndex hw) = Nat.card κ := by
    rw [Nat.card_eq_fintype_card (α := κ)]; omega
  obtain ⟨σ⟩ := (Finite.card_eq).1 hc'
  let b := b0.reindex (Equiv.sumCongr (Equiv.refl _) σ)
  refine ⟨(Pi.basisFun F _).toMatrix b, b.toMatrix (Pi.basisFun F _), ?_, ?_, ?_⟩
  · rw [Module.Basis.toMatrix_mul_toMatrix_flip]
  · rw [Module.Basis.toMatrix_mul_toMatrix_flip]
  · intro i
    rw [e, Matrix.mulVec_single_one]
    ext x
    simp [Module.Basis.toMatrix_apply, b, b0, Module.Basis.sumExtend]
    rfl

theorem pairs (C : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F → Prop)
    (hC : ∀ G G' N, G * G' = 1 → G' * G = 1 → (C (G * N * G') ↔ C N)) :
    Nat.card {p : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F × (Fin (k + 1) ⊕ κ → F) //
        C p.1 ∧ LinearIndependent F (fun i : Fin (k + 1) => (p.1 ^ (i : ℕ)) *ᵥ p.2) ∧
          (p.1 ^ (k + 1)) *ᵥ p.2 = 0}
      = Nat.card {w : Fin (k + 1) → (Fin (k + 1) ⊕ κ → F) // LinearIndependent F w}
        * Nat.card {N : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F // C N ∧ Chain N (e k κ)} := by
  classical
  rw [← Nat.card_prod]
  symm
  have key : ∀ w : {w : Fin (k + 1) → (Fin (k + 1) ⊕ κ → F) // LinearIndependent F w},
      ∃ G G' : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F, G * G' = 1 ∧ G' * G = 1 ∧
      ∀ i, G *ᵥ e k κ i = w.1 i := fun w => exG w.1 w.2
  choose G G' h1 h2 h3 using key
  have hnx : ∀ w i, G w *ᵥ nxt (e k κ) i = nxt w.1 i := by
    intro w i
    unfold nxt
    split_ifs
    · exact h3 w _
    · simp
  have hch : ∀ (w) (N0 : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F), Chain N0 (e k κ) →
      Chain (G w * N0 * G' w) w.1 := by
    intro w N0 h i
    rw [← h3 w i, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h2 w, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, h i, hnx]
  have hfun : ∀ (N : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F) (w : Fin (k + 1) → _),
      Chain N w → (fun i : Fin (k + 1) => (N ^ (i : ℕ)) *ᵥ w 0) = w := by
    intro N w h
    funext i
    exact (chain_pow h i i.2).symm
  refine Nat.card_eq_of_bijective
    (fun q => ⟨(G q.1 * q.2.1 * G' q.1, q.1.1 0), ?_, ?_, ?_⟩) ⟨?_, ?_⟩
  · exact (hC _ _ _ (h1 _) (h2 _)).2 q.2.2.1
  · have := hfun _ _ (hch q.1 q.2.1 q.2.2.2)
    rw [this]; exact q.1.2
  · exact chain_top (hch q.1 q.2.1 q.2.2.2)
  · rintro ⟨w, N0, hN0⟩ ⟨w', N0', hN0'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    have e1 := hfun _ _ (hch w N0 hN0.2)
    have e2 := hfun _ _ (hch w' N0' hN0'.2)
    have hw : w = w' := by
      apply Subtype.ext
      rw [← e1, ← e2, h.1, h.2]
    subst hw
    have : N0 = N0' := by
      have h' := congrArg (fun X => G' w * X * G w) h.1
      have c : ∀ X : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F,
          G' w * (G w * X * G' w) * G w = X := by
        intro X
        rw [Matrix.mul_assoc (G w), ← Matrix.mul_assoc (G' w), h2 w, Matrix.one_mul,
          Matrix.mul_assoc, h2 w, Matrix.mul_one]
      rw [c, c] at h'
      exact h'
    subst this
    rfl
  · rintro ⟨⟨N, v⟩, hCN, hLI, htop⟩
    let w : {w : Fin (k + 1) → (Fin (k + 1) ⊕ κ → F) // LinearIndependent F w} :=
      ⟨fun i : Fin (k + 1) => (N ^ (i : ℕ)) *ᵥ v, hLI⟩
    have hconj : G w * (G' w * N * G w) * G' w = N := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h1 w, Matrix.mul_one, ← Matrix.mul_assoc, h1 w,
        Matrix.one_mul]
    refine ⟨⟨w, ⟨G' w * N * G w, ?_, ?_⟩⟩, ?_⟩
    · rw [← hC (G w) (G' w) _ (h1 w) (h2 w), hconj]; exact hCN
    · intro i
      have hc := chain_of N v htop i
      have : G w *ᵥ (G' w * N * G w) *ᵥ e k κ i = G w *ᵥ nxt (e k κ) i := by
        have e1 : (G' w * N * G w) *ᵥ e k κ i = G' w *ᵥ (N *ᵥ w.1 i) := by
          rw [← h3 w i]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hnx, e1, Matrix.mulVec_mulVec, h1 w, Matrix.one_mulVec]
        exact hc
      have h' := congrArg (fun x => G' w *ᵥ x) this
      simp only [Matrix.mulVec_mulVec] at h'
      rw [← Matrix.mul_assoc (G' w) (G w), h2 w, Matrix.one_mul, Matrix.one_mulVec] at h'
      exact h'
    · apply Subtype.ext
      simp only [hconj]
      ext : 1
      · rfl
      · simp [w]
end pairs

section blocks
variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The shift on the first block. -/
def J (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  fun a b => if (a : ℕ) = (b : ℕ) + 1 then 1 else 0

def blk (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) :
    Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F :=
  Matrix.fromBlocks (J k) U 0 B

def low (x : κ → F) : Fin (k + 1) ⊕ κ → F := Sum.elim 0 x

omit [Fintype κ] [DecidableEq κ] in
lemma low_add (x y : κ → F) : (low x : Fin (k + 1) ⊕ κ → F) + low y = low (x + y) := by
  ext a; cases a <;> simp [low]

omit [Fintype κ] [DecidableEq κ] in
lemma low_eq_zero (x : κ → F) : (low x : Fin (k + 1) ⊕ κ → F) = 0 ↔ x = 0 := by
  constructor
  · intro h; ext c; simpa [low] using congrFun h (Sum.inr c)
  · rintro rfl; ext a; cases a <;> simp [low]

omit [Fintype κ] in
lemma single_inr (c : κ) :
    (Pi.single (Sum.inr c) 1 : Fin (k + 1) ⊕ κ → F) = low (Pi.single c 1) := by
  ext a; cases a <;> simp [low, Pi.single_apply]

omit [DecidableEq κ] in
lemma low_mul (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) (x : κ → F) :
    low x ᵥ* blk U B = low (x ᵥ* B) := by
  rw [blk, Matrix.vecMul_fromBlocks]
  ext a; cases a <;> simp [low]

lemma low_pow (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) (x : κ → F) (t : ℕ) :
    low x ᵥ* (blk U B) ^ t = low (x ᵥ* B ^ t) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih => rw [pow_succ', ← Matrix.vecMul_vecMul, low_mul, ih, Matrix.vecMul_vecMul, ← pow_succ']

lemma row_zero (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) :
    Pi.single (Sum.inl 0) 1 ᵥ* blk U B = low (U 0) := by
  rw [Matrix.single_one_vecMul]
  ext a; cases a <;> simp [blk, J, low]

lemma row_succ (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) (i : ℕ) (hi : i + 1 < k + 1) :
    Pi.single (Sum.inl ⟨i + 1, hi⟩) 1 ᵥ* blk U B
      = Pi.single (Sum.inl ⟨i, by omega⟩) 1 + low (U ⟨i + 1, hi⟩) := by
  rw [Matrix.single_one_vecMul]
  ext a; cases a <;> simp [blk, J, low, Pi.single_apply, Fin.ext_iff, eq_comm]

def Un (U : Matrix (Fin (k + 1)) κ F) (s : ℕ) : κ → F := if h : s < k + 1 then U ⟨s, h⟩ else 0

def W (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) (i : ℕ) : κ → F :=
  ∑ s ∈ Finset.range (i + 1), Un U s ᵥ* B ^ s

lemma row_pow (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) :
    ∀ (i : ℕ) (hi : i < k + 1),
      Pi.single (Sum.inl ⟨i, hi⟩) 1 ᵥ* (blk U B) ^ (i + 1) = low (W U B i) := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [zero_add, pow_one]
    have := row_zero U B
    rw [W, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Matrix.vecMul_one, Un,
      dif_pos hi]
    exact this
  | succ i ih =>
    intro hi
    rw [pow_succ', ← Matrix.vecMul_vecMul, row_succ U B i hi, Matrix.add_vecMul, ih, low_pow,
      low_add, W, W, Finset.sum_range_succ _ (i + 1), Un, dif_pos hi]

lemma mat_zero_iff {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι F) :
    X = 0 ↔ ∀ a, Pi.single a 1 ᵥ* X = 0 := by
  constructor
  · rintro rfl a; simp
  · intro h
    ext a b
    have := congrFun (h a) b
    rwa [Matrix.single_one_vecMul] at this

lemma blk_pow_zero (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) (M : ℕ) (hM : k + 1 ≤ M) :
    (blk U B) ^ M = 0 ↔ B ^ M = 0 ∧ ∀ i, i < k + 1 → W U B i ᵥ* B ^ (M - 1 - i) = 0 := by
  rw [mat_zero_iff, Sum.forall, mat_zero_iff (B ^ M)]
  refine and_comm.trans (and_congr ?_ ?_)
  · refine forall_congr' fun c => ?_
    rw [single_inr, low_pow, low_eq_zero]
  · constructor
    · intro h i hi
      have := h ⟨i, hi⟩
      rw [show M = (i + 1) + (M - 1 - i) by omega, pow_add, ← Matrix.vecMul_vecMul, row_pow,
        low_pow, low_eq_zero] at this
      exact this
    · intro h a
      have := h a a.2
      rw [show M = ((a : ℕ) + 1) + (M - 1 - a) by omega, pow_add, ← Matrix.vecMul_vecMul]
      have r := row_pow U B a a.2
      rw [Fin.eta] at r
      rw [r, low_pow, low_eq_zero]
      exact this

omit [Fintype κ] in
lemma nxt_inl (i a : Fin (k + 1)) : nxt (e k κ) i (Sum.inl a) = J k a i := by
  unfold nxt e J
  split_ifs with h1 h2 h2
  all_goals first | rfl | (exfalso; omega) | (simp [Pi.single_apply, Fin.ext_iff]; omega)

omit [Fintype κ] in
lemma nxt_inr (i : Fin (k + 1)) (c : κ) : nxt (e k κ) i (Sum.inr c) = 0 := by
  unfold nxt e
  split_ifs with h1
  · simp
  · rfl

lemma chain_blk (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) : Chain (blk U B) (e k κ) := by
  intro i
  ext a
  have h1 : (blk U B *ᵥ e k κ i) a = blk U B a (Sum.inl i) := by
    rw [e, Matrix.mulVec_single_one]; simp
  rw [h1]
  cases a with
  | inl a => rw [nxt_inl]; simp [blk]
  | inr c => rw [nxt_inr]; simp [blk]

lemma chain_iff (N : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F) :
    Chain N (e k κ) ↔ ∃ U B, N = blk U B := by
  constructor
  · intro h
    refine ⟨N.toBlocks₁₂, N.toBlocks₂₂, ?_⟩
    have hc : ∀ i a, N a (Sum.inl i) = nxt (e k κ) i a := by
      intro i a
      have := congrFun (h i) a
      rwa [e, Matrix.mulVec_single_one] at this
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks N]
    rw [blk]
    congr 1
    · ext a b
      rw [Matrix.toBlocks₁₁, Matrix.of_apply, hc, nxt_inl]
    · ext a b
      rw [Matrix.toBlocks₂₁, Matrix.of_apply, hc, nxt_inr]
      rfl
  · rintro ⟨U, B, rfl⟩; exact chain_blk U B

/-- Matrices with the standard chain are counted through their two free blocks. -/
lemma card_chain (C : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F → Prop) :
    Nat.card {N : Matrix (Fin (k + 1) ⊕ κ) (Fin (k + 1) ⊕ κ) F // C N ∧ Chain N (e k κ)}
      = Nat.card {q : Matrix (Fin (k + 1)) κ F × Matrix κ κ F // C (blk q.1 q.2)} := by
  symm
  refine Nat.card_eq_of_bijective (fun q => ⟨blk q.1.1 q.1.2, q.2, chain_blk _ _⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨U, B⟩, h⟩ ⟨⟨U', B'⟩, h'⟩ hh
    simp only [Subtype.mk.injEq, blk, Matrix.fromBlocks_inj] at hh
    simp [hh.2.1, hh.2.2.2]
  · rintro ⟨N, hN, hch⟩
    obtain ⟨U, B, rfl⟩ := (chain_iff N).1 hch
    exact ⟨⟨(U, B), hN⟩, rfl⟩

end blocks

section counts

lemma mat_zero_iff' {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι F) :
    X = 0 ↔ ∀ v : ι → F, X *ᵥ v = 0 := by
  constructor
  · rintro rfl v; simp
  · intro h
    ext a b
    have := congrFun (h (Pi.single b 1)) a
    rw [Matrix.mulVec_single_one] at this
    simpa using this

/-- A nilpotent matrix dies at the power given by its size. -/
lemma nil_pow {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (h : IsNilpotent N) :
    N ^ Fintype.card ι = 0 := by
  classical
  have hex : ∃ t, N ^ t = 0 := h
  by_contra hne
  have hlt : Fintype.card ι < Nat.find hex := by
    by_contra hle
    exact hne (pow_eq_zero_of_le (not_lt.1 hle) (Nat.find_spec hex))
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h0 : N ^ (s + 1) = 0 := hs ▸ Nat.find_spec hex
  have h1 : N ^ s ≠ 0 := Nat.find_min hex (by omega)
  rw [Ne, mat_zero_iff'] at h1
  push Not at h1
  obtain ⟨v, hv⟩ := h1
  have := (chain_indep N s v (by rw [h0]; simp) hv).fintype_card_le_finrank
  simp at this
  omega

lemma nil_iff {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (M : ℕ)
    (hM : Fintype.card ι ≤ M) : N ^ M = 0 ↔ IsNilpotent N :=
  ⟨fun h => ⟨M, h⟩, fun h => pow_eq_zero_of_le hM (nil_pow N h)⟩

/-- Pairs (matrix killed by the `M`-th power, vector with a chain of length exactly `k+1`). -/
noncomputable def S (ι : Type) [Fintype ι] [DecidableEq ι] (M k : ℕ) : ℕ :=
  Nat.card {p : Matrix ι ι F × (ι → F) // p.1 ^ M = 0 ∧
    LinearIndependent F (fun i : Fin (k + 1) => (p.1 ^ (i : ℕ)) *ᵥ p.2) ∧
      (p.1 ^ (k + 1)) *ᵥ p.2 = 0}

noncomputable def nil (ι : Type) [Fintype ι] [DecidableEq ι] : ℕ :=
  Nat.card {N : Matrix ι ι F // IsNilpotent N}

def Q (r d : ℕ) : ℕ := ∏ i ∈ Finset.range d, (2 ^ r - 2 ^ i)

lemma card_snd {α β : Type} (P : β → Prop) :
    Nat.card {q : α × β // P q.2} = Nat.card α * Nat.card {b : β // P b} := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_eq_of_bijective (fun x => ⟨(x.1, x.2.1), x.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨a, b, hb⟩ ⟨a', b', hb'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    simp [h.1, h.2]
  · rintro ⟨⟨a, b⟩, hb⟩
    exact ⟨(a, ⟨b, hb⟩), rfl⟩

lemma conj_pow' {ι : Type} [Fintype ι] [DecidableEq ι] (G G' N : Matrix ι ι F) (h1 : G * G' = 1)
    (h : G' * G = 1) (t : ℕ) : (G * N * G') ^ t = G * N ^ t * G' := by
  induction t with
  | zero => simp [h1]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    calc G * N ^ t * G' * (G * N * G') = G * N ^ t * (G' * G) * N * G' := by
          simp only [Matrix.mul_assoc]
      _ = G * (N ^ t * N) * G' := by rw [h, Matrix.mul_one, Matrix.mul_assoc G]

lemma conj_zero {ι : Type} [Fintype ι] [DecidableEq ι] (G G' N : Matrix ι ι F) (h1 : G * G' = 1)
    (h : G' * G = 1) (t : ℕ) : (G * N * G') ^ t = 0 ↔ N ^ t = 0 := by
  rw [conj_pow' G G' N h1 h]
  constructor
  · intro h0
    have := congrArg (fun X => G' * X * G) h0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    rw [Matrix.mul_assoc G, ← Matrix.mul_assoc G', h, Matrix.one_mul, Matrix.mul_assoc, h,
      Matrix.mul_one] at this
    exact this
  · intro h0; rw [h0]; simp

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma card_LI :
    Nat.card {w : Fin (k + 1) → (Fin (k + 1) ⊕ κ → F) // LinearIndependent F w}
      = Q (k + 1 + Fintype.card κ) (k + 1) := by
  rw [card_linearIndependent (by simp), Q, Fin.prod_univ_eq_prod_range
    (fun i => Fintype.card F ^ Module.finrank F (Fin (k + 1) ⊕ κ → F) - Fintype.card F ^ i)]
  simp [ZMod.card]

lemma S_pairs (M : ℕ) :
    S (Fin (k + 1) ⊕ κ) M k = Q (k + 1 + Fintype.card κ) (k + 1)
      * Nat.card {q : Matrix (Fin (k + 1)) κ F × Matrix κ κ F // blk q.1 q.2 ^ M = 0} := by
  rw [S, pairs (fun N => N ^ M = 0) (fun G G' N h1 h2 => conj_zero G G' N h1 h2 M), card_LI,
    card_chain]

lemma card_U : Nat.card (Matrix (Fin (k + 1)) κ F) = 2 ^ ((k + 1) * Fintype.card κ) := by
  have : Nat.card (Fin (k + 1) → κ → F) = 2 ^ ((k + 1) * Fintype.card κ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_mul, mul_comm]
  exact this

lemma S_std (M : ℕ) (hM : k + 1 + Fintype.card κ ≤ M) :
    S (Fin (k + 1) ⊕ κ) M k = Q (k + 1 + Fintype.card κ) (k + 1)
      * (2 ^ ((k + 1) * Fintype.card κ) * nil κ) := by
  rw [S_pairs, nil, ← card_U, ← card_snd]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  rintro ⟨U, B⟩
  rw [blk_pow_zero U B M (by omega), nil_iff B M (by omega)]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun i hi => ?_⟩
    rw [pow_eq_zero_of_le (by omega) (nil_pow B h)]
    simp

lemma W_top (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) :
    W U B k = U 0 + ∑ s : Fin k, U s.succ ᵥ* B ^ ((s : ℕ) + 1) := by
  rw [W, ← Fin.sum_univ_eq_sum_range (fun s => Un U s ᵥ* B ^ s) (k + 1), Fin.sum_univ_succ]
  simp [Un]
  rfl

lemma W_tail (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F) (hB : B ^ (k + 1) = 0) (i : ℕ) :
    ∀ t, i + t ≤ k → W U B (i + t) ᵥ* B ^ (k - i) = W U B i ᵥ* B ^ (k - i) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hz : B ^ (i + t + 1 + (k - i)) = 0 := pow_eq_zero_of_le (by omega) hB
    rw [← ih (by omega), W, W, show i + (t + 1) + 1 = (i + t + 1) + 1 by ring,
      Finset.sum_range_succ _ (i + t + 1), Matrix.add_vecMul, Matrix.vecMul_vecMul, ← pow_add, hz]
    simp

lemma S_std_top (hκ : Fintype.card κ ≤ k + 1) :
    S (Fin (k + 1) ⊕ κ) (k + 1) k = Q (k + 1 + Fintype.card κ) (k + 1)
      * (2 ^ (k * Fintype.card κ) * nil κ) := by
  rw [S_pairs]
  congr 1
  have hc : Nat.card (Fin k → κ → F) = 2 ^ (k * Fintype.card κ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_mul, mul_comm]
  rw [nil, ← hc, ← Nat.card_prod]
  symm
  have hiff : ∀ (U : Matrix (Fin (k + 1)) κ F) (B : Matrix κ κ F),
      blk U B ^ (k + 1) = 0 ↔ IsNilpotent B ∧ W U B k = 0 := by
    intro U B
    rw [blk_pow_zero U B (k + 1) le_rfl, nil_iff B (k + 1) hκ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := h2 k (by omega)
      simpa using this
    · rintro ⟨h1, h2⟩
      have hB : B ^ (k + 1) = 0 := pow_eq_zero_of_le hκ (nil_pow B h1)
      refine ⟨h1, fun i hi => ?_⟩
      have := W_tail U B hB i (k - i) (by omega)
      rw [show i + (k - i) = k by omega, h2] at this
      rw [show k + 1 - 1 - i = k - i by omega, ← this]
      simp
  let top : (Fin k → κ → F) → Matrix κ κ F → (κ → F) :=
    fun U' B => -∑ s : Fin k, U' s ᵥ* B ^ ((s : ℕ) + 1)
  let mk : (Fin k → κ → F) → Matrix κ κ F → Matrix (Fin (k + 1)) κ F :=
    fun U' B => (Fin.cons (top U' B) U' : Fin (k + 1) → κ → F)
  refine Nat.card_eq_of_bijective (fun x => ⟨(mk x.1 x.2.1, x.2.1), ?_⟩) ⟨?_, ?_⟩
  · rw [hiff]
    refine ⟨x.2.2, ?_⟩
    rw [W_top]
    simp [mk, top]
  · rintro ⟨U', B, hB⟩ ⟨U'', B', hB'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have : U' = U'' := by
      funext s
      have := congrFun h1 s.succ
      simpa [mk] using this
    subst this
    rfl
  · rintro ⟨⟨U, B⟩, hUB⟩
    rw [hiff] at hUB
    refine ⟨(fun s => U s.succ, ⟨B, hUB.1⟩), ?_⟩
    apply Subtype.ext
    simp only [Prod.mk.injEq, and_true]
    funext s
    refine Fin.cases ?_ (fun s' => ?_) s
    · have := hUB.2
      rw [W_top] at this
      simp only [mk, top, Fin.cons_zero]
      exact (eq_neg_of_add_eq_zero_left this).symm
    · simp [mk]

end counts

section fh

lemma S_le {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (σ : ι ≃ ι')
    (M k : ℕ) : S ι M k ≤ S ι' M k := by
  have rp : ∀ (N : Matrix ι ι F) (t : ℕ),
      (Matrix.reindex σ σ N) ^ t = Matrix.reindex σ σ (N ^ t) := by
    intro N t
    have := map_pow (Matrix.reindexAlgEquiv F F σ) N t
    simpa [Matrix.coe_reindexAlgEquiv] using this.symm
  have rmv : ∀ (X : Matrix ι ι F) (v : ι → F),
      Matrix.reindex σ σ X *ᵥ (v ∘ σ.symm) = (X *ᵥ v) ∘ σ.symm := by
    intro X v
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_assoc]
  unfold S
  refine Nat.card_le_card_of_injective
    (fun p => ⟨(Matrix.reindex σ σ p.1.1, p.1.2 ∘ σ.symm), ?_, ?_, ?_⟩) ?_
  · show (Matrix.reindex σ σ p.1.1) ^ M = 0
    rw [rp, p.2.1]; simp
  · have h := p.2.2.1
    have h2 := h.map' (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap (LinearEquiv.ker _)
    have e : (fun i : Fin (k + 1) => (Matrix.reindex σ σ p.1.1) ^ (i : ℕ) *ᵥ (p.1.2 ∘ σ.symm))
        = (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap ∘
          (fun i : Fin (k + 1) => (p.1.1 ^ (i : ℕ)) *ᵥ p.1.2) := by
      funext i
      rw [rp, rmv]
      rfl
    show LinearIndependent F
      (fun i : Fin (k + 1) => (Matrix.reindex σ σ p.1.1) ^ (i : ℕ) *ᵥ (p.1.2 ∘ σ.symm))
    rw [e]; exact h2
  · show (Matrix.reindex σ σ p.1.1) ^ (k + 1) *ᵥ (p.1.2 ∘ σ.symm) = 0
    rw [rp, rmv, p.2.2.2]; rfl
  · rintro ⟨⟨N, v⟩, h⟩ ⟨⟨N', v'⟩, h'⟩ hh
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at hh
    have h1 : N = N' := (Matrix.reindex σ σ).injective hh.1
    have h2 : v = v' := by
      funext x
      have := congrFun hh.2 (σ x)
      simpa using this
    subst h1 h2
    rfl

lemma S_congr {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (σ : ι ≃ ι')
    (M k : ℕ) : S ι M k = S ι' M k :=
  le_antisymm (S_le σ M k) (S_le σ.symm M k)

open Classical in
/-- The length of the chain of `v` under `N`. -/
noncomputable def D {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (v : ι → F) : ℕ :=
  if h : ∃ t, (N ^ t) *ᵥ v = 0 then Nat.find h else 0

lemma D_le {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι F} {M : ℕ} (h : N ^ M = 0)
    (v : ι → F) : D N v ≤ M := by
  classical
  have hex : ∃ t, (N ^ t) *ᵥ v = 0 := ⟨M, by rw [h]; simp⟩
  unfold D
  rw [dif_pos hex]
  exact Nat.find_min' hex (by rw [h]; simp)

lemma D_zero {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι F} {M : ℕ} (h : N ^ M = 0)
    (v : ι → F) : D N v = 0 ↔ v = 0 := by
  classical
  have hex : ∃ t, (N ^ t) *ᵥ v = 0 := ⟨M, by rw [h]; simp⟩
  unfold D
  rw [dif_pos hex, Nat.find_eq_zero]
  simp

lemma D_succ {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι F} {M : ℕ} (h : N ^ M = 0)
    (v : ι → F) (k : ℕ) : D N v = k + 1 ↔
      LinearIndependent F (fun i : Fin (k + 1) => (N ^ (i : ℕ)) *ᵥ v) ∧ (N ^ (k + 1)) *ᵥ v = 0 := by
  classical
  have hex : ∃ t, (N ^ t) *ᵥ v = 0 := ⟨M, by rw [h]; simp⟩
  unfold D
  rw [dif_pos hex, Nat.find_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨chain_indep N k v h1 (h2 k (by omega)), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun t ht => h1.ne_zero ⟨t, ht⟩⟩

lemma card_fiber {α : Type} [Finite α] (g : α → ℕ) (n : ℕ) (hg : ∀ a, g a < n) :
    Nat.card α = ∑ d ∈ Finset.range n, Nat.card {a : α // g a = d} := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.range n)
      (fun a _ => by simpa using hg a)]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_fst {α β : Type} (P : α → Prop) :
    Nat.card {q : α × β // P q.1} = Nat.card {a : α // P a} * Nat.card β := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_eq_of_bijective (fun x => ⟨(x.1.1, x.2), x.1.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨a', ha'⟩, b'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    simp [h.1, h.2]
  · rintro ⟨⟨a, b⟩, hb⟩
    exact ⟨(⟨a, hb⟩, b), rfl⟩

/-- Pairs (matrix with `N^M = 0`, any vector), split by the length of the chain. -/
lemma pairs_split {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) :
    Nat.card {N : Matrix ι ι F // N ^ M = 0} * 2 ^ Fintype.card ι
      = Nat.card {N : Matrix ι ι F // N ^ M = 0} + ∑ k ∈ Finset.range M, S ι M k := by
  have hV : Nat.card (ι → F) = 2 ^ Fintype.card ι := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  rw [← hV, ← card_fst (β := ι → F) (fun N : Matrix ι ι F => N ^ M = 0),
    card_fiber (fun a : {q : Matrix ι ι F × (ι → F) // q.1 ^ M = 0} => D a.1.1 a.1.2) (M + 1)
      (fun a => Nat.lt_succ_of_le (D_le a.2 _)),
    Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  · refine Nat.card_eq_of_bijective (fun a => ⟨a.1.1.1, a.1.2⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨⟨N, v⟩, h⟩, hd⟩ ⟨⟨⟨N', v'⟩, h'⟩, hd'⟩ hh
      simp only [Subtype.mk.injEq] at hh
      have e1 := (D_zero h v).1 hd
      have e2 := (D_zero h' v').1 hd'
      subst hh e1 e2
      rfl
    · rintro ⟨N, hN⟩
      exact ⟨⟨⟨(N, 0), hN⟩, (D_zero hN 0).2 rfl⟩, rfl⟩
  · apply Finset.sum_congr rfl
    intro k _
    unfold S
    refine Nat.card_eq_of_bijective
      (fun a => ⟨a.1.1, a.1.2, (D_succ a.1.2 a.1.1.2 k).1 a.2⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨p, h⟩, hd⟩ ⟨⟨p', h'⟩, hd'⟩ hh
      simp only [Subtype.mk.injEq] at hh
      subst hh
      rfl
    · rintro ⟨p, h1, h2⟩
      exact ⟨⟨⟨p, h1⟩, (D_succ h1 p.2 k).2 h2⟩, rfl⟩

lemma tel_step (m t : ℕ) :
    2 ^ ((m + 1 + t) * t)
      = 2 ^ (t * (m + t)) + (2 ^ (m + 1 + t) - 2 ^ (m + 1)) * 2 ^ ((m + 1 + t) * (t - 1)) := by
  cases t with
  | zero => simp
  | succ u =>
    have ha : 2 ^ ((m + 1 + (u + 1)) * (u + 1))
        = 2 ^ (m + 1 + (u + 1)) * 2 ^ ((m + 1 + (u + 1)) * u) := by
      rw [← pow_add]; ring_nf
    have hb : 2 ^ ((u + 1) * (m + (u + 1))) = 2 ^ (m + 1) * 2 ^ ((m + 1 + (u + 1)) * u) := by
      rw [← pow_add]; ring_nf
    have hle : 2 ^ (m + 1) ≤ 2 ^ (m + 1 + (u + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul_right (2 ^ ((m + 1 + (u + 1)) * u)) hle
    rw [ha, hb, show u + 1 - 1 = u by omega, Nat.sub_mul]
    omega

lemma tel (r : ℕ) : ∀ m, m ≤ r →
    ∑ k ∈ Finset.range m, Q r (k + 1) * 2 ^ ((r - k - 1) * (r - 1)) + Q r (m + 1) * 2 ^ (r * (r - 1 - m))
      = (2 ^ r - 1) * 2 ^ (r * (r - 1)) := by
  intro m
  induction m with
  | zero => intro _; simp [Q]
  | succ m ih =>
    intro h
    have h1 := ih (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, r = m + 1 + t := ⟨r - m - 1, by omega⟩
    have hQ : Q (m + 1 + t) (m + 1 + 1)
        = Q (m + 1 + t) (m + 1) * (2 ^ (m + 1 + t) - 2 ^ (m + 1)) := by
      rw [Q, Finset.prod_range_succ]; rfl
    rw [Finset.sum_range_succ, hQ, ← h1,
      show m + 1 + t - 1 - m = t by omega, show m + 1 + t - m - 1 = t by omega,
      show m + 1 + t - 1 - (m + 1) = t - 1 by omega, show m + 1 + t - 1 = m + t by omega,
      tel_step m t]
    ring

lemma exp_id (k u : ℕ) : 2 ^ ((k + 1) * u) * 2 ^ (u ^ 2 - u) = 2 ^ (u * (k + u)) := by
  rw [← pow_add]
  congr 1
  cases u with
  | zero => simp
  | succ v =>
    have : (v + 1) ^ 2 - (v + 1) = (v + 1) * v := Nat.sub_eq_of_eq_add (by ring)
    rw [this]; ring

/-- Fine and Herstein: the number of nilpotent matrices of size `r` over `GF(2)`. -/
theorem nil_card : ∀ (r : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = r →
    nil κ = 2 ^ (r ^ 2 - r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro κ _ _ hc
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      have : IsEmpty κ := Fintype.card_eq_zero_iff.1 hc
      have : Unique {N : Matrix κ κ F // IsNilpotent N} :=
        ⟨⟨⟨0, IsNilpotent.zero⟩⟩, fun a => Subtype.ext (Subsingleton.elim _ _)⟩
      rw [nil, Nat.card_unique]; rfl
    · have hs := pairs_split (ι := κ) r
      have hn : Nat.card {N : Matrix κ κ F // N ^ r = 0} = nil κ := by
        unfold nil
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        intro N
        exact nil_iff N r hc.le
      rw [hn, hc] at hs
      have hsum : ∑ k ∈ Finset.range r, S κ r k
          = ∑ k ∈ Finset.range r, Q r (k + 1) * 2 ^ ((r - k - 1) * (r - 1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have σ : κ ≃ Fin (k + 1) ⊕ Fin (r - k - 1) :=
          Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        rw [S_congr σ, S_std r (by simp only [Fintype.card_fin]; omega),
          ih (r - k - 1) (by omega) (Fin (r - k - 1)) (Fintype.card_fin _), Fintype.card_fin,
          show k + 1 + (r - k - 1) = r by omega, exp_id,
          show k + (r - k - 1) = r - 1 by omega]
      have ht := tel r r le_rfl
      have hQ0 : Q r (r + 1) = 0 := by
        rw [Q, Finset.prod_range_succ]; simp
      rw [hQ0, zero_mul, add_zero] at ht
      rw [hsum, ht] at hs
      have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hpos2 : 0 < 2 ^ r - 1 := by
        have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hpos
        omega
      have key : nil κ * (2 ^ r - 1) = (2 ^ r - 1) * 2 ^ (r * (r - 1)) := by
        rw [Nat.mul_sub, mul_one]
        omega
      have hfin : nil κ = 2 ^ (r * (r - 1)) := by
        rw [mul_comm] at key
        exact Nat.eq_of_mul_eq_mul_left hpos2 key
      rw [hfin]
      congr 1
      obtain ⟨v, rfl⟩ : ∃ v, r = v + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      exact (Nat.sub_eq_of_eq_add (by ring)).symm

end fh

section assembly
open OMA.S_oeis_a346214_c2

lemma table_eq (n m : ℕ) (hm : 0 < m) (hn : 0 < n) :
    table n m = Nat.card {N : Matrix (Fin n) (Fin n) F // N ^ m = 0 ∧ N ^ (m - 1) ≠ 0} := by
  have : NeZero n := ⟨hn.ne'⟩
  unfold table
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro M
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases h : m - 1 = 0
    · rw [h, pow_zero]; exact one_ne_zero
    · exact h2 (m - 1) (by omega) (by omega)
  · rintro ⟨h1, h2⟩
    exact ⟨hm, h1, fun i _ him hz => h2 (pow_eq_zero_of_le (by omega) hz)⟩

lemma nilpotents_eq (n : ℕ) : nilpotents n = nil (Fin n) := by
  unfold nilpotents nil
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro M
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩; exact ⟨k + 1, by omega, by rw [pow_succ, h, zero_mul]⟩

lemma pair_indep {V : Type} [AddCommGroup V] [Module F V] (a b : V) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : LinearIndependent F ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hc : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases hc s with rfl | rfl <;> rcases hc t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp at h; exact absurd h hb
  · simp at h; exact absurd h ha
  · exfalso
    simp only [one_smul] at h
    apply hab
    have h2 : b + b = 0 := by
      have : (2 : F) • b = 0 := by
        rw [show (2 : F) = 0 from rfl, zero_smul]
      rwa [two_smul] at this
    have : a = a + (b + b) := by rw [h2, add_zero]
    rw [this, ← add_assoc, h, zero_add]

/-- Half of all vectors survive the top power when the top chain is longer than half. -/
lemma half {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (k : ℕ)
    (hN : N ^ (k + 1) = 0) (hne : N ^ k ≠ 0) (h2 : Fintype.card ι < 2 * (k + 1)) :
    Nat.card {v : ι → F // (N ^ k) *ᵥ v ≠ 0} * 2 = 2 ^ Fintype.card ι := by
  classical
  rw [Ne, mat_zero_iff'] at hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  have key : ∀ v : ι → F, (N ^ k) *ᵥ (v + x0) ≠ 0 ↔ ¬ ((N ^ k) *ᵥ v ≠ 0) := by
    intro v
    rw [Matrix.mulVec_add]
    constructor
    · intro h hv
      by_cases hab : (N ^ k) *ᵥ v = (N ^ k) *ᵥ x0
      · apply h
        rw [hab]
        have : (2 : F) • ((N ^ k) *ᵥ x0) = 0 := by
          rw [show (2 : F) = 0 from rfl, zero_smul]
        rwa [two_smul] at this
      · have := two_chains N k hN v x0 (pair_indep _ _ hv hx0 hab)
        omega
    · intro h
      rw [not_not] at h
      rw [h, zero_add]
      exact hx0
  have dbl : ∀ w : ι → F, w + x0 + x0 = w := by
    intro w
    funext i
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hbij : Nat.card {v : ι → F // (N ^ k) *ᵥ v ≠ 0}
      = Nat.card {v : ι → F // ¬ ((N ^ k) *ᵥ v ≠ 0)} := by
    symm
    refine Nat.card_eq_of_bijective (fun v => ⟨v.1 + x0, (key v.1).2 v.2⟩) ⟨?_, ?_⟩
    · rintro ⟨v, hv⟩ ⟨v', hv'⟩ h
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (add_right_cancel h)
    · rintro ⟨w, hw⟩
      refine ⟨⟨w + x0, ?_⟩, Subtype.ext (dbl w)⟩
      have := (key (w + x0)).1
      rw [dbl] at this
      exact this hw
  have e1 := Fintype.card_subtype_compl (fun v : ι → F => (N ^ k) *ᵥ v ≠ 0)
  have e2 := Fintype.card_subtype_le (fun v : ι → F => (N ^ k) *ᵥ v ≠ 0)
  have e3 : Fintype.card (ι → F) = 2 ^ Fintype.card ι := by rw [Fintype.card_fun, ZMod.card]
  simp only [← Nat.card_eq_fintype_card] at e1 e2
  rw [← Nat.card_eq_fintype_card] at e3
  omega

end assembly

section final
open OMA.S_oeis_a346214_c2

lemma pairs_T (n k : ℕ) (hn : n < 2 * (k + 1)) :
    Nat.card {N : Matrix (Fin n) (Fin n) F // N ^ (k + 1) = 0 ∧ N ^ k ≠ 0} * 2 ^ n
      = S (Fin n) (k + 1) k * 2 := by
  classical
  have : Fintype {N : Matrix (Fin n) (Fin n) F // N ^ (k + 1) = 0 ∧ N ^ k ≠ 0} :=
    Fintype.ofFinite _
  have hS : S (Fin n) (k + 1) k
      = Nat.card (Σ N : {N : Matrix (Fin n) (Fin n) F // N ^ (k + 1) = 0 ∧ N ^ k ≠ 0},
          {v : Fin n → F // (N.1 ^ k) *ᵥ v ≠ 0}) := by
    unfold S
    symm
    refine Nat.card_eq_of_bijective
      (fun x => ⟨(x.1.1, x.2.1), x.1.2.1,
        chain_indep x.1.1 k x.2.1 (by rw [x.1.2.1]; simp) x.2.2, by rw [x.1.2.1]; simp⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨N, hN⟩, ⟨v, hv⟩⟩ ⟨⟨N', hN'⟩, ⟨v', hv'⟩⟩ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · rintro ⟨⟨N, v⟩, h1, h2, h3⟩
      have hv : (N ^ k) *ᵥ v ≠ 0 := by simpa using h2.ne_zero (Fin.last k)
      have hN : N ^ k ≠ 0 := by
        intro h0; apply hv; rw [h0]; simp
      exact ⟨⟨⟨N, h1, hN⟩, ⟨v, hv⟩⟩, rfl⟩
  rw [hS, Nat.card_sigma, Finset.sum_mul]
  have : ∀ N : {N : Matrix (Fin n) (Fin n) F // N ^ (k + 1) = 0 ∧ N ^ k ≠ 0},
      Nat.card {v : Fin n → F // (N.1 ^ k) *ᵥ v ≠ 0} * 2 = 2 ^ n := by
    intro N
    have := half N.1 k N.2.1 N.2.2 (by simpa using hn)
    simpa using this
  rw [Finset.sum_congr rfl (fun N _ => this N), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

lemma glOrder_split (k j : ℕ) :
    glOrder (k + 1 + j) = Q (k + 1 + j) (k + 1) * (2 ^ ((k + 1) * j) * glOrder j) := by
  unfold glOrder Q
  rw [Finset.prod_range_add]
  congr 1
  have : ∀ x ∈ Finset.range j,
      2 ^ (k + 1 + j) - 2 ^ (k + 1 + x) = 2 ^ (k + 1) * (2 ^ j - 2 ^ x) := by
    intro x _
    rw [Nat.mul_sub, ← pow_add, ← pow_add]
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← pow_mul]

lemma expo (k j : ℕ) :
    2 ^ (k * j) * 2 ^ (j ^ 2 - j) * 2 = 2 ^ ((k + 1) * j) * 2 ^ ((Nat.dist j 1) ^ 2) := by
  cases j with
  | zero => simp [Nat.dist]
  | succ i =>
    have h1 : (i + 1) ^ 2 - (i + 1) = (i + 1) * i := Nat.sub_eq_of_eq_add (by ring)
    have h2 : Nat.dist (i + 1) 1 = i := by simp [Nat.dist]
    rw [h1, h2, ← pow_add, ← pow_succ, ← pow_add]
    congr 1
    ring

theorem finite (n j : ℕ) (h : 2 * j < n) :
    table n (n - j) * glOrder j * 2 ^ n = glOrder n * 2 ^ ((Nat.dist j 1) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + j := ⟨n - j - 1, by omega⟩
  rw [show k + 1 + j - j = k + 1 by omega, table_eq _ (k + 1) (by omega) (by omega),
    Nat.add_sub_cancel]
  have hp := pairs_T (k + 1 + j) k (by omega)
  have σ : Fin (k + 1 + j) ≃ Fin (k + 1) ⊕ Fin j :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin])
  rw [S_congr σ, S_std_top (by simp only [Fintype.card_fin]; omega),
    nil_card j (Fin j) (Fintype.card_fin j), Fintype.card_fin] at hp
  rw [glOrder_split]
  have he := expo k j
  calc Nat.card {N : Matrix (Fin (k + 1 + j)) (Fin (k + 1 + j)) F // N ^ (k + 1) = 0 ∧ N ^ k ≠ 0}
        * glOrder j * 2 ^ (k + 1 + j)
      = (Nat.card {N : Matrix (Fin (k + 1 + j)) (Fin (k + 1 + j)) F // N ^ (k + 1) = 0 ∧ N ^ k ≠ 0}
        * 2 ^ (k + 1 + j)) * glOrder j := by ring
    _ = Q (k + 1 + j) (k + 1) * glOrder j * (2 ^ (k * j) * 2 ^ (j ^ 2 - j) * 2) := by
        rw [hp]; ring
    _ = Q (k + 1 + j) (k + 1) * (2 ^ ((k + 1) * j) * glOrder j) * 2 ^ ((Nat.dist j 1) ^ 2) := by
        rw [he]; ring

theorem fail :
    ¬ (table 2 (2 - 1) * glOrder 1 * 2 ^ 2 = glOrder 2 * 2 ^ ((Nat.dist 1 1) ^ 2)) := by
  have ht : table 2 (2 - 1) = 1 := by
    rw [show 2 - 1 = 1 from rfl, table_eq 2 1 (by norm_num) (by norm_num)]
    have : Unique {N : Matrix (Fin 2) (Fin 2) F // N ^ 1 = 0 ∧ N ^ (1 - 1) ≠ 0} :=
      ⟨⟨⟨0, by simp, by simp⟩⟩, fun a => Subtype.ext (by simpa using a.2.1)⟩
    exact Nat.card_unique
  have h1 : glOrder 1 = 1 := by decide
  have h2 : glOrder 2 = 6 := by decide
  have h3 : Nat.dist 1 1 = 0 := by decide
  rw [ht, h1, h2, h3]
  norm_num

lemma glOrder_pos (j : ℕ) : 0 < glOrder j := by
  unfold glOrder
  apply Finset.prod_pos
  intro i hi
  rw [Finset.mem_range] at hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) hi)

lemma glOrder_real (n : ℕ) :
    (glOrder n : ℝ) = 2 ^ (n ^ 2) * ∏ i ∈ Finset.range n, (1 - (1 : ℝ) / 2 ^ (i + 1)) := by
  rw [← Finset.prod_range_reflect (fun i => (1 - (1 : ℝ) / 2 ^ (i + 1))) n]
  unfold glOrder
  rw [Nat.cast_prod]
  have : ∀ i ∈ Finset.range n,
      (((2 ^ n - 2 ^ i : ℕ)) : ℝ) = 2 ^ n * (1 - (1 : ℝ) / 2 ^ (n - 1 - i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hi.le)]
    push_cast
    have e : (2 : ℝ) ^ n = 2 ^ i * 2 ^ (n - 1 - i + 1) := by
      rw [← pow_add]; congr 1; omega
    have hp : (2 : ℝ) ^ (n - 1 - i + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [e]
    field_simp
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← pow_mul, sq]

lemma mult : Multipliable (fun i : ℕ => 1 - (1 : ℝ) / 2 ^ (i + 1)) := by
  have h0 : Summable (fun i : ℕ => ((1 : ℝ) / 2) ^ i) := summable_geometric_two
  have h1 := (h0.mul_right ((1 : ℝ) / 2)).neg
  have h2 := Real.multipliable_one_add_of_summable h1
  refine h2.congr (fun i => ?_)
  rw [pow_succ, _root_.one_div_pow]
  ring

lemma prob_eq (n j : ℕ) (h : 2 * j < n) :
    probability n j = (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / 2 ^ (i + 1)))
      * (2 : ℝ) ^ ((Nat.dist j 1) ^ 2) / (glOrder j : ℝ) := by
  unfold probability
  rw [if_pos (by omega), nilpotents_eq, nil_card n (Fin n) (Fintype.card_fin n)]
  have hT : (table n (n - j) : ℝ) * glOrder j * 2 ^ n
      = glOrder n * 2 ^ ((Nat.dist j 1) ^ 2) := by
    exact_mod_cast finite n j h
  rw [glOrder_real n] at hT
  have hNn : ((2 ^ (n ^ 2 - n) : ℕ) : ℝ) * 2 ^ n = 2 ^ (n ^ 2) := by
    push_cast
    rw [← pow_add]
    congr 1
    have : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    omega
  have hg : (glOrder j : ℝ) ≠ 0 := by
    have := glOrder_pos j
    positivity
  have hN : ((2 ^ (n ^ 2 - n) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hN hg]
  apply mul_right_cancel₀ (pow_ne_zero n two_ne_zero : (2 : ℝ) ^ n ≠ 0)
  linear_combination hT - (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / 2 ^ (i + 1)))
      * (2 : ℝ) ^ ((Nat.dist j 1) ^ 2) * hNn

theorem limit (j : ℕ) :
    Filter.Tendsto (fun n : ℕ => probability n j) Filter.atTop
      (nhds ((∏' i : ℕ, (1 - (1 : ℝ) / 2 ^ (i + 1))) *
        (2 : ℝ) ^ ((Nat.dist j 1) ^ 2) / (glOrder j : ℝ))) := by
  have h := ((mult.tendsto_prod_tprod_nat).mul_const ((2 : ℝ) ^ ((Nat.dist j 1) ^ 2))).div_const
    (glOrder j : ℝ)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (2 * j)] with n hn
  exact (prob_eq n j hn).symm

end final
end A346214Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a346214_c2.main :=
  ⟨A346214Proof.limit, A346214Proof.finite, A346214Proof.fail⟩
