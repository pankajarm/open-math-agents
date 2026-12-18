import OMAStatements.S_mo_163258

namespace OMA.S_mo_163258.Proof

open OMA.S_mo_163258
open Classical

/-! ### Ultrafilter and ultrapower helpers -/

private theorem uf_nonempty {κ : Type} (U : Ultrafilter κ) {A : κ → Prop} (hA : U.sets A) :
    ∃ α : κ, A α := by
  apply Classical.byContradiction
  intro hno
  apply U.empty_not_mem
  exact U.upward hA fun α hα => hno ⟨α, hα⟩

private theorem ult_incompat_iff {P : ForcingPoset} {κ : Type} (U : Ultrafilter κ)
    (f g : κ → P.P) :
    Incompat (ultPoset P U) (Quot.mk _ f) (Quot.mk _ g) ↔
      U.sets (fun α => Incompat P (f α) (g α)) := by
  constructor
  · intro hinc
    rcases U.ultra (fun α => Incompat P (f α) (g α)) with h | hnot
    · exact h
    · exfalso
      have hcomp : U.sets (fun α => Compat P (f α) (g α)) :=
        U.upward hnot fun α hα => Classical.byContradiction hα
      let r : κ → P.P := fun α =>
        if hc : Compat P (f α) (g α) then Classical.choose hc else f α
      apply hinc
      refine ⟨Quot.mk _ r, ?_, ?_⟩
      · exact U.upward hcomp fun α hα => by
          simp only [r, dif_pos hα]
          exact (Classical.choose_spec hα).1
      · exact U.upward hcomp fun α hα => by
          simp only [r, dif_pos hα]
          exact (Classical.choose_spec hα).2
  · intro hsets ⟨q, hqf, hqg⟩
    induction q using Quot.ind with
    | _ r =>
      have hinter := U.inter_mem hsets (U.inter_mem hqf hqg)
      rcases uf_nonempty U hinter with ⟨α, hinc, hrf, hrg⟩
      exact hinc ⟨r α, hrf, hrg⟩

/-! ### Part 1: Łoś transfer for `diagEmbed` -/

private theorem part1 (P : ForcingPoset) (κ : Type) (U : Ultrafilter κ) (p q : P.P) :
    ((ultPoset P U).le (diagEmbed P U p) (diagEmbed P U q) ↔ P.le p q) ∧
    (Compat (ultPoset P U) (diagEmbed P U p) (diagEmbed P U q) ↔ Compat P p q) := by
  constructor
  · constructor
    · intro h
      rcases uf_nonempty U h with ⟨_, hpq⟩
      exact hpq
    · intro h
      exact U.upward U.univ_mem fun _ _ => h
  · constructor
    · rintro ⟨x, hxp, hxq⟩
      induction x using Quot.ind with
      | _ r =>
        rcases uf_nonempty U (U.inter_mem hxp hxq) with ⟨α, hp, hq⟩
        exact ⟨r α, hp, hq⟩
    · rintro ⟨r, hrp, hrq⟩
      exact ⟨diagEmbed P U r,
        U.upward U.univ_mem fun _ _ => hrp,
        U.upward U.univ_mem fun _ _ => hrq⟩

/-! ### Part 2: Chain-condition transfer under `(I × I)`-completeness -/

private theorem part2 (P : ForcingPoset) (κ I : Type) (U : Ultrafilter κ)
    (hcomp : CompleteFor U (I × I)) (hcc : HasCC P I) :
    HasCC (ultPoset P U) I := by
  rintro ⟨f, hf⟩
  let g : I → κ → P.P := fun i => Classical.choose (Quot.exists_rep (f i))
  have hg : ∀ i, Quot.mk (UltEq P U) (g i) = f i :=
    fun i => Classical.choose_spec (Quot.exists_rep (f i))
  let A : (I × I) → κ → Prop := fun p α => p.1 ≠ p.2 → Incompat P (g p.1 α) (g p.2 α)
  have hA : ∀ p : I × I, U.sets (A p) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact U.upward U.univ_mem fun _ _ hne => False.elim (hne hij)
    · have hinc : Incompat (ultPoset P U) (Quot.mk _ (g i)) (Quot.mk _ (g j)) := by
        rw [hg i, hg j]; exact hf i j hij
      have hsets := (ult_incompat_iff U (g i) (g j)).mp hinc
      exact U.upward hsets fun α hα _ => hα
  rcases uf_nonempty U (hcomp A hA) with ⟨α, hα⟩
  exact hcc ⟨fun i => g i α, fun i j hij => hα (i, j) hij⟩

/-! ### Part 3: Uncountability preservation (c.c.c. & complete ultrapowers) -/

private def natPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private def natUnpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let (a, b) := natUnpair n
    match a with
    | 0 => (b + 1, 0)
    | a' + 1 => (a', b + 1)

private theorem natUnpair_surj : ∀ a b : Nat, ∃ n : Nat, natUnpair n = (a, b) := by
  have hsum : ∀ s a b : Nat, a + b = s → ∃ n : Nat, natUnpair n = (a, b) := by
    intro s
    induction s with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; exact ⟨0, rfl⟩
    | succ s ih =>
      intro a b hab
      induction b generalizing a with
      | zero =>
        rcases ih 0 s (by omega) with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        simp only [natUnpair, hn]
        have ha : a = s + 1 := by omega
        subst ha; rfl
      | succ b' ihb =>
        rcases ihb (a + 1) (by omega) with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        simp only [natUnpair, hn]
  intro a b
  exact hsum (a + b) a b rfl

private theorem countable_of_ccc_strata {P : ForcingPoset} {β : Type}
    (hccc : HasCCC P) (q : β → P.P) (idx : β → Nat)
    (hinc : ∀ b1 b2 : β, b1 ≠ b2 → idx b1 = idx b2 → Incompat P (q b1) (q b2)) :
    ¬ IsUncountable β := by
  have hinj_on : ∀ b1 b2 : β, idx b1 = idx b2 → q b1 = q b2 → b1 = b2 := by
    intro b1 b2 hn hq
    apply Classical.byContradiction
    intro hne
    exact hinc b1 b2 hne hn ⟨q b1, P.le_refl _, hq ▸ P.le_refl _⟩
  have hcnt : ∀ n : Nat, ∃ e : Nat → Option P.P,
      ∀ p : P.P, (∃ b : β, q b = p ∧ idx b = n) → ∃ k : Nat, e k = some p := by
    intro n
    apply hccc (fun p => ∃ b : β, q b = p ∧ idx b = n)
    rintro p1 p2 ⟨b1, rfl, hn1⟩ ⟨b2, rfl, hn2⟩ hne
    have hbne : b1 ≠ b2 := fun h => hne (congrArg q h)
    exact hinc b1 b2 hbne (hn1.trans hn2.symm)
  let e : Nat → Nat → Option P.P := fun n => Classical.choose (hcnt n)
  have he : ∀ n p, (∃ b : β, q b = p ∧ idx b = n) → ∃ k, e n k = some p :=
    fun n => Classical.choose_spec (hcnt n)
  let enum : Nat → Option β := fun m =>
    let (n, k) := natUnpair m
    match e n k with
    | none => none
    | some p =>
      if h : ∃ b : β, q b = p ∧ idx b = n then some (Classical.choose h) else none
  intro hunc
  apply hunc
  refine ⟨enum, fun b => ?_⟩
  rcases he (idx b) (q b) ⟨b, rfl, rfl⟩ with ⟨k, hk⟩
  rcases natUnpair_surj (idx b) k with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  simp only [enum, hm, hk]
  have hex : ∃ b' : β, q b' = q b ∧ idx b' = idx b := ⟨b, rfl, rfl⟩
  rw [dif_pos hex]
  congr 1
  have hspec := Classical.choose_spec hex
  exact hinj_on _ b hspec.2 hspec.1

private theorem part3a (P : ForcingPoset) (β : Type)
    (hne : Nonempty P.P) (hccc : HasCCC P) (hunc : IsUncountable β)
    (N : ForcingFunName P β) : ¬ ForcesSurj N := by
  intro hsurj
  rcases hne with ⟨p0⟩
  have hex : ∀ b : β, ∃ q : P.P, ∃ n : Nat, N.forces q n b := fun b => by
    rcases hsurj b p0 with ⟨q, _, n, hfn⟩
    exact ⟨q, n, hfn⟩
  let q : β → P.P := fun b => Classical.choose (hex b)
  let idx : β → Nat := fun b => Classical.choose (Classical.choose_spec (hex b))
  have hforces : ∀ b : β, N.forces (q b) (idx b) b :=
    fun b => Classical.choose_spec (Classical.choose_spec (hex b))
  have hinc : ∀ b1 b2 : β, b1 ≠ b2 → idx b1 = idx b2 → Incompat P (q b1) (q b2) := by
    intro b1 b2 hne_b hn hcomp
    have hf1 := hforces b1
    rw [hn] at hf1
    exact hne_b (N.forces_unique hf1 (hforces b2) hcomp)
  exact countable_of_ccc_strata hccc q idx hinc hunc

private theorem part3b (P : ForcingPoset) (κ β : Type) (U : Ultrafilter κ)
    (hne : Nonempty P.P) (hccc : HasCCC P) (hunc : IsUncountable β)
    (hcomp : CompleteFor U (β × β))
    (N : ForcingFunName (ultPoset P U) β) : ¬ ForcesSurj N := by
  intro hsurj
  rcases hne with ⟨p0⟩
  have hex : ∀ b : β, ∃ q : (ultPoset P U).P, ∃ n : Nat, N.forces q n b := fun b => by
    rcases hsurj b (diagEmbed P U p0) with ⟨q, _, n, hfn⟩
    exact ⟨q, n, hfn⟩
  let q : β → (ultPoset P U).P := fun b => Classical.choose (hex b)
  let idx : β → Nat := fun b => Classical.choose (Classical.choose_spec (hex b))
  have hforces : ∀ b : β, N.forces (q b) (idx b) b :=
    fun b => Classical.choose_spec (Classical.choose_spec (hex b))
  let g : β → κ → P.P := fun b => Classical.choose (Quot.exists_rep (q b))
  have hg : ∀ b, Quot.mk (UltEq P U) (g b) = q b :=
    fun b => Classical.choose_spec (Quot.exists_rep (q b))
  let A : (β × β) → κ → Prop := fun p α =>
    (p.1 ≠ p.2 ∧ idx p.1 = idx p.2) → Incompat P (g p.1 α) (g p.2 α)
  have hA : ∀ p : β × β, U.sets (A p) := by
    rintro ⟨b1, b2⟩
    by_cases hcond : b1 ≠ b2 ∧ idx b1 = idx b2
    · have hinc : Incompat (ultPoset P U) (Quot.mk _ (g b1)) (Quot.mk _ (g b2)) := by
        rw [hg b1, hg b2]
        intro hc
        have hf1 := hforces b1
        rw [hcond.2] at hf1
        exact hcond.1 (N.forces_unique hf1 (hforces b2) hc)
      have hsets := (ult_incompat_iff U (g b1) (g b2)).mp hinc
      exact U.upward hsets fun α hα _ => hα
    · exact U.upward U.univ_mem fun _ _ hc => False.elim (hcond hc)
  rcases uf_nonempty U (hcomp A hA) with ⟨α, hα⟩
  exact countable_of_ccc_strata hccc (fun b => g b α) idx
    (fun b1 b2 hne_b hn => hα (b1, b2) ⟨hne_b, hn⟩) hunc

/-! ### Part 4: Sharpness (`cantorAtomPoset` and non-principal ultrafilters on `Nat`) -/

private theorem cantorAtom_ccc : HasCCC cantorAtomPoset := by
  intro A _
  let enum : Nat → Option cantorAtomPoset.P := fun m =>
    match m with
    | 0 => some none
    | m' + 1 =>
      let (n, i) := natUnpair m'
      if h : i < 2 ^ n then some (some ⟨n, ⟨i, h⟩⟩) else none
  refine ⟨enum, fun x _ => ?_⟩
  cases x with
  | none => exact ⟨0, rfl⟩
  | some p =>
    rcases p with ⟨n, ⟨i, hi⟩⟩
    rcases natUnpair_surj n i with ⟨m', hm'⟩
    refine ⟨m' + 1, ?_⟩
    dsimp only [enum]
    rw [hm']
    simp only [dif_pos hi]

private theorem natToBool_uncountable : IsUncountable (Nat → Bool) := by
  rintro ⟨e, he⟩
  let diag : Nat → Bool := fun n =>
    match e n with
    | none => false
    | some f => !(f n)
  rcases he diag with ⟨n, hn⟩
  have h1 : diag n = !(diag n) := by
    change (match e n with | none => false | some f => !(f n)) = !(diag n)
    rw [hn]
  cases h : diag n <;> rw [h] at h1 <;> cases h1

private theorem cantorAtom_hasCC : HasCC cantorAtomPoset (Nat → Bool) := by
  rintro ⟨f, hf⟩
  have hnot := countable_of_ccc_strata cantorAtom_ccc f (fun _ => 0)
    (fun s1 s2 hne _ => hf s1 s2 hne)
  exact hnot natToBool_uncountable

private def encodeBits (s : Nat → Bool) : (n : Nat) → Fin (2 ^ n)
  | 0 => ⟨0, by decide⟩
  | n + 1 =>
    let prev := encodeBits s n
    ⟨prev.val * 2 + (if s n then 1 else 0), by
      have hlt := prev.isLt
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      cases s n <;> simp <;> omega⟩

private theorem encodeBits_ne_of_ne (s1 s2 : Nat → Bool) (k : Nat) (hk : s1 k ≠ s2 k) :
    ∀ n : Nat, k + 1 ≤ n → encodeBits s1 n ≠ encodeBits s2 n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hle heq
    have hval := congrArg Fin.val heq
    simp only [encodeBits] at hval
    by_cases hkn : k = n
    · subst hkn
      cases h1 : s1 k <;> cases h2 : s2 k
      · exact hk (h1.trans h2.symm)
      · simp [h1, h2] at hval; omega
      · simp [h1, h2] at hval; omega
      · exact hk (h1.trans h2.symm)
    · have hprev : (encodeBits s1 n).val = (encodeBits s2 n).val := by
        cases h1 : s1 n <;> cases h2 : s2 n <;> simp [h1, h2] at hval <;> omega
      exact ih (by omega) (Fin.ext hprev)

private theorem cantorAtom_ult_not_cc (U : Ultrafilter Nat) (hcof : IsCofiniteFilter U) :
    ¬ HasCC (ultPoset cantorAtomPoset U) (Nat → Bool) := by
  intro hcc
  apply hcc
  refine ⟨fun s => Quot.mk (UltEq cantorAtomPoset U) (fun n => some ⟨n, encodeBits s n⟩), ?_⟩
  intro s1 s2 hne
  have hex : ∃ k : Nat, s1 k ≠ s2 k := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext k
    exact Classical.byContradiction fun hk => hall ⟨k, hk⟩
  rcases hex with ⟨k, hk⟩
  apply (ult_incompat_iff U _ _).mpr
  apply U.upward (hcof (k + 1))
  intro n hle ⟨r, hr1, hr2⟩
  have hneq := encodeBits_ne_of_ne s1 s2 k hk n hle
  rcases hr1 with h1 | rfl
  · cases h1
  · rcases hr2 with h2 | h2
    · cases h2
    · injection h2 with h2'
      injection h2' with _ h2''
      exact hneq h2''

end OMA.S_mo_163258.Proof

theorem OMA.solution : type_of% @OMA.S_mo_163258.main :=
  ⟨OMA.S_mo_163258.Proof.part1,
   OMA.S_mo_163258.Proof.part2,
   ⟨OMA.S_mo_163258.Proof.part3a, OMA.S_mo_163258.Proof.part3b⟩,
   ⟨⟨OMA.S_mo_163258.Proof.cantorAtom_ccc, OMA.S_mo_163258.Proof.cantorAtom_hasCC⟩,
    OMA.S_mo_163258.Proof.cantorAtom_ult_not_cc⟩⟩
