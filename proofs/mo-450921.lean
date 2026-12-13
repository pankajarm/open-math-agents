import OMAStatements.S_mo_450921
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w3C
open OMA.S_mo_450921 Nat.Partrec

theorem pow_prim : Primrec₂ (fun m q : ℕ => m ^ q) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem testBit_prim : Primrec₂ (fun m q : ℕ => m.testBit q) := by
  have h : Primrec₂ (fun m q : ℕ => decide (m / 2 ^ q % 2 = 1)) := by
    refine PrimrecPred.decide (p := fun a : ℕ × ℕ => a.1 / 2 ^ a.2 % 2 = 1) ?_
    refine Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (pow_prim.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2)) (Primrec.const 1)
  exact h.of_eq (fun m q => (Nat.testBit_eq_decide_div_mod_eq).symm)

theorem testBit_lt {m q : ℕ} (h : m.testBit q = true) : q < m := by
  have := Nat.lt_pow_self (n := q) (by norm_num : 1 < 2)
  have h2 := Nat.ge_two_pow_of_testBit h
  omega

theorem valid_zero (O : Set ℕ) : OracleValid O (Nat.pair 0 0) := by
  constructor <;> intro q hq <;> simp at hq

theorem valid_neg (O : Set ℕ) (q : ℕ) (hq : q ∉ O) : OracleValid O (Nat.pair 0 (2 ^ q)) := by
  constructor
  · intro r hr; simp at hr
  · intro r hr
    simp [Nat.testBit_two_pow] at hr
    subst hr; exact hq

theorem valid_pos (O : Set ℕ) (q : ℕ) (hq : q ∈ O) : OracleValid O (Nat.pair (2 ^ q) 0) := by
  constructor
  · intro r hr
    simp [Nat.testBit_two_pow] at hr
    subst hr; exact hq
  · intro r hr; simp at hr

theorem valid_empty (t : ℕ) : OracleValid ∅ t ↔ t.unpair.1 = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.zero_testBit]
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    exact h.1 i hc
  · intro h
    constructor
    · intro q hq; rw [h] at hq; simp at hq
    · intro q _; simp

/-- Sigma form -/
def SigC (X B : Set ℕ) : Prop :=
  ∃ g : ℕ → Bool, Computable g ∧
    ∀ x, x ∈ B ↔ ∃ t s, OracleValid X t ∧ g (Nat.pair x (Nat.pair t s)) = true

theorem dom_iff (c : Code) (n : ℕ) : (c.eval n).Dom ↔ ∃ s, (Code.evaln s c n).isSome = true := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem h)
    refine ⟨k, ?_⟩
    rw [hk]; rfl
  · rintro ⟨s, hs⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    exact Part.dom_iff_mem.2 ⟨v, Code.evaln_sound hv⟩

theorem sig_of_REIn {X B : Set ℕ} (h : REIn X B) :
    ∃ g : ℕ → Bool, Primrec g ∧
      ∀ x, x ∈ B ↔ ∃ t s, OracleValid X t ∧ g (Nat.pair x (Nat.pair t s)) = true := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun n => (Code.evaln n.unpair.2.unpair.2 c (Nat.pair n.unpair.1 n.unpair.2.unpair.1)).isSome,
    ?_, ?_⟩
  · have := Code.primrec_evaln
    refine Primrec.option_isSome.comp (this.comp (g := fun n : ℕ =>
      ((n.unpair.2.unpair.2, c), Nat.pair n.unpair.1 n.unpair.2.unpair.1)) ?_)
    refine Primrec.pair (Primrec.pair ?_ (Primrec.const c)) ?_
    · exact Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    · exact Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  · intro x
    rw [hc x]
    simp only [Nat.unpair_pair]
    constructor
    · rintro ⟨t, ht, hd⟩
      obtain ⟨s, hs⟩ := (dom_iff c _).1 hd
      exact ⟨t, s, ht, hs⟩
    · rintro ⟨t, s, ht, hs⟩
      exact ⟨t, ht, (dom_iff c _).2 ⟨s, hs⟩⟩

theorem REIn_of_sig {X B : Set ℕ} (h : SigC X B) : REIn X B := by
  obtain ⟨g, hg, hB⟩ := h
  let f : ℕ →. ℕ := fun n => Nat.rfind ((fun s => Part.some (g (Nat.pair n.unpair.1 (Nat.pair n.unpair.2 s)))) : ℕ →. Bool)
  have hf : Partrec f := by
    have hp : Computable₂ (fun (n s : ℕ) => g (Nat.pair n.unpair.1 (Nat.pair n.unpair.2 s))) := by
      refine hg.comp ?_
      exact (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd)).to_comp
    exact Partrec.rfind hp.partrec₂
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
  refine ⟨c, fun x => ?_⟩
  rw [hB x, hc]
  simp only [f, Nat.unpair_pair]
  constructor
  · rintro ⟨t, s, ht, hs⟩
    refine ⟨t, ht, ?_⟩
    exact Nat.rfind_dom.2 ⟨s, by simp [hs], fun _ => trivial⟩
  · rintro ⟨t, ht, hd⟩
    obtain ⟨s, hs, _⟩ := Nat.rfind_dom.1 hd
    exact ⟨t, s, ht, by simpa using hs⟩


theorem ofNatCode_encode (c : Code) : Code.ofNatCode (Encodable.encode c) = c := by
  rw [← Code.ofNatCode_eq]; exact Denumerable.ofNat_encode c

theorem ofNatCode_prim : Primrec Code.ofNatCode := by
  rw [← Code.ofNatCode_eq]; exact Primrec.ofNat Code

theorem mem_jump (X : Set ℕ) (c : Code) (x : ℕ) :
    Nat.pair (Encodable.encode c) x ∈ turingJump X ↔
      ∃ t, OracleValid X t ∧ (c.eval (Nat.pair x t)).Dom := by
  simp only [turingJump, Set.mem_ofPred_eq, Nat.unpair_pair, ofNatCode_encode]

theorem red_of_REIn {X B : Set ℕ} (h : REIn X B) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, x ∈ B ↔ f x ∈ turingJump X := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => Nat.pair (Encodable.encode c) x,
    Primrec₂.natPair.comp (Primrec.const _) Primrec.id, fun x => ?_⟩
  rw [hc x, mem_jump]

theorem REIn_of_red {X B : Set ℕ} (f : ℕ → ℕ) (hf : Computable f)
    (h : ∀ x, x ∈ B ↔ f x ∈ turingJump X) : REIn X B := by
  let F : ℕ →. ℕ := fun n => Code.eval (Code.ofNatCode (f n.unpair.1).unpair.1)
    (Nat.pair (f n.unpair.1).unpair.2 n.unpair.2)
  have hF : Partrec F := by
    refine Code.eval_part.comp ?_ ?_
    · exact ofNatCode_prim.to_comp.comp (Computable.fst.comp (Computable.unpair.comp
        (hf.comp (Computable.fst.comp Computable.unpair))))
    · exact Computable₂.comp (Primrec₂.natPair.to_comp) (Computable.snd.comp (Computable.unpair.comp
        (hf.comp (Computable.fst.comp Computable.unpair)))) (Computable.snd.comp Computable.unpair)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF)
  refine ⟨c, fun x => ?_⟩
  rw [h x, hc]
  simp only [F, turingJump, Set.mem_ofPred_eq, Nat.unpair_pair]

theorem jump_RE (X : Set ℕ) : REIn X (turingJump X) :=
  REIn_of_red id Computable.id (fun _ => Iff.rfl)

theorem compl_RE (Z : Set ℕ) : REIn Z Zᶜ := by
  apply REIn_of_sig
  refine ⟨fun n => n.unpair.2.unpair.1.unpair.2.testBit n.unpair.1, ?_, fun x => ?_⟩
  · refine (testBit_prim.comp ?_ (Primrec.fst.comp Primrec.unpair)).to_comp
    exact Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.snd.comp Primrec.unpair))))
  · simp only [Nat.unpair_pair]
    constructor
    · intro hx
      exact ⟨_, 0, valid_neg Z x hx, by simp [Nat.testBit_two_pow]⟩
    · rintro ⟨t, s, ht, hb⟩
      exact ht.2 x hb

theorem diag (X : Set ℕ) : ¬ REIn X (turingJump X)ᶜ := by
  rintro ⟨c, hc⟩
  let F : ℕ →. ℕ := fun n => c.eval (Nat.pair (Nat.pair n.unpair.1 n.unpair.1) n.unpair.2)
  have hF : Partrec F := by
    refine Code.eval_part.comp (Computable.const c) ?_
    exact (Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)).to_comp
  obtain ⟨e, he⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF)
  have h1 := hc (Nat.pair (Encodable.encode e) (Encodable.encode e))
  rw [Set.mem_compl_iff, mem_jump, he] at h1
  simp only [F, Nat.unpair_pair] at h1
  exact iff_not_self h1.symm


theorem cs_of_bool (G : ℕ → Bool) (hG : Computable G) : ComputableSet {z | G z = false} := by
  have hF : Computable (fun z => cond (G z) 1 0) :=
    Computable.cond hG (Computable.const 1) (Computable.const 0)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF.partrec)
  refine ⟨c, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [hc]
    simp only [Set.mem_ofPred_eq] at hx
    simp [hx]
  · rw [hc]
    simp only [Set.mem_ofPred_eq, Bool.not_eq_false] at hx
    simp [hx]

theorem cs_mem {S : Set ℕ} {c : Code} (hc : ∀ x : ℕ, (x ∈ S → 0 ∈ c.eval x) ∧ (x ∉ S → 1 ∈ c.eval x))
    (z : ℕ) : z ∉ S ↔ ∃ s, Code.evaln s c z = some 1 := by
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 ((hc z).2 hz)
    exact ⟨k, hk⟩
  · rintro ⟨s, hs⟩ hz
    have h1 := Code.evaln_sound (show 1 ∈ Code.evaln s c z from hs)
    have h0 := (hc z).1 hz
    have := Part.mem_unique h0 h1
    omega

theorem base_lemma (B : Set ℕ) : REIn ∅ B ↔
    ∃ A : Set ℕ, ComputableSet Aᶜ ∧ ∀ x, x ∈ B ↔ ∃ y, Nat.pair x y ∈ A := by
  constructor
  · intro h
    obtain ⟨g, hg, hB⟩ := sig_of_REIn h
    let G : ℕ → Bool := fun z =>
      g (Nat.pair z.unpair.1 (Nat.pair (Nat.pair 0 z.unpair.2.unpair.1) z.unpair.2.unpair.2))
    have hG : Primrec G := by
      refine hg.comp ?_
      refine Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair) ?_
      refine Primrec₂.natPair.comp ?_ ?_
      · exact Primrec₂.natPair.comp (Primrec.const 0)
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      · exact Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    refine ⟨{z | G z = true}, ?_, fun x => ?_⟩
    · have : ({z | G z = true} : Set ℕ)ᶜ = {z | G z = false} := by
        ext z; simp
      rw [this]
      exact cs_of_bool G hG.to_comp
    · rw [hB x]
      constructor
      · rintro ⟨t, s, ht, hgt⟩
        refine ⟨Nat.pair t.unpair.2 s, ?_⟩
        have h0 := (valid_empty t).1 ht
        simp only [Set.mem_ofPred_eq, G, Nat.unpair_pair]
        rw [← h0, Nat.pair_unpair]
        exact hgt
      · rintro ⟨y, hy⟩
        simp only [Set.mem_ofPred_eq, G, Nat.unpair_pair] at hy
        exact ⟨_, _, (valid_empty _).2 (by simp), hy⟩
  · rintro ⟨A, ⟨c, hc⟩, hB⟩
    apply REIn_of_sig
    refine ⟨fun n => decide (Code.evaln n.unpair.2.unpair.2 c
      (Nat.pair n.unpair.1 n.unpair.2.unpair.1.unpair.2) = some 1), ?_, fun x => ?_⟩
    · refine Primrec.to_comp ?_
      refine PrimrecPred.decide (p := fun n : ℕ => Code.evaln n.unpair.2.unpair.2 c
        (Nat.pair n.unpair.1 n.unpair.2.unpair.1.unpair.2) = some 1) ?_
      refine Primrec.eq.comp ?_ (Primrec.const _)
      refine Code.primrec_evaln.comp (g := fun n : ℕ =>
        ((n.unpair.2.unpair.2, c), Nat.pair n.unpair.1 n.unpair.2.unpair.1.unpair.2)) ?_
      refine Primrec.pair (Primrec.pair ?_ (Primrec.const c)) ?_
      · exact Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
      · exact Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp
            (Primrec.snd.comp Primrec.unpair)))))
    · rw [hB x]
      simp only [Nat.unpair_pair, decide_eq_true_eq]
      constructor
      · rintro ⟨y, hy⟩
        have : Nat.pair x y ∉ Aᶜ := fun h => h hy
        obtain ⟨s, hs⟩ := (cs_mem hc _).1 this
        exact ⟨Nat.pair 0 y, s, (valid_empty _).2 (by simp), by simpa using hs⟩
      · rintro ⟨t, s, _, hs⟩
        have := (cs_mem hc _).2 ⟨s, hs⟩
        exact ⟨_, by simpa using this⟩


theorem u1 : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp Primrec.unpair
theorem u2 : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp Primrec.unpair

/-- witness test -/
def Hq (q w : ℕ) : Bool :=
  (Code.evaln w.unpair.2 (Code.ofNatCode q.unpair.1) (Nat.pair q.unpair.2 w.unpair.1)).isSome

/-- witness lookup -/
def wit (L q : ℕ) : ℕ := (Denumerable.ofNat (List ℕ) L).getD q 0

theorem Hq_prim : Primrec₂ Hq := by
  refine Primrec.option_isSome.comp (Code.primrec_evaln.comp (g := fun v : ℕ × ℕ =>
    ((v.2.unpair.2, Code.ofNatCode v.1.unpair.1), Nat.pair v.1.unpair.2 v.2.unpair.1)) ?_)
  refine Primrec.pair (Primrec.pair (u2.comp Primrec.snd) (ofNatCode_prim.comp (u1.comp Primrec.fst))) ?_
  exact Primrec₂.natPair.comp (u2.comp Primrec.fst) (u1.comp Primrec.snd)

theorem wit_prim : Primrec₂ wit := by
  exact (Primrec.list_getD 0).comp ((Primrec.ofNat (List ℕ)).comp Primrec.fst) Primrec.snd

theorem memJ_iff (X : Set ℕ) (q : ℕ) :
    q ∈ turingJump X ↔ ∃ w, OracleValid X w.unpair.1 ∧ Hq q w = true := by
  simp only [turingJump, Set.mem_ofPred_eq, Hq]
  constructor
  · rintro ⟨t, ht, hd⟩
    obtain ⟨s, hs⟩ := (dom_iff _ _).1 hd
    exact ⟨Nat.pair t s, by simpa using ht, by simpa using hs⟩
  · rintro ⟨w, hw, hs⟩
    exact ⟨w.unpair.1, hw, (dom_iff _ _).2 ⟨_, hs⟩⟩

theorem key_back (X B : Set ℕ) (A : Set ℕ) (hA : REIn X Aᶜ)
    (hB : ∀ x, x ∈ B ↔ ∃ y, Nat.pair x y ∈ A) : REIn (turingJump X) B := by
  obtain ⟨f, hf, hfA⟩ := red_of_REIn hA
  apply REIn_of_sig
  refine ⟨fun n => n.unpair.2.unpair.1.unpair.2.testBit (f (Nat.pair n.unpair.1 n.unpair.2.unpair.2)),
    ?_, fun x => ?_⟩
  · exact (testBit_prim.comp (u2.comp (u1.comp u2))
      (hf.comp (Primrec₂.natPair.comp u1 (u2.comp u2)))).to_comp
  · rw [hB x]
    simp only [Nat.unpair_pair]
    constructor
    · rintro ⟨y, hy⟩
      have h1 : f (Nat.pair x y) ∉ turingJump X := fun h => ((hfA _).2 h) hy
      exact ⟨_, y, valid_neg _ _ h1, by simp⟩
    · rintro ⟨t, y, ht, hb⟩
      refine ⟨y, ?_⟩
      by_contra hc
      exact ht.2 _ hb ((hfA _).1 hc)


/-- t component -/
def zT (z : ℕ) : ℕ := z.unpair.2.unpair.1
/-- s component -/
def zS (z : ℕ) : ℕ := z.unpair.2.unpair.2.unpair.1
/-- list component -/
def zL (z : ℕ) : ℕ := z.unpair.2.unpair.2.unpair.2
/-- X-certificate for the q-th positive query -/
def WW (z q : ℕ) : ℕ := (wit (zL z) q).unpair.1

theorem zT_prim : Primrec zT := u1.comp u2
theorem zS_prim : Primrec zS := u1.comp (u2.comp u2)
theorem zL_prim : Primrec zL := u2.comp (u2.comp u2)
theorem WW_prim : Primrec₂ WW := u1.comp (wit_prim.comp (zL_prim.comp Primrec.fst) Primrec.snd)

/-- decidable good part -/
def GoodP (g : ℕ → Bool) (z : ℕ) : Prop :=
  g (Nat.pair z.unpair.1 (Nat.pair (zT z) (zS z))) = true ∧
  ∀ q < (zT z).unpair.1, (zT z).unpair.1.testBit q = true → Hq q (wit (zL z) q) = true

/-- inner a: m = pair q n -/
def R3a (q' m : ℕ) : Prop :=
  (WW m.unpair.2.unpair.1 m.unpair.1).unpair.1.testBit q' = true ∧
    m.unpair.2.unpair.2.unpair.1.unpair.2.testBit q' = true
/-- inner b -/
def R3b (q' m : ℕ) : Prop :=
  (WW m.unpair.2.unpair.1 m.unpair.1).unpair.2.testBit q' = true ∧
    m.unpair.2.unpair.2.unpair.1.unpair.1.testBit q' = true

/-- middle -/
def R2 (q n : ℕ) : Prop :=
  (zT n.unpair.1).unpair.1.testBit q = true ∧
    ((∃ q' < (WW n.unpair.1 q).unpair.1, R3a q' (Nat.pair q n)) ∨
     (∃ q' < (WW n.unpair.1 q).unpair.2, R3b q' (Nat.pair q n)))

/-- bad negative -/
def RN (q n : ℕ) : Prop :=
  (zT n.unpair.1).unpair.2.testBit q = true ∧ Hq q n.unpair.2 = true

/-- the full predicate on n = pair z (pair t0 s0) -/
def Gp (g : ℕ → Bool) (n : ℕ) : Prop :=
  ¬ GoodP g n.unpair.1 ∨ (∃ q < (zT n.unpair.1).unpair.1, R2 q n) ∨
    (∃ q < (zT n.unpair.1).unpair.2, RN q n)

theorem tbP {f h : ℕ × ℕ → ℕ} (hf : Primrec f) (hh : Primrec h) :
    PrimrecPred (fun v : ℕ × ℕ => (f v).testBit (h v) = true) :=
  Primrec.eq.comp (testBit_prim.comp hf hh) (Primrec.const true)

theorem R3a_prim : PrimrecRel R3a := by
  refine PrimrecPred.and (tbP ?_ Primrec.fst) (tbP ?_ Primrec.fst)
  · exact u1.comp (WW_prim.comp (u1.comp (u2.comp Primrec.snd)) (u1.comp Primrec.snd))
  · exact u2.comp (u1.comp (u2.comp (u2.comp Primrec.snd)))

theorem R3b_prim : PrimrecRel R3b := by
  refine PrimrecPred.and (tbP ?_ Primrec.fst) (tbP ?_ Primrec.fst)
  · exact u2.comp (WW_prim.comp (u1.comp (u2.comp Primrec.snd)) (u1.comp Primrec.snd))
  · exact u1.comp (u1.comp (u2.comp (u2.comp Primrec.snd)))

theorem R2_prim : PrimrecRel R2 := by
  refine PrimrecPred.and (tbP (u1.comp (zT_prim.comp (u1.comp Primrec.snd))) Primrec.fst) ?_
  refine PrimrecPred.or ?_ ?_
  · exact R3a_prim.exists_lt.comp (u1.comp (WW_prim.comp (u1.comp Primrec.snd) Primrec.fst))
      Primrec₂.natPair
  · exact R3b_prim.exists_lt.comp (u2.comp (WW_prim.comp (u1.comp Primrec.snd) Primrec.fst))
      Primrec₂.natPair

theorem RN_prim : PrimrecRel RN := by
  refine PrimrecPred.and (tbP (u2.comp (zT_prim.comp (u1.comp Primrec.snd))) Primrec.fst) ?_
  exact Primrec.eq.comp (Hq_prim.comp Primrec.fst (u2.comp Primrec.snd)) (Primrec.const true)

theorem GoodP_prim (g : ℕ → Bool) (hg : Primrec g) : PrimrecPred (GoodP g) := by
  refine PrimrecPred.and ?_ ?_
  · exact Primrec.eq.comp (hg.comp (Primrec₂.natPair.comp u1 (Primrec₂.natPair.comp zT_prim zS_prim)))
      (Primrec.const true)
  · have : PrimrecRel (fun q z : ℕ => (zT z).unpair.1.testBit q = true → Hq q (wit (zL z) q) = true) := by
      refine PrimrecPred.or (q := fun v : ℕ × ℕ => Hq v.1 (wit (zL v.2) v.1) = true) (PrimrecPred.not (tbP (u1.comp (zT_prim.comp Primrec.snd)) Primrec.fst)) ?_
        |>.of_eq ?_
      · exact Primrec.eq.comp (Hq_prim.comp Primrec.fst (wit_prim.comp (zL_prim.comp Primrec.snd)
          Primrec.fst)) (Primrec.const true)
      · intro v; simp only [imp_iff_not_or]
    exact this.forall_lt.comp (u1.comp zT_prim) Primrec.id

theorem Gp_prim (g : ℕ → Bool) (hg : Primrec g) : PrimrecPred (Gp g) := by
  refine PrimrecPred.or (PrimrecPred.not ((GoodP_prim g hg).comp u1)) (PrimrecPred.or ?_ ?_)
  · exact R2_prim.exists_lt.comp (u1.comp (zT_prim.comp u1)) Primrec.id
  · exact RN_prim.exists_lt.comp (u2.comp (zT_prim.comp u1)) Primrec.id


theorem wit_list (P : ℕ) (wf : ℕ → ℕ) (q : ℕ) (hq : q < P) :
    wit (Encodable.encode ((List.range P).map wf)) q = wf q := by
  unfold wit
  rw [Denumerable.ofNat_encode]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]

theorem Gp_pair (g : ℕ → Bool) (z t₀ s₀ : ℕ) : Gp g (Nat.pair z (Nat.pair t₀ s₀)) ↔
    ¬ GoodP g z ∨ (∃ q < (zT z).unpair.1, (zT z).unpair.1.testBit q = true ∧
      ((∃ q' < (WW z q).unpair.1, (WW z q).unpair.1.testBit q' = true ∧ t₀.unpair.2.testBit q' = true) ∨
       (∃ q' < (WW z q).unpair.2, (WW z q).unpair.2.testBit q' = true ∧ t₀.unpair.1.testBit q' = true))) ∨
    (∃ q < (zT z).unpair.2, (zT z).unpair.2.testBit q = true ∧ Hq q (Nat.pair t₀ s₀) = true) := by
  simp only [Gp, R2, R3a, R3b, RN, Nat.unpair_pair]

theorem key_fwd (X B : Set ℕ) (h : REIn (turingJump X) B) :
    ∃ A : Set ℕ, REIn X Aᶜ ∧ ∀ x, x ∈ B ↔ ∃ y, Nat.pair x y ∈ A := by
  obtain ⟨g, hg, hB⟩ := sig_of_REIn h
  refine ⟨{z | GoodP g z ∧
      (∀ q < (zT z).unpair.1, (zT z).unpair.1.testBit q = true → OracleValid X (WW z q)) ∧
      (∀ q, (zT z).unpair.2.testBit q = true → q ∉ turingJump X)}, ?_, ?_⟩
  · apply REIn_of_sig
    obtain ⟨hdec, hGpr⟩ := Gp_prim g hg
    refine ⟨fun n => @decide (Gp g n) (hdec n), hGpr.to_comp, fun z => ?_⟩
    simp only [decide_eq_true_iff, Gp_pair]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      by_cases hG : GoodP g z
      · by_cases hV : ∀ q < (zT z).unpair.1, (zT z).unpair.1.testBit q = true → OracleValid X (WW z q)
        · have hN : ¬ ∀ q, (zT z).unpair.2.testBit q = true → q ∉ turingJump X :=
            fun hN => hz ⟨hG, hV, hN⟩
          push Not at hN
          obtain ⟨q, hq, hJ⟩ := hN
          obtain ⟨w, hw, hH⟩ := (memJ_iff X q).1 hJ
          refine ⟨w.unpair.1, w.unpair.2, hw, Or.inr (Or.inr ⟨q, testBit_lt hq, hq, ?_⟩)⟩
          simpa using hH
        · push Not at hV
          obtain ⟨q, hqP, hq, hnv⟩ := hV
          unfold OracleValid at hnv
          by_cases hp : ∀ q' : ℕ, (WW z q).unpair.1.testBit q' = true → q' ∈ X
          · have hn : ¬ ∀ q' : ℕ, (WW z q).unpair.2.testBit q' = true → q' ∉ X := fun hn => hnv ⟨hp, hn⟩
            push Not at hn
            obtain ⟨q', hb, hX⟩ := hn
            refine ⟨_, 0, valid_pos X q' hX, Or.inr (Or.inl ⟨q, hqP, hq, Or.inr ⟨q', testBit_lt hb, hb, ?_⟩⟩)⟩
            simp [Nat.testBit_two_pow]
          · push Not at hp
            obtain ⟨q', hb, hX⟩ := hp
            refine ⟨_, 0, valid_neg X q' hX, Or.inr (Or.inl ⟨q, hqP, hq, Or.inl ⟨q', testBit_lt hb, hb, ?_⟩⟩)⟩
            simp [Nat.testBit_two_pow]
      · exact ⟨_, 0, valid_zero X, Or.inl hG⟩
    · rintro ⟨t₀, s₀, ht₀, hGp⟩ ⟨hG, hV, hN⟩
      rcases hGp with hGp | ⟨q, hqP, hq, ⟨q', _, hb, hb'⟩ | ⟨q', _, hb, hb'⟩⟩ | ⟨q, _, hq, hH⟩
      · exact hGp hG
      · exact ht₀.2 q' hb' ((hV q hqP hq).1 q' hb)
      · exact (hV q hqP hq).2 q' hb (ht₀.1 q' hb')
      · exact hN q hq ((memJ_iff X q).2 ⟨Nat.pair t₀ s₀, by simpa using ht₀, hH⟩)
  · intro x
    rw [hB x]
    constructor
    · rintro ⟨t, s, ht, hgt⟩
      have hex : ∀ q, ∃ w, t.unpair.1.testBit q = true → OracleValid X w.unpair.1 ∧ Hq q w = true := by
        intro q
        by_cases hq : t.unpair.1.testBit q = true
        · obtain ⟨w, hw⟩ := (memJ_iff X q).1 (ht.1 q hq)
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun h => absurd h hq⟩
      choose wf hwf using hex
      refine ⟨Nat.pair t (Nat.pair s (Encodable.encode ((List.range t.unpair.1).map wf))), ?_⟩
      simp only [Set.mem_ofPred_eq, GoodP, zT, zS, zL, WW, Nat.unpair_pair]
      refine ⟨⟨hgt, fun q hqP hq => ?_⟩, fun q hqP hq => ?_, fun q hq => ht.2 q hq⟩
      · rw [wit_list _ _ _ hqP]; exact (hwf q hq).2
      · rw [wit_list _ _ _ hqP]; exact (hwf q hq).1
    · rintro ⟨y, hG, hV, hN⟩
      simp only [GoodP, zT, zS, zL, WW, Nat.unpair_pair] at hG hV hN
      refine ⟨y.unpair.1, y.unpair.2.unpair.1, ⟨fun q hq => ?_, hN⟩, hG.1⟩
      exact (memJ_iff X q).2 ⟨_, hV q (testBit_lt hq) hq, hG.2 q (testBit_lt hq) hq⟩


theorem post (n : ℕ) : ∀ B : Set ℕ, Sigma0Fin (n + 1) B ↔ REIn (iterJump n) B := by
  induction n with
  | zero =>
    intro B
    show (∃ A : Set ℕ, ComputableSet Aᶜ ∧ ∀ x, x ∈ B ↔ ∃ y, Nat.pair x y ∈ A) ↔ REIn ∅ B
    rw [base_lemma]
  | succ n ih =>
    intro B
    show (∃ A : Set ℕ, Sigma0Fin (n + 1) Aᶜ ∧ ∀ x, x ∈ B ↔ ∃ y, Nat.pair x y ∈ A) ↔
      REIn (turingJump (iterJump n)) B
    constructor
    · rintro ⟨A, hA, hB⟩
      exact key_back _ B A ((ih _).1 hA) hB
    · intro h
      obtain ⟨A, hA, hB⟩ := key_fwd _ B h
      exact ⟨A, (ih _).2 hA, hB⟩

theorem trans_ofNat (n : ℕ) : transJump (OrdNot.ofNat n) = iterJump n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show turingJump (transJump (OrdNot.ofNat n)) = turingJump (iterJump n)
    rw [ih]

theorem ofNat_code (n : ℕ) : (OrdNot.ofNat n).code = (Nat.pair 1)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem ofNat_valid (n : ℕ) : (OrdNot.ofNat n).Valid := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

theorem omega_part : ∃ ωNot ωSqNot : OrdNot,
      ωNot.Valid ∧ ωSqNot.Valid ∧
      (∃ e f, ωNot = OrdNot.lim e f ∧ ∀ n, f n = OrdNot.ofNat n) ∧
      (∃ e g, ωSqNot = OrdNot.lim e g) := by
  have hF : Computable (fun n : ℕ => (Nat.pair 1)^[n] 0) :=
    (Primrec.nat_iterate Primrec.id (Primrec.const 0)
      (Primrec₂.natPair.comp (Primrec.const 1) Primrec.snd).to₂).to_comp
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF.partrec)
  refine ⟨OrdNot.lim (Encodable.encode c) OrdNot.ofNat, OrdNot.lim (Encodable.encode Code.zero) (fun _ => OrdNot.zero),
    ?_, ?_, ⟨_, _, rfl, fun _ => rfl⟩, ⟨_, _, rfl⟩⟩
  · intro n
    refine ⟨?_, ofNat_valid n⟩
    rw [ofNatCode_encode, hc, ofNat_code]
    rfl
  · intro n
    refine ⟨?_, trivial⟩
    rw [ofNatCode_encode]
    simp [Code.eval]
    rfl

theorem solAll : type_of% @OMA.S_mo_450921.main := by
  refine ⟨post, trans_ofNat, fun a => ⟨jump_RE _, fun B => ⟨fun h => ?_, fun h => ?_⟩,
    compl_RE _, diag _⟩, omega_part⟩
  · obtain ⟨f, hf, h'⟩ := red_of_REIn h
    exact ⟨f, hf.to_comp, h'⟩
  · obtain ⟨f, hf, h'⟩ := h
    exact REIn_of_red f hf h'

end OMA.X224w3C

theorem OMA.solution : type_of% @OMA.S_mo_450921.main := OMA.X224w3C.solAll
