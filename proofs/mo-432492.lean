import OMAStatements.S_mo_432492
import Mathlib

namespace OMA_H_S
open OMA.S_mo_432492

def or' (a b : Fml) : Fml := .neg (.and (.neg a) (.neg b))
def imp (a b : Fml) : Fml := .neg (.and a (.neg b))
def iff' (a b : Fml) : Fml := .and (imp a b) (imp b a)
def ex (i : ℕ) (a : Fml) : Fml := .neg (.all i (.neg a))
def pairF (p y z q r : ℕ) : Fml :=
  .all q (iff' (.mem q p) (or' (.all r (iff' (.mem r q) (.eq r y)))
    (.all r (iff' (.mem r q) (or' (.eq r y) (.eq r z))))))

variable {M : Type} {E : M → M → Prop}

@[simp] lemma s_mem (v : ℕ → M) (i j) : Sat E v (.mem i j) = E (v i) (v j) := rfl
@[simp] lemma s_eq (v : ℕ → M) (i j) : Sat E v (.eq i j) = (v i = v j) := rfl
@[simp] lemma s_neg (v : ℕ → M) (a) : Sat E v (.neg a) = ¬ Sat E v a := rfl
@[simp] lemma s_and (v : ℕ → M) (a b) : Sat E v (.and a b) = (Sat E v a ∧ Sat E v b) := rfl
@[simp] lemma s_all (v : ℕ → M) (i a) : Sat E v (.all i a) = ∀ x, Sat E (Function.update v i x) a := rfl
@[simp] lemma s_or (v : ℕ → M) (a b) : Sat E v (or' a b) ↔ Sat E v a ∨ Sat E v b := by
  simp only [or', s_neg, s_and]; tauto
@[simp] lemma s_imp (v : ℕ → M) (a b) : Sat E v (imp a b) ↔ (Sat E v a → Sat E v b) := by
  simp only [imp, s_neg, s_and]; tauto
@[simp] lemma s_iff (v : ℕ → M) (a b) : Sat E v (iff' a b) ↔ (Sat E v a ↔ Sat E v b) := by
  simp only [iff', s_and, s_imp]; exact iff_def.symm
@[simp] lemma s_ex (v : ℕ → M) (i a) : Sat E v (ex i a) ↔ ∃ x, Sat E (Function.update v i x) a := by
  simp only [ex, s_neg, s_all, not_forall, not_not]

lemma s_pair (v : ℕ → M) (p y z q r : ℕ) (h1 : q ≠ p) (h2 : q ≠ y) (h3 : q ≠ z) (h4 : r ≠ q) (h5 : r ≠ y) (h6 : r ≠ z) :
    Sat E v (pairF p y z q r) ↔ IsPair E (v p) (v y) (v z) := by
  simp [pairF, IsPair, Function.update_apply, h1.symm, h2.symm, h3.symm, h4, h4.symm, h5.symm, h6.symm]

abbrev nm (a b : ℕ) := Nat.pair a b

def tr (σ : ℕ → ℕ) : Fml → Fml
  | .mem a b => ex (nm 3 (σ b)) (ex (nm 4 (σ b)) (.and (.mem (nm 3 (σ b)) (nm 1 (σ b)))
      (.and (pairF (nm 3 (σ b)) (nm 0 b) (nm 4 (σ b)) (nm 5 (σ b)) (nm 6 (σ b))) (.mem (nm 0 a) (nm 4 (σ b))))))
  | .eq a b => .eq (nm 0 a) (nm 0 b)
  | .neg a => .neg (tr σ a)
  | .and a b => .and (tr σ a) (tr σ b)
  | .all i a => .all (nm 0 i) (imp (.mem (nm 0 i) (nm 2 (σ i))) (tr σ a))

def ty (σ : ℕ → ℕ) (n : ℕ) : ℕ :=
  match n.unpair.1 with
  | 0 => σ n.unpair.2
  | 1 => n.unpair.2 + 3
  | 2 => n.unpair.2 + 1
  | 3 => n.unpair.2 + 2
  | 4 => n.unpair.2
  | 5 => n.unpair.2 + 1
  | _ => n.unpair.2

lemma tr_typed (σ : ℕ → ℕ) (φ : Fml) (h : Typed σ φ) : Typed (ty σ) (tr σ φ) := by
  induction φ with
  | mem a b =>
    simp only [Typed] at h
    simp [tr, ex, pairF, iff', imp, or', Typed, ty, nm, Nat.unpair_pair, h]
  | eq a b => simpa [tr, Typed, ty, nm, Nat.unpair_pair] using h
  | neg a ih => exact ih h
  | and a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | all i a ih =>
    simp only [tr, imp, Typed]
    exact ⟨by simp [ty, nm, Nat.unpair_pair], ih h⟩

lemma tr_sat (A J : M) (σ : ℕ → ℕ) (φ : Fml) : ∀ (w : ℕ → M) (v : ℕ → {x // E x A}),
    (∀ k, w (nm 0 k) = (v k).1) → (∀ t, w (nm 1 t) = J) → (∀ t, w (nm 2 t) = A) →
    (Sat E w (tr σ φ) ↔ Sat (NewMem E A J) v φ) := by
  induction φ with
  | mem a b =>
    intro w v h0 h1 h2
    simp only [tr, s_ex, s_and, s_mem]
    unfold NewMem OMA.S_mo_432492.Rel
    have key : ∀ x z : M, Sat E (Function.update (Function.update w (nm 3 (σ b)) x) (nm 4 (σ b)) z)
        (pairF (nm 3 (σ b)) (nm 0 b) (nm 4 (σ b)) (nm 5 (σ b)) (nm 6 (σ b))) ↔ IsPair E x (v b).1 z := by
      intro x z
      rw [s_pair _ _ _ _ _ _ (by simp [nm, Nat.pair_eq_pair]) (by simp [nm, Nat.pair_eq_pair])
        (by simp [nm, Nat.pair_eq_pair]) (by simp [nm, Nat.pair_eq_pair]) (by simp [nm, Nat.pair_eq_pair])
        (by simp [nm, Nat.pair_eq_pair])]
      simp [Function.update_apply, nm, Nat.pair_eq_pair, h0]
    simp only [key]
    simp [Function.update_apply, nm, Nat.pair_eq_pair]
    simp only [nm] at h0 h1
    simp only [h0, h1]
    constructor
    · rintro ⟨p, hp, z, hq, ha⟩; exact ⟨z, ⟨p, hp, hq⟩, ha⟩
    · rintro ⟨z, ⟨p, hp, hq⟩, ha⟩; exact ⟨p, hp, z, hq, ha⟩
  | eq a b =>
    intro w v h0 _ _
    simp only [tr, s_eq, h0]
    exact Subtype.ext_iff.symm
  | neg a ih =>
    intro w v h0 h1 h2
    exact not_congr (ih w v h0 h1 h2)
  | and a b iha ihb =>
    intro w v h0 h1 h2
    exact and_congr (iha w v h0 h1 h2) (ihb w v h0 h1 h2)
  | all i a ih =>
    intro w v h0 h1 h2
    have step : ∀ x : {x // E x A}, Sat E (Function.update w (nm 0 i) x.1) (tr σ a) ↔
        Sat (NewMem E A J) (Function.update v i x) a := by
      intro x
      apply ih
      · intro k
        by_cases hk : k = i
        · subst hk; simp
        · rw [Function.update_of_ne (by simp [nm, Nat.pair_eq_pair, hk]), Function.update_of_ne hk, h0]
      · intro t; rw [Function.update_of_ne (by simp [nm, Nat.pair_eq_pair]), h1]
      · intro t; rw [Function.update_of_ne (by simp [nm, Nat.pair_eq_pair]), h2]
    have hA : ∀ x, Function.update w (nm 0 i) x (nm 2 (σ i)) = A := by
      intro x; rw [Function.update_of_ne (by simp [nm, Nat.pair_eq_pair]), h2]
    simp only [tr, s_all, s_imp, s_mem, hA, Function.update_self]
    constructor
    · intro h x; exact (step x).1 (h x.1 x.2)
    · intro h x hx; exact (step ⟨x, hx⟩).2 (h _)

lemma part1 (h : IsStrZ M E) (A J : M) (hJ : IsBij E A J) :
    IsNF {x // E x A} (NewMem E A J) ∧ ¬ ∃ S, IsInjToSingletons E A S := by
  obtain ⟨hf, hsub, hsurj⟩ := hJ
  have mem_iff : ∀ (b : {x // E x A}) (c : M), Rel E J b.1 c → ∀ x, NewMem E A J x b ↔ E x.1 c := by
    intro b c hc x
    constructor
    · rintro ⟨z, hz, hx⟩
      rwa [(hf b.1 b.2).unique hz hc] at hx
    · intro hx; exact ⟨c, hc, hx⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have : ∃ e, ∀ y, E y e → E y A := by
      obtain ⟨a⟩ := h.nonempty
      obtain ⟨b, hb⟩ := h.separation (.neg (.eq 0 0)) ⟨fun _ => 0, rfl⟩ (fun _ => a) 0 a
      exact ⟨b, fun y hy => absurd rfl ((hb y).1 hy).2⟩
    obtain ⟨e, he⟩ := this
    obtain ⟨x, ⟨hx, _⟩, _⟩ := hsurj e he
    exact ⟨⟨x, hx⟩⟩
  · intro a b hab
    obtain ⟨c, hc, _⟩ := hf a.1 a.2
    obtain ⟨d, hd, _⟩ := hf b.1 b.2
    have cd : c = d := by
      apply h.ext
      intro x
      constructor
      · intro hx
        have hxA := hsub _ _ a.2 hc x hx
        exact (mem_iff b d hd ⟨x, hxA⟩).1 ((hab _).1 ((mem_iff a c hc ⟨x, hxA⟩).2 hx))
      · intro hx
        have hxA := hsub _ _ b.2 hd x hx
        exact (mem_iff a c hc ⟨x, hxA⟩).1 ((hab _).2 ((mem_iff b d hd ⟨x, hxA⟩).2 hx))
    subst cd
    exact Subtype.ext ((hsurj c (hsub _ _ a.2 hc)).unique ⟨a.2, hc⟩ ⟨b.2, hd⟩)
  · rintro φ ⟨σ, hσ⟩ v i
    let w : ℕ → M := fun n => if n.unpair.1 = 0 then (v n.unpair.2).1 else if n.unpair.1 = 1 then J else A
    obtain ⟨c, hc⟩ := h.separation (tr σ φ) ⟨_, tr_typed σ φ hσ⟩ w (nm 0 i) A
    have hcA : ∀ y, E y c → E y A := fun y hy => ((hc y).1 hy).1
    obtain ⟨b, ⟨hb, hbc⟩, _⟩ := hsurj c hcA
    refine ⟨⟨b, hb⟩, fun x => ?_⟩
    rw [mem_iff ⟨b, hb⟩ c hbc, hc]
    rw [and_iff_right x.2]
    apply tr_sat
    · intro k
      by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne (by simp [nm, Nat.pair_eq_pair, hk]), Function.update_of_ne hk]
        simp [w, nm, Nat.unpair_pair]
    · intro t; rw [Function.update_of_ne (by simp [nm, Nat.pair_eq_pair])]; simp [w, nm, Nat.unpair_pair]
    · intro t; rw [Function.update_of_ne (by simp [nm, Nat.pair_eq_pair])]; simp [w, nm, Nat.unpair_pair]
  · rintro ⟨S, hS, hinj⟩
    let φ : Fml := ex 1 (ex 2 (.and (.mem 1 4) (.and (ex 7 (.and (.mem 7 6) (pairF 7 1 2 8 9)))
      (.and (.all 10 (iff' (.mem 10 2) (.eq 10 0)))
      (.all 3 (imp (ex 7 (.and (.mem 7 5) (pairF 7 1 3 8 9))) (.neg (.mem 0 3))))))))
    have hφ : Stratified φ := by
      refine ⟨fun n => [0,1,1,1,2,4,4,3,2,1,0].getD n 0, ?_⟩
      simp [φ, ex, pairF, iff', imp, or', Typed]
    let w : ℕ → M := fun n => if n = 4 then A else if n = 5 then J else S
    obtain ⟨D, hD⟩ := h.separation φ hφ w 0 A
    have hD' : ∀ x, E x D ↔ E x A ∧ ∃ y u, E y A ∧ Rel E S y u ∧ (∀ r, E r u ↔ r = x) ∧
        ∀ z, Rel E J y z → ¬ E x z := by
      intro x
      rw [hD]
      simp [φ, s_pair, Function.update_apply, w, OMA.S_mo_432492.Rel]
    obtain ⟨d, ⟨hd, hdD⟩, _⟩ := hsurj D (fun y hy => ((hD' y).1 hy).1)
    obtain ⟨x, u, hx, hu, hSu⟩ := hS d hd
    have nx : ¬ E x D := by
      intro hxD
      obtain ⟨_, y, u', hy, hSu', hu', hn⟩ := (hD' x).1 hxD
      have : u' = u := h.ext _ _ (fun r => (hu' r).trans (hu r).symm)
      subst this
      have := hinj y d u' hy hd hSu' hSu
      subst this
      exact hn D hdD hxD
    apply nx
    refine (hD' x).2 ⟨hx, d, u, hd, hSu, hu, fun z hz => ?_⟩
    rw [(hf d hd).unique hz hdD]
    exact nx

def mv : Fml → ℕ
  | .mem i j => i + j + 1
  | .eq i j => i + j + 1
  | .neg a => mv a
  | .and a b => mv a + mv b
  | .all i a => i + mv a + 1

lemma sat_agree (φ : Fml) : ∀ (v w : ℕ → M), (∀ n < mv φ, v n = w n) → (Sat E v φ ↔ Sat E w φ) := by
  induction φ with
  | mem i j => intro v w h; simp [h i (by simp only [mv]; omega), h j (by simp only [mv]; omega)]
  | eq i j => intro v w h; simp [h i (by simp only [mv]; omega), h j (by simp only [mv]; omega)]
  | neg a ih => intro v w h; exact not_congr (ih v w h)
  | and a b iha ihb =>
    intro v w h
    exact and_congr (iha v w (fun n hn => h n (by simp only [mv]; omega))) (ihb v w (fun n hn => h n (by simp only [mv]; omega)))
  | all i a ih =>
    intro v w h
    refine forall_congr' (fun x => ih _ _ (fun n hn => ?_))
    simp only [Function.update_apply]
    split
    · rfl
    · exact h n (by simp only [mv]; omega)

lemma typed_agree (φ : Fml) : ∀ (v w : ℕ → ℕ), (∀ n < mv φ, v n = w n) → Typed v φ → Typed w φ := by
  induction φ with
  | mem i j => intro v w h; simp [Typed, h i (by simp only [mv]; omega), h j (by simp only [mv]; omega)]
  | eq i j => intro v w h; simp [Typed, h i (by simp only [mv]; omega), h j (by simp only [mv]; omega)]
  | neg a ih => intro v w h; exact ih v w h
  | and a b iha ihb =>
    intro v w h t
    exact ⟨iha v w (fun n hn => h n (by simp only [mv]; omega)) t.1, ihb v w (fun n hn => h n (by simp only [mv]; omega)) t.2⟩
  | all i a ih =>
    intro v w h
    exact ih v w (fun n hn => h n (by simp only [mv]; omega))

lemma part2 (h : IsNF M E) : IsStrZ M E ∧ ∃ A J, IsBij E A J := by
  obtain ⟨m⟩ := h.nonempty
  have pairing : ∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b := by
    intro a b
    obtain ⟨c, hc⟩ := h.comprehension (or' (.eq 0 1) (.eq 0 2))
      ⟨fun _ => 0, by simp [or', Typed]⟩ (fun n => if n = 1 then a else b) 0
    exact ⟨c, fun x => by rw [hc]; simp [Function.update_apply]⟩
  refine ⟨⟨h.nonempty, h.ext, pairing, ?_, ?_, ?_⟩, ?_⟩
  · intro a
    obtain ⟨c, hc⟩ := h.comprehension (ex 1 (.and (.mem 1 2) (.mem 0 1)))
      ⟨fun n => n, by simp [ex, Typed]⟩ (fun _ => a) 0
    exact ⟨c, fun x => by rw [hc]; simp [Function.update_apply]⟩
  · intro a
    obtain ⟨c, hc⟩ := h.comprehension (.all 1 (imp (.mem 1 0) (.mem 1 2)))
      ⟨fun n => if n = 1 then 0 else 1, by simp [imp, Typed]⟩ (fun _ => a) 0
    exact ⟨c, fun x => by rw [hc]; simp [Function.update_apply]⟩
  · rintro φ ⟨σ, hσ⟩ v i a
    let k := mv φ + i + 1
    have hki : k ≠ i := by omega
    have hik : i ≠ k := hki.symm
    obtain ⟨b, hb⟩ := h.comprehension (.and (.mem i k) φ)
      ⟨Function.update σ k (σ i + 1), by
        refine ⟨show Function.update σ k (σ i + 1) k = Function.update σ k (σ i + 1) i + 1 by rw [Function.update_self, Function.update_of_ne hik], typed_agree φ σ _ (fun n hn => ?_) hσ⟩
        rw [Function.update_of_ne (by omega)]⟩ (Function.update v k a) i
    refine ⟨b, fun x => ?_⟩
    rw [hb]
    simp only [s_and, s_mem, Function.update_self, Function.update_of_ne hki]
    refine and_congr_right' (sat_agree φ _ _ (fun n hn => ?_))
    simp only [Function.update_apply]
    split
    · rfl
    · rw [if_neg (by omega)]
  · obtain ⟨V, hV⟩ := h.comprehension (.eq 0 0) ⟨fun _ => 0, rfl⟩ (fun _ => m) 0
    have hV' : ∀ x, E x V := fun x => (hV x).2 rfl
    obtain ⟨J, hJ⟩ := h.comprehension (ex 1 (pairF 0 1 1 2 3))
      ⟨fun n => [2,0,1,0].getD n 0, by simp [ex, pairF, iff', imp, or', Typed]⟩ (fun _ => m) 0
    have hJ' : ∀ p, E p J ↔ ∃ x, IsPair E p x x := by
      intro p
      rw [hJ]
      simp [s_pair, Function.update_apply]
    have rel : ∀ a b, Rel E J a b ↔ a = b := by
      intro a b
      constructor
      · rintro ⟨p, hp, hab⟩
        obtain ⟨x, hx⟩ := (hJ' p).1 hp
        obtain ⟨c, hc⟩ := pairing a b
        have := (hx c).1 ((hab c).2 (Or.inr hc))
        have key : ∀ r, E r c ↔ r = x := by
          rcases this with t | t
          · exact t
          · simpa only [or_self] using t
        have e1 := (key a).1 ((hc a).2 (Or.inl rfl))
        have e2 := (key b).1 ((hc b).2 (Or.inr rfl))
        rw [e1, e2]
      · rintro rfl
        obtain ⟨s, hs⟩ := pairing a a
        obtain ⟨p, hp⟩ := pairing s s
        simp only [or_self] at hs hp
        have ip : IsPair E p a a := by
          intro q
          rw [hp]
          simp only [or_self]
          constructor
          · rintro rfl; exact hs
          · intro t; exact h.ext _ _ (fun r => (t r).trans (hs r).symm)
        exact ⟨p, (hJ' p).2 ⟨a, ip⟩, ip⟩
    refine ⟨V, J, ?_, ?_, ?_⟩
    · intro x _
      exact ⟨x, (rel _ _).2 rfl, fun z hz => ((rel _ _).1 hz).symm⟩
    · intro x z _ _ y _; exact hV' y
    · intro z _
      exact ⟨z, ⟨hV' z, (rel _ _).2 rfl⟩, fun x hx => (rel _ _).1 hx.2⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_432492.main := by
  refine ⟨fun M E h A J hJ => OMA_H_S.part1 h A J hJ, ?_, ?_⟩
  · rintro ⟨M, E, h⟩
    exact ⟨M, E, OMA_H_S.part2 h⟩
  · rintro ⟨M, E, h, A, J, hJ⟩
    exact ⟨_, _, (OMA_H_S.part1 h A J hJ).1⟩
