import OMAStatements.S_orientable_five_cycle_double_cover_c2
import Mathlib

namespace OCD
open OMA.S_orientable_five_cycle_double_cover_c2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def dl (a v : V) : ℤ := if a = v then 1 else 0

/-- every even subgraph has a balanced orientation (by splicing two edges at a vertex) -/
lemma eul : ∀ (n : ℕ) (S : Finset E) (s t : E → V), S.card = n →
    (∀ v, Even (∑ e ∈ S, (dl (s e) v + dl (t e) v))) →
    ∃ ε : E → ℤ, (∀ e, ε e = 1 ∨ ε e = -1) ∧ ∀ v, ∑ e ∈ S, ε e * (dl (s e) v - dl (t e) v) = 0 := by
  intro n
  induction n with
  | zero =>
    intro S s t h _
    rw [Finset.card_eq_zero] at h; subst h
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun v => by simp⟩
  | succ n ih =>
    intro S s t hc hev
    by_cases hl : ∀ e ∈ S, s e = t e
    · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun v => Finset.sum_eq_zero fun e he => ?_⟩
      rw [hl e he]; ring
    push Not at hl
    obtain ⟨e, he, hne⟩ := hl
    have hex : ∃ e' ∈ S.erase e, ¬ Even (dl (s e') (t e) + dl (t e') (t e)) := by
      by_contra hcon
      push Not at hcon
      have h1 := hev (t e)
      rw [← Finset.add_sum_erase _ _ he] at h1
      have h2 : Even (∑ x ∈ S.erase e, (dl (s x) (t e) + dl (t x) (t e))) :=
        Finset.even_sum _ hcon
      have h3 := (Int.even_add.1 h1).2 h2
      simp [dl, hne] at h3
    obtain ⟨e', he', hodd⟩ := hex
    have hee : e' ≠ e := Finset.ne_of_mem_erase he'
    have heS : e' ∈ S := Finset.mem_of_mem_erase he'
    obtain ⟨w, σ, hσ, hw⟩ : ∃ (w : V) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
        ((σ = 1 ∧ s e' = t e ∧ t e' = w) ∨ (σ = -1 ∧ t e' = t e ∧ s e' = w)) := by
      by_cases h1 : s e' = t e
      · exact ⟨t e', 1, Or.inl rfl, Or.inl ⟨rfl, h1, rfl⟩⟩
      · by_cases h2 : t e' = t e
        · exact ⟨s e', -1, Or.inr rfl, Or.inr ⟨rfl, h2, rfl⟩⟩
        · exfalso; apply hodd; simp [dl, h1, h2]
    have heS' : e ∈ S.erase e' := Finset.mem_erase.2 ⟨hee.symm, he⟩
    have hT : ∀ x ∈ (S.erase e').erase e, Function.update t e w x = t x := fun x hx =>
      Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
    obtain ⟨ε, h1, h2⟩ := ih (S.erase e') s (Function.update t e w)
      (by rw [Finset.card_erase_of_mem heS, hc]; rfl) (by
        intro v
        have h := hev v
        rw [← Finset.add_sum_erase _ _ heS, ← Finset.add_sum_erase _ _ heS'] at h
        have hs : ∑ x ∈ (S.erase e').erase e, (dl (s x) v + dl (Function.update t e w x) v) =
            ∑ x ∈ (S.erase e').erase e, (dl (s x) v + dl (t x) v) :=
          Finset.sum_congr rfl (fun x hx => by rw [hT x hx])
        rw [← Finset.add_sum_erase _ _ heS', hs, Function.update_self]
        have key : dl (s e) v + dl w v = (dl (s e') v + dl (t e') v) + (dl (s e) v + dl (t e) v)
            - 2 * dl (t e) v := by
          rcases hw with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b] <;> ring
        rw [key]
        have : Even (2 * dl (t e) v) := even_two_mul _
        have h4 := h.sub this
        obtain ⟨q, hq⟩ := h4
        exact ⟨q, by linarith⟩)
    refine ⟨Function.update ε e' (σ * ε e), ?_, ?_⟩
    · intro x
      by_cases hx : x = e'
      · subst hx; rw [Function.update_self]
        rcases hσ with h | h <;> rcases h1 e with h' | h' <;> simp [h, h']
      · rw [Function.update_of_ne hx]; exact h1 x
    · intro v
      have h := h2 v
      have hs : ∑ x ∈ (S.erase e').erase e, ε x * (dl (s x) v - dl (Function.update t e w x) v) =
            ∑ x ∈ (S.erase e').erase e, ε x * (dl (s x) v - dl (t x) v) :=
          Finset.sum_congr rfl (fun x hx => by rw [hT x hx])
      have hs2 : ∑ x ∈ (S.erase e').erase e, Function.update ε e' (σ * ε e) x * (dl (s x) v - dl (t x) v) =
            ∑ x ∈ (S.erase e').erase e, ε x * (dl (s x) v - dl (t x) v) :=
          Finset.sum_congr rfl (fun x hx => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))])
      rw [← Finset.add_sum_erase _ _ heS', hs, Function.update_self] at h
      rw [← Finset.add_sum_erase _ _ heS, ← Finset.add_sum_erase _ _ heS',
        Function.update_self, Function.update_of_ne hee.symm, hs2]
      refine Eq.trans ?_ h
      rcases hw with ⟨r, a, b⟩ | ⟨r, a, b⟩ <;> rw [r, a, b] <;> ring

lemma deg_cast (s t : E → V) (S : Finset E) (v : V) :
    ((degree s t S v : ℕ) : ℤ) = ∑ e ∈ S, (dl (s e) v + dl (t e) v) := by
  unfold degree
  rw [Finset.sum_add_distrib, Nat.cast_add, Finset.card_filter, Finset.card_filter]
  push_cast; rfl

/-- a balanced orientation of an even subgraph as a flow with values in `{0, 1, -1}` -/
lemma orient (s t : E → V) (S : Finset E) (h : IsEven s t S) :
    ∃ x : E → ℤ, (∀ e ∈ S, x e = 1 ∨ x e = -1) ∧ (∀ e ∉ S, x e = 0) ∧
      ∀ v, ∑ e, x e * (dl (s e) v - dl (t e) v) = 0 := by
  obtain ⟨ε, h1, h2⟩ := eul S.card S s t rfl (fun v => by
    rw [← deg_cast]; exact_mod_cast h v)
  refine ⟨fun e => if e ∈ S then ε e else 0, fun e he => by simpa [he] using h1 e,
    fun e he => by simp [he], fun v => ?_⟩
  refine Eq.trans ?_ (h2 v)
  simp [ite_mul, Finset.sum_ite_mem]

/-- from five flows with root values to the cover -/
lemma build (s t : E → V) (c : Fin 5 → E → ℤ)
    (hv : ∀ i e, c i e = 0 ∨ c i e = 1 ∨ c i e = -1)
    (hf : ∀ i v, ∑ e, c i e * (dl (s e) v - dl (t e) v) = 0)
    (h2 : ∀ e, (Finset.univ.filter fun i => c i e ≠ 0).card = 2)
    (ho : ∀ e i j, i ≠ j → c i e ≠ 0 → c j e ≠ 0 → c i e = - c j e) :
    HasOrientableFiveCDC s t := by
  refine ⟨fun i => Finset.univ.filter fun e => c i e ≠ 0, fun i e => if c i e = 1 then s e else t e,
    fun i e => if c i e = 1 then t e else s e, ?_, ?_, ?_, ?_⟩
  · intro i e _
    by_cases h : c i e = 1 <;> simp [h]
  · intro i v
    zify
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Eq.trans ?_ (hf i v)
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases hv i e with h | h | h <;> simp [h, dl]
  · intro e
    refine Eq.trans ?_ (h2 e); congr 1; ext i; simp
  · intro e i j hij hi hj
    have hi' : c i e ≠ 0 := by simpa using hi
    have hj' : c j e ≠ 0 := by simpa using hj
    have := ho e i j hij hi' hj'
    rcases hv i e with h | h | h <;> rcases hv j e with h' | h' | h' <;>
      simp_all

/-- three even subgraphs covering every edge exactly twice -/
lemma three (s t : E → V) (X Y Z : Finset E) (hX : IsEven s t X) (hY : IsEven s t Y) (hZ : IsEven s t Z)
    (hc : ∀ e, (e ∈ X ∧ e ∈ Y ∧ e ∉ Z) ∨ (e ∈ X ∧ e ∉ Y ∧ e ∈ Z) ∨ (e ∉ X ∧ e ∈ Y ∧ e ∈ Z)) :
    HasOrientableFiveCDC s t := by
  obtain ⟨x, x1, x0, xf⟩ := orient s t X hX
  obtain ⟨y, y1, y0, yf⟩ := orient s t Y hY
  obtain ⟨z, z1, z0, zf⟩ := orient s t Z hZ
  let c : Fin 5 → E → ℤ := ![fun e => (x e + y e + z e) / 2, fun e => (x e - y e - z e) / 2,
    fun e => (-x e + y e - z e) / 2, fun e => (-x e - y e + z e) / 2, fun _ => 0]
  have val : ∀ e, ∃ a b : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      ((x e = a ∧ y e = b ∧ z e = 0) ∨ (x e = a ∧ y e = 0 ∧ z e = b) ∨ (x e = 0 ∧ y e = a ∧ z e = b)) := by
    intro e
    rcases hc e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨_, _, x1 e h1, y1 e h2, Or.inl ⟨rfl, rfl, z0 e h3⟩⟩
    · exact ⟨_, _, x1 e h1, z1 e h3, Or.inr (Or.inl ⟨rfl, y0 e h2, rfl⟩)⟩
    · exact ⟨_, _, y1 e h2, z1 e h3, Or.inr (Or.inr ⟨x0 e h1, rfl, rfl⟩)⟩
  have half : ∀ (g : E → ℤ) (α β γ : ℤ), (∀ e, 2 * g e = α * x e + β * y e + γ * z e) →
      ∀ v, ∑ e, g e * (dl (s e) v - dl (t e) v) = 0 := by
    intro g α β γ hg v
    have : 2 * ∑ e, g e * (dl (s e) v - dl (t e) v) = α * ∑ e, x e * (dl (s e) v - dl (t e) v) +
        β * ∑ e, y e * (dl (s e) v - dl (t e) v) + γ * ∑ e, z e * (dl (s e) v - dl (t e) v) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← mul_assoc, hg]; ring
    rw [xf, yf, zf] at this
    linarith
  have ev : ∀ e, 2 ∣ x e + y e + z e := by
    intro e
    obtain ⟨a, b, ha, hb, h⟩ := val e
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases h with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;>
      rw [h, h', h''] <;> decide
  have cases' : ∀ e, ∃ a b d : Fin 3, x e = (a : ℤ) - 1 ∧ y e = (b : ℤ) - 1 ∧ z e = (d : ℤ) - 1 ∧
      ((a ≠ 1 ∧ b ≠ 1 ∧ d = 1) ∨ (a ≠ 1 ∧ b = 1 ∧ d ≠ 1) ∨ (a = 1 ∧ b ≠ 1 ∧ d ≠ 1)) := by
    intro e
    obtain ⟨a, b, ha, hb, h⟩ := val e
    have f : ∀ q : ℤ, q = 1 ∨ q = -1 → ∃ r : Fin 3, q = (r : ℤ) - 1 ∧ r ≠ 1 := by
      rintro q (rfl | rfl)
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    obtain ⟨r, hr, hr'⟩ := f a ha
    obtain ⟨u, hu, hu'⟩ := f b hb
    have o : (0 : ℤ) = ((1 : Fin 3) : ℤ) - 1 := by decide
    rcases h with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · exact ⟨r, u, 1, h.trans hr, h'.trans hu, h''.trans o, Or.inl ⟨hr', hu', rfl⟩⟩
    · exact ⟨r, 1, u, h.trans hr, h'.trans o, h''.trans hu, Or.inr (Or.inl ⟨hr', rfl, hu'⟩)⟩
    · exact ⟨1, r, u, h.trans o, h'.trans hr, h''.trans hu, Or.inr (Or.inr ⟨rfl, hr', hu'⟩)⟩
  have ceq : ∀ e i, c i e = (![(x e + y e + z e) / 2, (x e - y e - z e) / 2, (-x e + y e - z e) / 2,
      (-x e - y e + z e) / 2, 0] : Fin 5 → ℤ) i := by
    intro e i; fin_cases i <;> rfl
  refine build s t c ?_ ?_ ?_ ?_
  · intro i e
    obtain ⟨a, b, d, h1, h2, h3, h⟩ := cases' e
    rw [ceq, h1, h2, h3]
    clear h1 h2 h3
    revert i a b d; decide
  · intro i
    fin_cases i
    · exact half _ 1 1 1 fun e => by have := ev e; show 2 * ((x e + y e + z e) / 2) = _; omega
    · exact half _ 1 (-1) (-1) fun e => by have := ev e; show 2 * ((x e - y e - z e) / 2) = _; omega
    · exact half _ (-1) 1 (-1) fun e => by have := ev e; show 2 * ((-x e + y e - z e) / 2) = _; omega
    · exact half _ (-1) (-1) 1 fun e => by have := ev e; show 2 * ((-x e - y e + z e) / 2) = _; omega
    · intro v; simp [c]
  · intro e
    obtain ⟨a, b, d, h1, h2, h3, h⟩ := cases' e
    simp only [ceq, h1, h2, h3]
    clear h1 h2 h3
    revert a b d; decide
  · intro e i j
    obtain ⟨a, b, d, h1, h2, h3, h⟩ := cases' e
    simp only [ceq, h1, h2, h3]
    clear h1 h2 h3
    revert i j a b d; decide

lemma even_iff (s t : E → V) (S : Finset E) :
    IsEven s t S ↔ ∀ v, Even (∑ e ∈ S, (dl (s e) v + dl (t e) v)) := by
  unfold IsEven
  refine forall_congr' fun v => ?_
  rw [← deg_cast]; exact (Int.even_coe_nat _).symm

lemma symm_even (s t : E → V) (A B : Finset E) (hA : IsEven s t A) (hB : IsEven s t B) :
    IsEven s t (symmDiff A B) := by
  rw [even_iff] at *
  intro v
  have h1 := Finset.sum_inter_add_sum_sdiff A B (fun e => dl (s e) v + dl (t e) v)
  have h2 := Finset.sum_inter_add_sum_sdiff B A (fun e => dl (s e) v + dl (t e) v)
  have h3 : ∑ e ∈ symmDiff A B, (dl (s e) v + dl (t e) v) =
      ∑ e ∈ A \ B, (dl (s e) v + dl (t e) v) + ∑ e ∈ B \ A, (dl (s e) v + dl (t e) v) := by
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro e he he'
      exact (Finset.mem_sdiff.1 he).2 (Finset.mem_sdiff.1 he').1)]
    rfl
  rw [Finset.inter_comm B A] at h2
  obtain ⟨a, ha⟩ := hA v
  obtain ⟨b, hb⟩ := hB v
  exact ⟨a + b - ∑ e ∈ A ∩ B, (dl (s e) v + dl (t e) v), by rw [h3]; linarith⟩

lemma two (s t : E → V) (A B : Finset E) (hA : IsEven s t A) (hB : IsEven s t B)
    (hc : A ∪ B = Finset.univ) : HasOrientableFiveCDC s t := by
  refine three s t A B (symmDiff A B) hA hB (symm_even s t A B hA hB) fun e => ?_
  have : e ∈ A ∪ B := by rw [hc]; exact Finset.mem_univ e
  rw [Finset.mem_union] at this
  rw [Finset.mem_symmDiff]
  tauto

lemma flow (s t : E → V) (h : HasOrientableFiveCDC s t) : HasNowhereZeroFlow s t 5 := by
  obtain ⟨C, tl, hd, h1, h2, h3, h4⟩ := h
  let c : Fin 5 → E → ℤ := fun i e => if e ∈ C i then (if tl i e = s e then 1 else -1) else 0
  have hcf : ∀ i v, ∑ e, (if s e = t e then 0 else c i e) * (dl (s e) v - dl (t e) v) = 0 := by
    intro i v
    have h := h2 i v
    zify at h
    rw [Finset.card_filter, Finset.card_filter] at h
    push_cast at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    refine Eq.trans ?_ h
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ C i)]
    rw [show (Finset.univ.filter fun e => e ∈ C i) = C i by ext; simp]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun e => e ∉ C i), add_zero]
    · refine Finset.sum_congr rfl fun e he => ?_
      by_cases hl : s e = t e
      · rcases h1 i e he with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [hl, a, b]
      · rcases h1 i e he with ⟨a, b⟩ | ⟨a, b⟩
        · simp [c, he, hl, a, b, dl]
        · simp [c, he, hl, a, b, dl, Ne.symm hl]
    · intro e he
      have : e ∉ C i := by simpa using he
      simp [c, this]
  refine ⟨fun e => if s e = t e then 1 else ∑ i : Fin 5, (i : ℤ) * c i e, fun e => ?_, fun v => ?_⟩
  · by_cases hl : s e = t e
    · simp [hl]
    · simp only [hl, if_false]
      obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 (h3 e)
      have mi : e ∈ C i := by
        have : i ∈ Finset.univ.filter (fun i => e ∈ C i) := by rw [hs]; simp
        simpa using this
      have mj : e ∈ C j := by
        have : j ∈ Finset.univ.filter (fun i => e ∈ C i) := by rw [hs]; simp
        simpa using this
      have hsum : ∑ k : Fin 5, (k : ℤ) * c k e = (i : ℤ) * c i e + (j : ℤ) * c j e := by
        rw [← Finset.sum_pair (f := fun k : Fin 5 => (k : ℤ) * c k e) hij]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        have : e ∉ C k := by
          intro hk'; apply hk; rw [← hs]; simpa using hk'
        simp [c, this]
      have hopp : (c i e = 1 ∧ c j e = -1) ∨ (c i e = -1 ∧ c j e = 1) := by
        have h5 := h4 e i j hij mi mj
        rcases h1 i e mi with ⟨a, b⟩ | ⟨a, b⟩
        · left
          have : tl j e = t e := by rw [← h5.2, b]
          simp [c, mi, mj, a, this, Ne.symm hl]
        · right
          have : tl j e = s e := by rw [← h5.2, b]
          simp [c, mi, mj, a, this, Ne.symm hl]
      rw [hsum]
      have : (i : ℤ) ≠ j := by
        intro h; exact hij (Fin.ext (by exact_mod_cast h))
      have hi := i.2
      have hj := j.2
      rcases hopp with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> refine ⟨by omega, ?_⟩ <;> rw [abs_lt] <;> push_cast <;>
        constructor <;> omega
  · have h6 : ∑ e, (if s e = t e then 1 else ∑ i : Fin 5, (i : ℤ) * c i e) * (dl (s e) v - dl (t e) v) = 0 := by
      have : ∀ e, (if s e = t e then 1 else ∑ i : Fin 5, (i : ℤ) * c i e) * (dl (s e) v - dl (t e) v) =
          ∑ i : Fin 5, (i : ℤ) * ((if s e = t e then 0 else c i e) * (dl (s e) v - dl (t e) v)) := by
        intro e
        by_cases hl : s e = t e
        · simp [hl]
        · simp only [hl, if_false, Finset.sum_mul, mul_assoc]
      simp only [this]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hcf, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ h6
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold dl
    by_cases h : s e = v <;> by_cases h' : t e = v <;> simp [h, h']

lemma colour (s t : E → V) (col : E → Fin 3)
    (h : ∀ v c, degree s t (Finset.univ.filter fun e => col e = c) v = 1) : HasOrientableFiveCDC s t := by
  have key : ∀ a b : Fin 3, a ≠ b → IsEven s t (Finset.univ.filter fun e => col e = a ∨ col e = b) := by
    intro a b hab v
    have : degree s t (Finset.univ.filter fun e => col e = a ∨ col e = b) v =
        degree s t (Finset.univ.filter fun e => col e = a) v +
        degree s t (Finset.univ.filter fun e => col e = b) v := by
      zify
      rw [deg_cast, deg_cast, deg_cast, Finset.filter_or, Finset.sum_union]
      rw [Finset.disjoint_left]; intro e he he'
      apply hab; rw [← (Finset.mem_filter.1 he).2, ← (Finset.mem_filter.1 he').2]
    rw [this, h, h]; decide
  refine two s t _ _ (key 0 1 (by decide)) (key 1 2 (by decide)) ?_
  ext e
  have : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  have := this (col e)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  tauto

end OCD

theorem OMA.solution : type_of% @OMA.S_orientable_five_cycle_double_cover_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V E _ _ _ _ s t ⟨A, B, hA, hB, hc⟩
    exact OCD.two s t A B hA hB hc
  · intro V E _ _ _ _ s t ⟨col, h⟩
    exact OCD.colour s t col h
  · intro V E _ _ _ _ s t h
    exact OCD.flow s t h
