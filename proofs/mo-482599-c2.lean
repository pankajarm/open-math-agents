import OMAStatements.S_mo_482599_c2
import Mathlib

open OMA.S_mo_482599_c2

namespace FanoFree

variable {X : Type}

/-- Two lines sharing two points are equal. -/
def Uniq (𝓛 : Set (Set X)) : Prop :=
  ∀ l ∈ 𝓛, ∀ m ∈ 𝓛, ∀ x y, x ≠ y → x ∈ l → y ∈ l → x ∈ m → y ∈ m → l = m

/-- The facts about a subplane of order `n` used below, in terms of the lines of the whole plane. -/
structure Sub (𝓛 : Set (Set X)) (B : Set X) (n : ℕ) : Prop where
  ln : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ l ∈ 𝓛, x ∈ l ∧ y ∈ l
  card : ∀ l ∈ 𝓛, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ∈ l → y ∈ l → (l ∩ B).encard = n + 1
  pt : ∀ l ∈ 𝓛, ∀ m ∈ 𝓛, l ≠ m → ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ∈ l → y ∈ l →
    ∀ x' ∈ B, ∀ y' ∈ B, x' ≠ y' → x' ∈ m → y' ∈ m → ∃ z ∈ B, z ∈ l ∧ z ∈ m

lemma uniq {𝓛 : Set (Set X)} (h : IsProjPlane Set.univ 𝓛) : Uniq 𝓛 := by
  intro l hl m hm x y hxy h1 h2 h3 h4
  exact (h.2.2.1 x trivial y trivial hxy).unique ⟨hl, h1, h2⟩ ⟨hm, h3, h4⟩

lemma two_le {S : Set X} {x y : X} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) : 2 ≤ S.encard := by
  rw [← Set.encard_pair hxy]
  exact Set.encard_le_encard (by rintro z (rfl | rfl) <;> assumption)

lemma sub {𝓛 : Set (Set X)} (h : IsProjPlane Set.univ 𝓛) {B : Set X} {n : ℕ} (hB : IsSubplane 𝓛 B n) : Sub 𝓛 B n := by
  have ind : ∀ l ∈ 𝓛, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ∈ l → y ∈ l → l ∩ B ∈ inducedLines 𝓛 B :=
    fun l hl x hx y hy hxy h1 h2 => ⟨l, hl, two_le hxy ⟨hx, h1⟩ ⟨hy, h2⟩, rfl⟩
  refine ⟨fun x _ y _ hxy => ?_, fun l hl x hx y hy hxy h1 h2 => hB.2 _ (ind l hl x hx y hy hxy h1 h2), ?_⟩
  · obtain ⟨l, hl, -⟩ := h.2.2.1 x trivial y trivial hxy
    exact ⟨l, hl.1, hl.2⟩
  · intro l hl m hm hlm x hx y hy hxy h1 h2 x' hx' y' hy' hxy' h3 h4
    have hne : l ∩ B ≠ m ∩ B := fun he => hlm <| uniq h l hl m hm x y hxy h1 h2
      ((he ▸ (⟨h1, hx⟩ : x ∈ l ∩ B) : x ∈ m ∩ B)).1 ((he ▸ (⟨h2, hy⟩ : y ∈ l ∩ B) : y ∈ m ∩ B)).1
    obtain ⟨z, hz, -⟩ := hB.1.2.2.2.1 _ (ind l hl x hx y hy hxy h1 h2) _ (ind m hm x' hx' y' hy' hxy' h3 h4) hne
    exact ⟨z, hz.1.2, hz.1.1, hz.2.1⟩

lemma ex_out {S : Set X} (T : Finset X) {n : ℕ} (hS : S.encard = n) (hT : T.card < n) : ∃ x ∈ S, x ∉ T := by
  have : (T : Set X).encard < S.encard := by
    rw [hS, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hT
  by_contra hcon
  push Not at hcon
  exact this.not_ge (Set.encard_le_encard (fun x hx => by simpa using hcon x hx))

lemma le_card {S : Set X} (T : Finset X) {n : ℕ} (hS : S.encard = n) (hT : ∀ x ∈ T, x ∈ S) : T.card ≤ n := by
  have : (T : Set X).encard ≤ S.encard := Set.encard_le_encard (by intro x hx; exact hT x (by simpa using hx))
  rw [hS, Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

/-- A Fano configuration: a quadrangle `a b c d` with collinear diagonal points `e f g`. -/
structure Fano (𝓛 : Set (Set X)) (a b c d e f g : X) (ab cd ac bd ad bc m : Set X) : Prop where
  L1 : ab ∈ 𝓛
  L2 : cd ∈ 𝓛
  L3 : ac ∈ 𝓛
  L4 : bd ∈ 𝓛
  L5 : ad ∈ 𝓛
  L6 : bc ∈ 𝓛
  L7 : m ∈ 𝓛
  i1 : a ∈ ab ∧ b ∈ ab ∧ e ∈ ab
  i2 : c ∈ cd ∧ d ∈ cd ∧ e ∈ cd
  i3 : a ∈ ac ∧ c ∈ ac ∧ f ∈ ac
  i4 : b ∈ bd ∧ d ∈ bd ∧ f ∈ bd
  i5 : a ∈ ad ∧ d ∈ ad ∧ g ∈ ad
  i6 : b ∈ bc ∧ c ∈ bc ∧ g ∈ bc
  i7 : e ∈ m ∧ f ∈ m ∧ g ∈ m
  ne : [a, b, c, d, e, f, g].Nodup
  nl : [ab, cd, ac, bd, ad, bc, m].Nodup

/-- If `P` is off the line `l` through `u` and `v`, then no line contains `P, u, v`. -/
lemma nocol {𝓛 : Set (Set X)} (hu : Uniq 𝓛) {l k : Set X} (hl : l ∈ 𝓛) (hk : k ∈ 𝓛) {u v P : X} (huv : u ≠ v)
    (h1 : u ∈ l ∧ v ∈ l) (hP : P ∉ l) (h2 : P ∈ k) (h3 : u ∈ k) (h4 : v ∈ k) : False :=
  hP (hu k hk l hl u v huv h3 h4 h1.1 h1.2 ▸ h2)

/-- Two different lines meet in at most one point. -/
lemma meet {𝓛 : Set (Set X)} (hu : Uniq 𝓛) {l k : Set X} (hl : l ∈ 𝓛) (hk : k ∈ 𝓛) (hlk : l ≠ k) {u v : X}
    (h1 : u ∈ l) (h2 : u ∈ k) (h3 : v ∈ l) (h4 : v ∈ k) : u = v := by
  by_contra h; exact hlk (hu l hl k hk u v h h1 h3 h2 h4)

section
variable {𝓛 : Set (Set X)} {a b c d e f g : X} {ab cd ac bd ad bc m : Set X}

lemma diag_mem (hu : Uniq 𝓛) (F : Fano 𝓛 a b c d e f g ab cd ac bd ad bc m) {B : Set X} {n : ℕ} (S : Sub 𝓛 B n)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) : e ∈ B ∧ f ∈ B ∧ g ∈ B := by
  have ne := F.ne
  have nl := F.nl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ne nl
  obtain ⟨z, hz, h1, h2⟩ := S.pt ab F.L1 cd F.L2 nl.1.1 a ha b hb ne.1.1 F.i1.1 F.i1.2.1 c hc d hd ne.2.2.1.1 F.i2.1 F.i2.2.1
  obtain ⟨z', hz', h1', h2'⟩ := S.pt ac F.L3 bd F.L4 nl.2.2.1.1 a ha c hc ne.1.2.1 F.i3.1 F.i3.2.1 b hb d hd ne.2.1.2.1 F.i4.1 F.i4.2.1
  obtain ⟨z'', hz'', h1'', h2''⟩ := S.pt ad F.L5 bc F.L6 nl.2.2.2.2.1.1 a ha d hd ne.1.2.2.1 F.i5.1 F.i5.2.1 b hb c hc ne.2.1.1 F.i6.1 F.i6.2.1
  rw [meet hu F.L1 F.L2 nl.1.1 F.i1.2.2 F.i2.2.2 h1 h2, meet hu F.L3 F.L4 nl.2.2.1.1 F.i3.2.2 F.i4.2.2 h1' h2',
    meet hu F.L5 F.L6 nl.2.2.2.2.1.1 F.i5.2.2 F.i6.2.2 h1'' h2'']
  exact ⟨hz, hz', hz''⟩

lemma no3 (hu : Uniq 𝓛) (F : Fano 𝓛 a b c d e f g ab cd ac bd ad bc m) {B : Set X} (S : Sub 𝓛 B 3)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) : False := by
  classical
  obtain ⟨he, hf, hg⟩ := diag_mem hu F S ha hb hc hd
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, i1, i2, i3, i4, i5, i6, i7, ne, nl⟩ := F
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ne nl
  obtain ⟨⟨nab, nac, nad, nae, naf, nag⟩, ⟨nbc, nbd, nbe, nbf, nbg⟩, ⟨ncd, nce, ncf, ncg⟩, ⟨nde, ndf, ndg⟩, ⟨nef, neg⟩, nfg, -⟩ := ne
  obtain ⟨⟨m12, m13, m14, m15, m16, m17⟩, ⟨m23, m24, m25, m26, m27⟩, ⟨m34, m35, m36, m37⟩, ⟨m45, m46, m47⟩, ⟨m56, m57⟩, m67, -⟩ := nl
  obtain ⟨x, ⟨hxm, hxB⟩, hx⟩ := ex_out {e, f, g} (S.card m L7 e he f hf (by first | assumption | exact Ne.symm (by assumption)) i7.1 i7.2.1)
    (lt_of_le_of_lt Finset.card_le_three (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have x1 : x ∉ ab := fun h => hx.1 (meet hu L7 L1 (by first | assumption | exact Ne.symm (by assumption)) hxm h i7.1 i1.2.2)
  have x2 : x ∉ cd := fun h => hx.1 (meet hu L7 L2 (by first | assumption | exact Ne.symm (by assumption)) hxm h i7.1 i2.2.2)
  have x3 : x ∉ ac := fun h => hx.2.1 (meet hu L7 L3 (by first | assumption | exact Ne.symm (by assumption)) hxm h i7.2.1 i3.2.2)
  have x4 : x ∉ bd := fun h => hx.2.1 (meet hu L7 L4 (by first | assumption | exact Ne.symm (by assumption)) hxm h i7.2.1 i4.2.2)
  have x5 : x ∉ ad := fun h => hx.2.2 (meet hu L7 L5 (by first | assumption | exact Ne.symm (by assumption)) hxm h i7.2.2 i5.2.2)
  have x6 : x ∉ bc := fun h => hx.2.2 (meet hu L7 L6 (by first | assumption | exact Ne.symm (by assumption)) hxm h i7.2.2 i6.2.2)
  have cm : c ∉ m := fun h => by
    have := meet hu L7 L2 (by first | assumption | exact Ne.symm (by assumption)) h i2.1 i7.1 i2.2.2; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have dm : d ∉ m := fun h => by
    have := meet hu L7 L2 (by first | assumption | exact Ne.symm (by assumption)) h i2.2.1 i7.1 i2.2.2; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have xc : x ≠ c := fun h => cm (h ▸ hxm)
  have xd : x ≠ d := fun h => dm (h ▸ hxm)
  obtain ⟨k, hk, k1, k2⟩ := S.ln x hxB c hc xc
  obtain ⟨k', hk', k1', k2'⟩ := S.ln x hxB d hd xd
  obtain ⟨y, hy, y1, y2⟩ := S.pt ab L1 k hk (fun h => x1 (h ▸ k1)) a ha b hb nab i1.1 i1.2.1 x hxB c hc xc k1 k2
  obtain ⟨y', hy', y1', y2'⟩ := S.pt ab L1 k' hk' (fun h => x1 (h ▸ k1')) a ha b hb nab i1.1 i1.2.1 x hxB d hd xd k1' k2'
  have n1 : a ≠ y := fun h => nocol hu L3 hk (by first | assumption | exact Ne.symm (by assumption)) ⟨i3.1, i3.2.1⟩ x3 k1 (h ▸ y2) k2
  have n2 : b ≠ y := fun h => nocol hu L6 hk (by first | assumption | exact Ne.symm (by assumption)) ⟨i6.1, i6.2.1⟩ x6 k1 (h ▸ y2) k2
  have n3 : e ≠ y := fun h => nocol hu L2 hk (by first | assumption | exact Ne.symm (by assumption)) ⟨i2.2.2, i2.1⟩ x2 k1 (h ▸ y2) k2
  have n1' : a ≠ y' := fun h => nocol hu L5 hk' (by first | assumption | exact Ne.symm (by assumption)) ⟨i5.1, i5.2.1⟩ x5 k1' (h ▸ y2') k2'
  have n2' : b ≠ y' := fun h => nocol hu L4 hk' (by first | assumption | exact Ne.symm (by assumption)) ⟨i4.1, i4.2.1⟩ x4 k1' (h ▸ y2') k2'
  have n3' : e ≠ y' := fun h => nocol hu L2 hk' (by first | assumption | exact Ne.symm (by assumption)) ⟨i2.2.2, i2.2.1⟩ x2 k1' (h ▸ y2') k2'
  have n4 : y ≠ y' := by
    rintro rfl
    have : k = k' := hu k hk k' hk' x y (fun h => x1 (h ▸ y1)) k1 y2 k1' y2'
    subst this
    exact nocol hu L2 hk (by first | assumption | exact Ne.symm (by assumption)) ⟨i2.1, i2.2.1⟩ x2 k1 k2 k2'
  have h6 := le_card [a, b, e, y, y'].toFinset (S.card ab L1 a ha b hb nab i1.1 i1.2.1) (by
    intro z hz
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [⟨i1.1, ha⟩, ⟨i1.2.1, hb⟩, ⟨i1.2.2, he⟩, ⟨y1, hy⟩, ⟨y1', hy'⟩])
  rw [List.toFinset_card_of_nodup] at h6
  · simp at h6
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨nab, nae, n1, n1'⟩, ⟨nbe, n2, n2'⟩, ⟨n3, n3'⟩, n4⟩

lemma no5 (hu : Uniq 𝓛) (F : Fano 𝓛 a b c d e f g ab cd ac bd ad bc m) {B : Set X} (S : Sub 𝓛 B 5)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) : False := by
  classical
  obtain ⟨he, hf, hg⟩ := diag_mem hu F S ha hb hc hd
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, i1, i2, i3, i4, i5, i6, i7, ne, nl⟩ := F
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ne nl
  obtain ⟨⟨nab, nac, nad, nae, naf, nag⟩, ⟨nbc, nbd, nbe, nbf, nbg⟩, ⟨ncd, nce, ncf, ncg⟩, ⟨nde, ndf, ndg⟩, ⟨nef, neg⟩, nfg, -⟩ := ne
  obtain ⟨⟨m12, m13, m14, m15, m16, m17⟩, ⟨m23, m24, m25, m26, m27⟩, ⟨m34, m35, m36, m37⟩, ⟨m45, m46, m47⟩, ⟨m56, m57⟩, m67, -⟩ := nl
  obtain ⟨y, ⟨hyl, hyB⟩, hy⟩ := ex_out {a, c, f} (S.card ac L3 a ha c hc (by first | assumption | exact Ne.symm (by assumption)) i3.1 i3.2.1)
    (lt_of_le_of_lt Finset.card_le_three (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have e3 : e ∉ ac := fun h => by
    have := meet hu L1 L3 (by first | assumption | exact Ne.symm (by assumption)) i1.1 i3.1 i1.2.2 h; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have ey : e ≠ y := fun h => e3 (h ▸ hyl)
  obtain ⟨k, hk, k1, k2⟩ := S.ln e he y hyB ey
  have y1 : y ∉ ab := fun h => hy.1 (meet hu L3 L1 (by first | assumption | exact Ne.symm (by assumption)) hyl h i3.1 i1.1)
  have y2 : y ∉ cd := fun h => hy.2.1 (meet hu L3 L2 (by first | assumption | exact Ne.symm (by assumption)) hyl h i3.2.1 i2.1)
  have y7 : y ∉ m := fun h => hy.2.2 (meet hu L3 L7 (by first | assumption | exact Ne.symm (by assumption)) hyl h i3.2.2 i7.2.1)
  have e4 : e ∉ bd := fun h => by
    have := meet hu L1 L4 (by first | assumption | exact Ne.symm (by assumption)) i1.2.1 i4.1 i1.2.2 h; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have e5 : e ∉ ad := fun h => by
    have := meet hu L1 L5 (by first | assumption | exact Ne.symm (by assumption)) i1.1 i5.1 i1.2.2 h; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have e6 : e ∉ bc := fun h => by
    have := meet hu L1 L6 (by first | assumption | exact Ne.symm (by assumption)) i1.2.1 i6.1 i1.2.2 h; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have k4 : k ≠ bd := fun h => e4 (h ▸ k1)
  have k5 : k ≠ ad := fun h => e5 (h ▸ k1)
  have k6 : k ≠ bc := fun h => e6 (h ▸ k1)
  obtain ⟨z1, -, z1k, z1l⟩ := S.pt k hk bd L4 k4 e he y hyB ey k1 k2 b hb d hd (by first | assumption | exact Ne.symm (by assumption)) i4.1 i4.2.1
  obtain ⟨z2, -, z2k, z2l⟩ := S.pt k hk ad L5 k5 e he y hyB ey k1 k2 a ha d hd (by first | assumption | exact Ne.symm (by assumption)) i5.1 i5.2.1
  obtain ⟨z3, -, z3k, z3l⟩ := S.pt k hk bc L6 k6 e he y hyB ey k1 k2 b hb c hc (by first | assumption | exact Ne.symm (by assumption)) i6.1 i6.2.1
  obtain ⟨P, ⟨hPk, hPB⟩, hP⟩ := ex_out {e, y, z1, z2, z3} (S.card k hk e he y hyB ey k1 k2)
    (lt_of_le_of_lt Finset.card_le_five (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hP
  have p1 : P ∉ ab := fun h => hP.1 (meet hu hk L1 (fun h => y1 (h ▸ k2)) hPk h k1 i1.2.2)
  have p2 : P ∉ cd := fun h => hP.1 (meet hu hk L2 (fun h => y2 (h ▸ k2)) hPk h k1 i2.2.2)
  have p7 : P ∉ m := fun h => hP.1 (meet hu hk L7 (fun h => y7 (h ▸ k2)) hPk h k1 i7.1)
  have p3 : P ∉ ac := fun h => hP.2.1 (meet hu hk L3 (fun h => e3 (h ▸ k1)) hPk h k2 hyl)
  have p4 : P ∉ bd := fun h => hP.2.2.1 (meet hu hk L4 k4 hPk h z1k z1l)
  have p5 : P ∉ ad := fun h => hP.2.2.2.1 (meet hu hk L5 k5 hPk h z2k z2l)
  have p6 : P ∉ bc := fun h => hP.2.2.2.2 (meet hu hk L6 k6 hPk h z3k z3l)
  have Pb : P ≠ b := fun h => p1 (h ▸ i1.2.1)
  have Pd : P ≠ d := fun h => p2 (h ▸ i2.2.1)
  have Pg : P ≠ g := fun h => p7 (h ▸ i7.2.2)
  have off : ∀ w, w ∈ ac → P ≠ w := fun w hw h => p3 (h ▸ hw)
  obtain ⟨lb, hlb, b1, b2⟩ := S.ln P hPB b hb Pb
  obtain ⟨ld, hld, d1, d2⟩ := S.ln P hPB d hd Pd
  obtain ⟨lg, hlg, g1, g2⟩ := S.ln P hPB g hg Pg
  have acn : a ≠ c := by assumption
  obtain ⟨wb, wbB, wb1, wb2⟩ := S.pt ac L3 lb hlb (fun h => p3 (h ▸ b1)) a ha c hc acn i3.1 i3.2.1 P hPB b hb Pb b1 b2
  obtain ⟨wd, wdB, wd1, wd2⟩ := S.pt ac L3 ld hld (fun h => p3 (h ▸ d1)) a ha c hc acn i3.1 i3.2.1 P hPB d hd Pd d1 d2
  obtain ⟨wg, wgB, wg1, wg2⟩ := S.pt ac L3 lg hlg (fun h => p3 (h ▸ g1)) a ha c hc acn i3.1 i3.2.1 P hPB g hg Pg g1 g2
  -- the lines through `P` and the seven points are different
  have join : ∀ {l l' : Set X} {w : X}, l ∈ 𝓛 → l' ∈ 𝓛 → w ∈ ac → P ∈ l → P ∈ l' → w ∈ l → w ∈ l' → l = l' :=
    fun h h' hw h1 h2 h3 h4 => hu _ h _ h' P _ (off _ hw) h1 h3 h2 h4
  have q1 : a ≠ wb := fun h => nocol hu L1 hlb (by first | assumption | exact Ne.symm (by assumption)) ⟨i1.1, i1.2.1⟩ p1 b1 (h ▸ wb2) b2
  have q2 : c ≠ wb := fun h => nocol hu L6 hlb (by first | assumption | exact Ne.symm (by assumption)) ⟨i6.2.1, i6.1⟩ p6 b1 (h ▸ wb2) b2
  have q3 : f ≠ wb := fun h => nocol hu L4 hlb (by first | assumption | exact Ne.symm (by assumption)) ⟨i4.2.2, i4.1⟩ p4 b1 (h ▸ wb2) b2
  have q4 : y ≠ wb := by
    rintro rfl
    have := join hlb hk hyl b1 hPk wb2 k2; subst this
    exact nocol hu L1 hk (by first | assumption | exact Ne.symm (by assumption)) ⟨i1.2.1, i1.2.2⟩ p1 hPk b2 k1
  have r1 : a ≠ wd := fun h => nocol hu L5 hld (by first | assumption | exact Ne.symm (by assumption)) ⟨i5.1, i5.2.1⟩ p5 d1 (h ▸ wd2) d2
  have r2 : c ≠ wd := fun h => nocol hu L2 hld (by first | assumption | exact Ne.symm (by assumption)) ⟨i2.1, i2.2.1⟩ p2 d1 (h ▸ wd2) d2
  have r3 : f ≠ wd := fun h => nocol hu L4 hld (by first | assumption | exact Ne.symm (by assumption)) ⟨i4.2.2, i4.2.1⟩ p4 d1 (h ▸ wd2) d2
  have r4 : y ≠ wd := by
    rintro rfl
    have := join hld hk hyl d1 hPk wd2 k2; subst this
    exact nocol hu L2 hk (by first | assumption | exact Ne.symm (by assumption)) ⟨i2.2.1, i2.2.2⟩ p2 hPk d2 k1
  have s1 : a ≠ wg := fun h => nocol hu L5 hlg (by first | assumption | exact Ne.symm (by assumption)) ⟨i5.1, i5.2.2⟩ p5 g1 (h ▸ wg2) g2
  have s2 : c ≠ wg := fun h => nocol hu L6 hlg (by first | assumption | exact Ne.symm (by assumption)) ⟨i6.2.1, i6.2.2⟩ p6 g1 (h ▸ wg2) g2
  have s3 : f ≠ wg := fun h => nocol hu L7 hlg (by first | assumption | exact Ne.symm (by assumption)) ⟨i7.2.1, i7.2.2⟩ p7 g1 (h ▸ wg2) g2
  have s4 : y ≠ wg := by
    rintro rfl
    have := join hlg hk hyl g1 hPk wg2 k2; subst this
    exact nocol hu L7 hk (by first | assumption | exact Ne.symm (by assumption)) ⟨i7.2.2, i7.1⟩ p7 hPk g2 k1
  have t1 : wb ≠ wd := by
    rintro rfl
    have := join hlb hld wb1 b1 d1 wb2 wd2; subst this
    exact nocol hu L4 hlb (by first | assumption | exact Ne.symm (by assumption)) ⟨i4.1, i4.2.1⟩ p4 b1 b2 d2
  have t2 : wb ≠ wg := by
    rintro rfl
    have := join hlb hlg wb1 b1 g1 wb2 wg2; subst this
    exact nocol hu L6 hlb (by first | assumption | exact Ne.symm (by assumption)) ⟨i6.1, i6.2.2⟩ p6 b1 b2 g2
  have t3 : wd ≠ wg := by
    rintro rfl
    have := join hld hlg wd1 d1 g1 wd2 wg2; subst this
    exact nocol hu L5 hld (by first | assumption | exact Ne.symm (by assumption)) ⟨i5.2.1, i5.2.2⟩ p5 d1 d2 g2
  have h6 := le_card [a, c, f, y, wb, wd, wg].toFinset (S.card ac L3 a ha c hc acn i3.1 i3.2.1) (by
    intro z hz
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨i3.1, ha⟩, ⟨i3.2.1, hc⟩, ⟨i3.2.2, hf⟩, ⟨hyl, hyB⟩, ⟨wb1, wbB⟩, ⟨wd1, wdB⟩, ⟨wg1, wgB⟩])
  rw [List.toFinset_card_of_nodup] at h6
  · simp at h6
  · have h1 : a ≠ f := by assumption
    have h2 : c ≠ f := by assumption
    have h3 := Ne.symm hy.1
    have h4 := Ne.symm hy.2.1
    have h5 := Ne.symm hy.2.2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨acn, h1, h3, q1, r1, s1⟩, ⟨h2, h4, q2, r2, s2⟩, ⟨h5, q3, r3, s3⟩, ⟨q4, r4, s4⟩, ⟨t1, t2⟩, t3⟩

end

/-- A subplane of order 2 contains a Fano configuration. -/
lemma exists_fano {𝓛 : Set (Set X)} (h : IsProjPlane Set.univ 𝓛) {B : Set X} (hB : IsSubplane 𝓛 B 2) :
    ∃ a b c d e f g ab cd ac bd ad bc m, Fano 𝓛 a b c d e f g ab cd ac bd ad bc m := by
  classical
  have hu := uniq h
  have S := sub h hB
  obtain ⟨_, l, hl, hl2, rfl⟩ := hB.1.1
  have hl3 : (l ∩ B).encard = 3 := by
    have := hB.2 _ ⟨l, hl, hl2, rfl⟩; norm_num at this; exact this
  obtain ⟨a, b, e, hab, hae, hbe, hs⟩ := Set.encard_eq_three.1 hl3
  have ha : a ∈ l ∩ B := by rw [hs]; simp
  have hb : b ∈ l ∩ B := by rw [hs]; simp
  have he : e ∈ l ∩ B := by rw [hs]; simp
  have hnB : ∃ c ∈ B, c ∉ l := by
    by_contra hcon
    push Not at hcon
    exact hB.1.2.2.2.2.2 ⟨l, hl, hl2, (Set.inter_eq_right.2 hcon).symm⟩
  obtain ⟨c, hc, hcl⟩ := hnB
  have ce : c ≠ e := fun h => hcl (h ▸ he.1)
  have ca : a ≠ c := fun h => hcl (h ▸ ha.1)
  have cb : b ≠ c := fun h => hcl (h ▸ hb.1)
  obtain ⟨cd, L2, c1, c2⟩ := S.ln c hc e he.2 ce
  obtain ⟨d, ⟨d1, hd⟩, hd'⟩ := ex_out {c, e} (S.card cd L2 c hc e he.2 ce c1 c2)
    (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
  have ne1 : l ≠ cd := fun h => hcl (h ▸ c1)
  have dl : d ∉ l := fun h => hd'.2 (meet hu hl L2 ne1 h d1 he.1 c2)
  have da : a ≠ d := fun h => dl (h ▸ ha.1)
  have db : b ≠ d := fun h => dl (h ▸ hb.1)
  have acd : a ∉ cd := fun h => hae (meet hu hl L2 ne1 ha.1 h he.1 c2)
  have bcd : b ∉ cd := fun h => hbe (meet hu hl L2 ne1 hb.1 h he.1 c2)
  obtain ⟨ac, L3, ac1, ac2⟩ := S.ln a ha.2 c hc ca
  obtain ⟨bd, L4, bd1, bd2⟩ := S.ln b hb.2 d hd db
  obtain ⟨ad, L5, ad1, ad2⟩ := S.ln a ha.2 d hd da
  obtain ⟨bc, L6, bc1, bc2⟩ := S.ln b hb.2 c hc cb
  have b3 : b ∉ ac := fun h => nocol hu hl L3 hab ⟨ha.1, hb.1⟩ hcl ac2 ac1 h
  have d3 : d ∉ ac := fun h => nocol hu L2 L3 (Ne.symm hd'.1) ⟨c1, d1⟩ acd ac1 ac2 h
  have e3 : e ∉ ac := fun h => nocol hu hl L3 hae ⟨ha.1, he.1⟩ hcl ac2 ac1 h
  have a4 : a ∉ bd := fun h => nocol hu hl L4 hab ⟨ha.1, hb.1⟩ dl bd2 h bd1
  have c4 : c ∉ bd := fun h => nocol hu L2 L4 (Ne.symm hd'.1) ⟨c1, d1⟩ bcd bd1 h bd2
  have e4 : e ∉ bd := fun h => nocol hu hl L4 hbe ⟨hb.1, he.1⟩ dl bd2 bd1 h
  have b5 : b ∉ ad := fun h => nocol hu hl L5 hab ⟨ha.1, hb.1⟩ dl ad2 ad1 h
  have c5 : c ∉ ad := fun h => nocol hu L2 L5 (Ne.symm hd'.1) ⟨c1, d1⟩ acd ad1 h ad2
  have e5 : e ∉ ad := fun h => nocol hu hl L5 hae ⟨ha.1, he.1⟩ dl ad2 ad1 h
  have a6 : a ∉ bc := fun h => nocol hu hl L6 hab ⟨ha.1, hb.1⟩ hcl bc2 h bc1
  have d6 : d ∉ bc := fun h => nocol hu L2 L6 (Ne.symm hd'.1) ⟨c1, d1⟩ bcd bc1 bc2 h
  have e6 : e ∉ bc := fun h => nocol hu hl L6 hbe ⟨hb.1, he.1⟩ hcl bc2 bc1 h
  obtain ⟨f, hf, f1, f2⟩ := S.pt ac L3 bd L4 (fun h => b3 (h ▸ bd1)) a ha.2 c hc ca ac1 ac2 b hb.2 d hd db bd1 bd2
  obtain ⟨g, hg, g1, g2⟩ := S.pt ad L5 bc L6 (fun h => b5 (h ▸ bc1)) a ha.2 d hd da ad1 ad2 b hb.2 c hc cb bc1 bc2
  have af : a ≠ f := fun h => a4 (h ▸ f2)
  have bf : b ≠ f := fun h => b3 (h ▸ f1)
  have cf : c ≠ f := fun h => c4 (h ▸ f2)
  have df : d ≠ f := fun h => d3 (h ▸ f1)
  have ef : e ≠ f := fun h => e3 (h ▸ f1)
  have ag : a ≠ g := fun h => a6 (h ▸ g2)
  have bg : b ≠ g := fun h => b5 (h ▸ g1)
  have cg : c ≠ g := fun h => c5 (h ▸ g1)
  have dg : d ≠ g := fun h => d6 (h ▸ g2)
  have eg : e ≠ g := fun h => e5 (h ▸ g1)
  have fg : f ≠ g := by
    rintro rfl
    exact af (meet hu L3 L5 (fun h => c5 (h ▸ ac2)) ac1 ad1 f1 g1)
  obtain ⟨m, L7, m1, m2⟩ := S.ln e he.2 f hf ef
  have fl : f ∉ l := fun h => nocol hu hl L3 af ⟨ha.1, h⟩ hcl ac2 ac1 f1
  have f2' : f ∉ cd := fun h => nocol hu L2 L3 cf ⟨c1, h⟩ acd ac1 ac2 f1
  obtain ⟨z, hz, z1, z2⟩ := S.pt m L7 bc L6 (fun h => e6 (h ▸ m1)) e he.2 f hf ef m1 m2 b hb.2 c hc cb bc1 bc2
  have zb : z ≠ b := by
    rintro rfl
    exact nocol hu hl L7 hbe ⟨hb.1, he.1⟩ fl m2 z1 m1
  have zc : z ≠ c := by
    rintro rfl
    exact nocol hu L2 L7 ce ⟨c1, c2⟩ f2' m2 z1 m1
  have zg : z = g := by
    by_contra hzg
    have h6 := le_card [b, c, g, z].toFinset (S.card bc L6 b hb.2 c hc cb bc1 bc2) (by
      intro w hw
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [⟨bc1, hb.2⟩, ⟨bc2, hc⟩, ⟨g2, hg⟩, ⟨z2, hz⟩])
    rw [List.toFinset_card_of_nodup] at h6
    · simp at h6
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
        and_true]
      exact ⟨⟨cb, bg, Ne.symm zb⟩, ⟨cg, Ne.symm zc⟩, Ne.symm hzg⟩
  subst zg
  refine ⟨a, b, c, d, e, f, z, l, cd, ac, bd, ad, bc, m, hl, L2, L3, L4, L5, L6, L7, ⟨ha.1, hb.1, he.1⟩, ⟨c1, d1, c2⟩,
    ⟨ac1, ac2, f1⟩, ⟨bd1, bd2, f2⟩, ⟨ad1, ad2, g1⟩, ⟨bc1, bc2, g2⟩, ⟨m1, m2, z1⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hab, ca, da, hae, af, ag⟩, ⟨cb, db, hbe, bf, bg⟩, ⟨Ne.symm hd'.1, ce, cf, cg⟩, ⟨hd'.2, df, dg⟩, ⟨ef, eg⟩, fg⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    have key : ∀ {s t : Set X} {u : X}, u ∈ s → u ∉ t → s ≠ t := fun h1 h2 h => h2 (h ▸ h1)
    refine ⟨⟨ne1, key hb.1 b3, key ha.1 a4, key hb.1 b5, key ha.1 a6, (key m2 fl).symm⟩, ⟨key d1 d3, key c1 c4, key c1 c5,
      key d1 d6, (key m2 f2').symm⟩, ⟨key ac1 a4, key ac2 c5, key ac1 a6, (key m1 e3).symm⟩, ⟨key bd1 b5, key bd2 d6,
      (key m1 e4).symm⟩, ⟨key ad1 a6, (key m1 e5).symm⟩, (key m1 e6).symm⟩

lemma pair_le (u v : X) (S : Set X) (h : S ⊆ {u, v}) : S.encard ≤ 2 := by
  classical
  have h1 : ({u, v} : Set X).encard ≤ ({v} : Set X).encard + 1 := Set.encard_insert_le _ _
  rw [Set.encard_singleton] at h1
  exact (Set.encard_le_encard h).trans (h1.trans (by norm_num))

lemma quad_count {a b c d : X} (l : Set X) (no : ¬ (a ∈ l ∧ b ∈ l ∧ c ∈ l) ∧ ¬ (a ∈ l ∧ b ∈ l ∧ d ∈ l) ∧
    ¬ (a ∈ l ∧ c ∈ l ∧ d ∈ l) ∧ ¬ (b ∈ l ∧ c ∈ l ∧ d ∈ l)) : (l ∩ {a, b, c, d}).encard ≤ 2 := by
  have hs : ∀ u v : X, (a ∈ l → a = u ∨ a = v) → (b ∈ l → b = u ∨ b = v) → (c ∈ l → c = u ∨ c = v) →
      (d ∈ l → d = u ∨ d = v) → (l ∩ {a, b, c, d}).encard ≤ 2 := by
    intro u v h1 h2 h3 h4
    refine pair_le u v _ ?_
    rintro z ⟨hz, rfl | rfl | rfl | rfl⟩
    exacts [h1 hz, h2 hz, h3 hz, h4 hz]
  by_cases ha : a ∈ l
  · by_cases hb : b ∈ l
    · exact hs a b (by simp) (by simp) (fun h => absurd ⟨ha, hb, h⟩ no.1) (fun h => absurd ⟨ha, hb, h⟩ no.2.1)
    · by_cases hc : c ∈ l
      · exact hs a c (by simp) (fun h => absurd h hb) (by simp) (fun h => absurd ⟨ha, hc, h⟩ no.2.2.1)
      · exact hs a d (by simp) (fun h => absurd h hb) (fun h => absurd h hc) (by simp)
  · by_cases hb : b ∈ l
    · by_cases hc : c ∈ l
      · exact hs b c (fun h => absurd h ha) (by simp) (by simp) (fun h => absurd ⟨hb, hc, h⟩ no.2.2.2)
      · exact hs b d (fun h => absurd h ha) (by simp) (fun h => absurd h hc) (by simp)
    · exact hs c d (fun h => absurd h ha) (fun h => absurd h hb) (by simp) (by simp)

lemma quad {𝓛 : Set (Set X)} (hu : Uniq 𝓛) {a b c d e f g : X} {ab cd ac bd ad bc m : Set X}
    (F : Fano 𝓛 a b c d e f g ab cd ac bd ad bc m) : IsQuadrangle 𝓛 {a, b, c, d} := by
  classical
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, i1, i2, i3, i4, i5, i6, i7, ne, nl⟩ := F
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ne nl
  obtain ⟨⟨nab, nac, nad, nae, naf, nag⟩, ⟨nbc, nbd, nbe, nbf, nbg⟩, ⟨ncd, nce, ncf, ncg⟩, ⟨nde, ndf, ndg⟩, ⟨nef, neg⟩, nfg, -⟩ := ne
  obtain ⟨⟨m12, m13, m14, m15, m16, m17⟩, ⟨m23, m24, m25, m26, m27⟩, ⟨m34, m35, m36, m37⟩, ⟨m45, m46, m47⟩, ⟨m56, m57⟩, m67, -⟩ := nl
  have c1 : c ∉ ab := fun h => by have := meet hu L1 L2 (by first | assumption | exact Ne.symm (by assumption)) h i2.1 i1.2.2 i2.2.2; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have d1 : d ∉ ab := fun h => by have := meet hu L1 L2 (by first | assumption | exact Ne.symm (by assumption)) h i2.2.1 i1.2.2 i2.2.2; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have a2 : a ∉ cd := fun h => by have := meet hu L1 L2 (by first | assumption | exact Ne.symm (by assumption)) i1.1 h i1.2.2 i2.2.2; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  have b2 : b ∉ cd := fun h => by have := meet hu L1 L2 (by first | assumption | exact Ne.symm (by assumption)) i1.2.1 h i1.2.2 i2.2.2; first | exact absurd this (by assumption) | exact absurd this.symm (by assumption)
  refine ⟨?_, fun l hl => ?_⟩
  · have : ({a, b, c, d} : Set X) = (([a, b, c, d].toFinset : Finset X) : Set X) := by ext; simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup]
    · rfl
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
        and_true]
      exact ⟨⟨nab, nac, nad⟩, ⟨nbc, nbd⟩, ncd⟩
  · by_contra hcon
    push Not at hcon
    have no : ¬ (a ∈ l ∧ b ∈ l ∧ c ∈ l) ∧ ¬ (a ∈ l ∧ b ∈ l ∧ d ∈ l) ∧ ¬ (a ∈ l ∧ c ∈ l ∧ d ∈ l) ∧ ¬ (b ∈ l ∧ c ∈ l ∧ d ∈ l) :=
      ⟨fun h => nocol hu L1 hl (by first | assumption | exact Ne.symm (by assumption)) ⟨i1.1, i1.2.1⟩ c1 h.2.2 h.1 h.2.1,
       fun h => nocol hu L1 hl (by first | assumption | exact Ne.symm (by assumption)) ⟨i1.1, i1.2.1⟩ d1 h.2.2 h.1 h.2.1,
       fun h => nocol hu L2 hl (by first | assumption | exact Ne.symm (by assumption)) ⟨i2.1, i2.2.1⟩ a2 h.1 h.2.1 h.2.2,
       fun h => nocol hu L2 hl (by first | assumption | exact Ne.symm (by assumption)) ⟨i2.1, i2.2.1⟩ b2 h.1 h.2.1 h.2.2⟩
    exact hcon.not_ge (quad_count l no)

lemma nosub (𝓛 : Set (Set X)) (p : ℕ) (h : IsProjPlane Set.univ 𝓛) (hp : p = 3 ∨ p = 5) (hc : HasCharacteristic 𝓛 p) :
    ¬ ∃ B, IsSubplane 𝓛 B 2 := by
  rintro ⟨B, hB⟩
  obtain ⟨a, b, c, d, e, f, g, ab, cd, ac, bd, ad, bc, m, F⟩ := exists_fano h hB
  have hu := uniq h
  obtain ⟨B', hQ, hB'⟩ := hc _ (quad hu F)
  have S := sub h hB'
  rcases hp with rfl | rfl
  · exact no3 hu F S (hQ (by simp)) (hQ (by simp)) (hQ (by simp)) (hQ (by simp))
  · exact no5 hu F S (hQ (by simp)) (hQ (by simp)) (hQ (by simp)) (hQ (by simp))

end FanoFree

theorem OMA.solution : type_of% @OMA.S_mo_482599_c2.main := by
  refine ⟨fun X 𝓛 p h hp hc => FanoFree.nosub 𝓛 p h hp hc, fun HN X _ 𝓛 p h hp hc => ?_⟩
  by_contra hD
  exact FanoFree.nosub 𝓛 p h hp hc (HN X 𝓛 h hD)
