import OMAStatements.S_arxiv_2206_02940
import Mathlib


namespace OMA.W6

inductive Vt where
  | x (s : ℕ) | p (s : ℕ) | q (s : ℕ) | f (j : ℕ) | c (j : ℕ) | b (k : ℕ)

def enc (K h : ℕ) : Vt → ℕ
  | .x s => s
  | .p s => K + s
  | .q s => 2 * K + 1 + s
  | .f j => 3 * K + 2 + j
  | .c j => 3 * K + 3 + 2 * h + j
  | .b k => 3 * K + 3 + 4 * h + k

def valid (K h M : ℕ) : Vt → Prop
  | .x s => s < K
  | .p s => s ≤ K
  | .q s => s ≤ K
  | .f j => j ≤ 2 * h
  | .c j => j < 2 * h
  | .b k => k < M

def inF3 (h M : ℕ) : Vt → Vt → Vt → Prop
  | .x s, .x s', .p t => s' = s + 1 ∧ t = s + 1
  | .x s, .x s', .q t => s' = s + 1 ∧ t = s + 1
  | .x s, .p t, .q t' => t' = t ∧ (t = s ∨ t = s + 1)
  | .x s, .p t, .f j => (t = s ∧ j = 0) ∨ (t = s + 1 ∧ j = 2 * h)
  | .x s, .q t, .f j => (t = s ∧ j = 0) ∨ (t = s + 1 ∧ j = 2 * h)
  | .x s, .q t, .b k => (t = s ∧ k = 0) ∨ (t = s + 1 ∧ k = M - 1)
  | .x _, .f j, .c j' => j = j' ∨ j = j' + 1
  | .x _, .f _, .b _ => True
  | .x _, .c j, .b k => (j % 2 = 0 ∧ k = M - 1) ∨ (j % 2 = 1 ∧ k = 0)
  | .x _, .b k, .b k' => k' = k + 1
  | .p s, .q t, .f j => t = s ∧ (j = 0 ∨ j = 2 * h)
  | .q _, .f j, .b k => (j = 0 ∧ k = 0) ∨ (j = 2 * h ∧ k = M - 1)
  | .f j, .c j', .b k => (j = j' ∨ j = j' + 1) ∧ ((j' % 2 = 0 ∧ k = M - 1) ∨ (j' % 2 = 1 ∧ k = 0))
  | .f _, .b k, .b k' => k' = k + 1
  | _, _, _ => False

def rk3 (h M : ℕ) : Vt → Vt → Vt → ℕ
  | .x s, .p t, .q _ => if t = s then s * ((2 * h + 1) * (M + 1) + 3)
      else s * ((2 * h + 1) * (M + 1) + 3) + (2 * h + 1) * (M + 1) + 2
  | .x s, .q t, .f _ => if t = s then s * ((2 * h + 1) * (M + 1) + 3) + 1
      else s * ((2 * h + 1) * (M + 1) + 3) + (2 * h + 1) * (M + 1) + 1
  | .x s, .f j, .b k => s * ((2 * h + 1) * (M + 1) + 3) + 2 + j * (M + 1) +
      (if j % 2 = 0 then k else M - 1 - k)
  | .x s, .c j, .b _ => s * ((2 * h + 1) * (M + 1) + 3) + 2 + j * (M + 1) + M
  | _, _, _ => 0

theorem core1 (K h M : ℕ) (hh : 1 ≤ h) (hM : 2 ≤ M) (v1 v2 v3 v4 : Vt)
    (hv1 : valid K h M v1) (hv2 : valid K h M v2) (hv3 : valid K h M v3) (hv4 : valid K h M v4)
    (h12 : enc K h v1 < enc K h v2) (h23 : enc K h v2 < enc K h v3) (h34 : enc K h v3 < enc K h v4)
    (ha : inF3 h M v1 v2 v3) (hb : inF3 h M v1 v2 v4) (hc : inF3 h M v1 v3 v4) :
    inF3 h M v2 v3 v4 ∧ (rk3 h M v2 v3 v4 ≤ rk3 h M v1 v2 v3 + 1 ∨
      rk3 h M v2 v3 v4 ≤ rk3 h M v1 v2 v4 + 1 ∨ rk3 h M v2 v3 v4 ≤ rk3 h M v1 v3 v4 + 1) := by
  rcases v1 with s1|s1|s1|s1|s1|s1 <;> rcases v2 with s2|s2|s2|s2|s2|s2 <;>
    simp only [enc] at h12 <;> (try omega) <;>
    rcases v3 with s3|s3|s3|s3|s3|s3 <;> simp only [enc] at h23 <;> (try omega) <;>
    rcases v4 with s4|s4|s4|s4|s4|s4 <;> simp only [enc] at h34 <;> (try omega) <;>
    simp only [inF3, rk3, valid] at * <;>
    (try casesm* _ ∨ _, _ ∧ _) <;> (try subst_vars) <;> (try split_ifs) <;> (try ring_nf) <;> (try simp only [true_and, and_true, true_or, or_true, and_self]) <;> omega

theorem core2 (K h M : ℕ) (hh : 1 ≤ h) (hM : 2 ≤ M) (v1 v2 v3 v4 : Vt)
    (hv1 : valid K h M v1) (hv2 : valid K h M v2) (hv3 : valid K h M v3) (hv4 : valid K h M v4)
    (h12 : enc K h v1 < enc K h v2) (h23 : enc K h v2 < enc K h v3) (h34 : enc K h v3 < enc K h v4)
    (ha : inF3 h M v1 v2 v3) (hb : inF3 h M v1 v2 v4) (hc : inF3 h M v2 v3 v4) :
    inF3 h M v1 v3 v4 ∧ (rk3 h M v1 v3 v4 ≤ rk3 h M v1 v2 v3 + 1 ∨
      rk3 h M v1 v3 v4 ≤ rk3 h M v1 v2 v4 + 1 ∨ rk3 h M v1 v3 v4 ≤ rk3 h M v2 v3 v4 + 1) := by
  rcases v1 with s1|s1|s1|s1|s1|s1 <;> rcases v2 with s2|s2|s2|s2|s2|s2 <;>
    simp only [enc] at h12 <;> (try omega) <;>
    rcases v3 with s3|s3|s3|s3|s3|s3 <;> simp only [enc] at h23 <;> (try omega) <;>
    rcases v4 with s4|s4|s4|s4|s4|s4 <;> simp only [enc] at h34 <;> (try omega) <;>
    simp only [inF3, rk3, valid] at * <;>
    (try casesm* _ ∨ _, _ ∧ _) <;> (try subst_vars) <;> (try split_ifs) <;> (try ring_nf) <;> (try simp only [true_and, and_true, true_or, or_true, and_self]) <;> omega

theorem core3 (K h M : ℕ) (hh : 1 ≤ h) (hM : 2 ≤ M) (v1 v2 v3 v4 : Vt)
    (hv1 : valid K h M v1) (hv2 : valid K h M v2) (hv3 : valid K h M v3) (hv4 : valid K h M v4)
    (h12 : enc K h v1 < enc K h v2) (h23 : enc K h v2 < enc K h v3) (h34 : enc K h v3 < enc K h v4)
    (ha : inF3 h M v1 v2 v3) (hb : inF3 h M v1 v3 v4) (hc : inF3 h M v2 v3 v4) :
    inF3 h M v1 v2 v4 ∧ (rk3 h M v1 v2 v4 ≤ rk3 h M v1 v2 v3 + 1 ∨
      rk3 h M v1 v2 v4 ≤ rk3 h M v1 v3 v4 + 1 ∨ rk3 h M v1 v2 v4 ≤ rk3 h M v2 v3 v4 + 1) := by
  rcases v1 with s1|s1|s1|s1|s1|s1 <;> rcases v2 with s2|s2|s2|s2|s2|s2 <;>
    simp only [enc] at h12 <;> (try omega) <;>
    rcases v3 with s3|s3|s3|s3|s3|s3 <;> simp only [enc] at h23 <;> (try omega) <;>
    rcases v4 with s4|s4|s4|s4|s4|s4 <;> simp only [enc] at h34 <;> (try omega) <;>
    simp only [inF3, rk3, valid] at * <;>
    (try casesm* _ ∨ _, _ ∧ _) <;> (try subst_vars) <;> (try split_ifs) <;> (try ring_nf) <;> (try simp only [true_and, and_true, true_or, or_true, and_self]) <;> omega

theorem core4 (K h M : ℕ) (hh : 1 ≤ h) (hM : 2 ≤ M) (v1 v2 v3 v4 : Vt)
    (hv1 : valid K h M v1) (hv2 : valid K h M v2) (hv3 : valid K h M v3) (hv4 : valid K h M v4)
    (h12 : enc K h v1 < enc K h v2) (h23 : enc K h v2 < enc K h v3) (h34 : enc K h v3 < enc K h v4)
    (ha : inF3 h M v1 v2 v4) (hb : inF3 h M v1 v3 v4) (hc : inF3 h M v2 v3 v4) :
    inF3 h M v1 v2 v3 ∧ (rk3 h M v1 v2 v3 ≤ rk3 h M v1 v2 v4 + 1 ∨
      rk3 h M v1 v2 v3 ≤ rk3 h M v1 v3 v4 + 1 ∨ rk3 h M v1 v2 v3 ≤ rk3 h M v2 v3 v4 + 1) := by
  rcases v1 with s1|s1|s1|s1|s1|s1 <;> rcases v2 with s2|s2|s2|s2|s2|s2 <;>
    simp only [enc] at h12 <;> (try omega) <;>
    rcases v3 with s3|s3|s3|s3|s3|s3 <;> simp only [enc] at h23 <;> (try omega) <;>
    rcases v4 with s4|s4|s4|s4|s4|s4 <;> simp only [enc] at h34 <;> (try omega) <;>
    simp only [inF3, rk3, valid] at * <;>
    (try casesm* _ ∨ _, _ ∧ _) <;> (try subst_vars) <;> (try split_ifs) <;> (try ring_nf) <;> (try simp only [true_and, and_true, true_or, or_true, and_self]) <;> omega

def dec (K h : ℕ) (v : ℕ) : Vt :=
  if v < K then .x v
  else if v < 2 * K + 1 then .p (v - K)
  else if v < 3 * K + 2 then .q (v - (2 * K + 1))
  else if v < 3 * K + 3 + 2 * h then .f (v - (3 * K + 2))
  else if v < 3 * K + 3 + 4 * h then .c (v - (3 * K + 3 + 2 * h))
  else .b (v - (3 * K + 3 + 4 * h))

theorem dec_enc (K h M : ℕ) (v : Vt) (hv : valid K h M v) : dec K h (enc K h v) = v := by
  rcases v with s|s|s|s|s|s <;> simp only [valid, enc] at * <;> unfold dec <;> split_ifs <;>
    first | rfl | omega | (congr 1; omega)

abbrev nn (K h M : ℕ) : ℕ := 3 * K + 3 + 4 * h + M

theorem valid_dec (K h M v : ℕ) (hv : v < nn K h M) :
    valid K h M (dec K h v) ∧ enc K h (dec K h v) = v := by
  unfold nn at hv
  unfold dec
  split_ifs <;> refine ⟨?_, ?_⟩ <;> simp only [valid, enc] <;> omega

theorem enc_lt (K h M : ℕ) (v : Vt) (hv : valid K h M v) : enc K h v < nn K h M := by
  cases v <;> simp only [enc, valid, nn] at * <;> omega

def inFN (K h M : ℕ) {n : ℕ} (a b c : Fin n) : Prop :=
  inF3 h M (dec K h a.val) (dec K h b.val) (dec K h c.val)

def rkN (K h M : ℕ) {n : ℕ} (a b c : Fin n) : ℕ :=
  rk3 h M (dec K h a.val) (dec K h b.val) (dec K h c.val)

open Classical in
noncomputable def U (K h M t : ℕ) : Finset (Finset (Fin (nn K h M))) :=
  Finset.univ.filter (fun e => ∃ a b c : Fin (nn K h M), a < b ∧ b < c ∧ e = {a, b, c} ∧
    inFN K h M a b c ∧ rkN K h M a b c ≤ t)

theorem sorted_unique {n : ℕ} (a b c a' b' c' : Fin n) (h1 : a < b) (h2 : b < c)
    (h1' : a' < b') (h2' : b' < c')
    (he : ({a, b, c} : Finset (Fin n)) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have ha : a ∈ ({a', b', c'} : Finset (Fin n)) := by rw [← he]; simp
  have hb : b ∈ ({a', b', c'} : Finset (Fin n)) := by rw [← he]; simp
  have hc : c ∈ ({a', b', c'} : Finset (Fin n)) := by rw [← he]; simp
  have ha' : a' ∈ ({a, b, c} : Finset (Fin n)) := by rw [he]; simp
  have hb' : b' ∈ ({a, b, c} : Finset (Fin n)) := by rw [he]; simp
  have hc' : c' ∈ ({a, b, c} : Finset (Fin n)) := by rw [he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha hb hc ha' hb' hc'
  simp only [Fin.ext_iff]
  rw [Fin.lt_def] at h1 h2 h1' h2'
  omega

theorem sort4 {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 4) :
    ∃ w x y z : Fin n, w < x ∧ x < y ∧ y < z ∧ S = {w, x, y, z} := by
  refine ⟨S.orderEmbOfFin hS 0, S.orderEmbOfFin hS 1, S.orderEmbOfFin hS 2, S.orderEmbOfFin hS 3,
    (S.orderEmbOfFin hS).strictMono (by decide), (S.orderEmbOfFin hS).strictMono (by decide),
    (S.orderEmbOfFin hS).strictMono (by decide), ?_⟩
  ext v
  constructor
  · intro hv
    have : v ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hv
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S hS _

theorem face_erase {α : Type*} [DecidableEq α] (S e : Finset α) (hS : S.card = 4)
    (he : e.card = 3) (hsub : e ⊆ S) : ∃ d ∈ S, e = S.erase d := by
  have h1 : (S \ e).card = 1 := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
  have hdS : d ∈ S \ e := by rw [hd]; simp
  rw [Finset.mem_sdiff] at hdS
  refine ⟨d, hdS.1, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    rw [Finset.mem_erase]
    exact ⟨fun h => hdS.2 (h ▸ hv), hsub hv⟩
  · rw [Finset.card_erase_of_mem hdS.1]; omega

theorem erase4 {n : ℕ} (w x y z : Fin n) (h1 : w < x) (h2 : x < y) (h3 : y < z) :
    ({w, x, y, z} : Finset (Fin n)).erase w = {x, y, z} ∧
    ({w, x, y, z} : Finset (Fin n)).erase x = {w, y, z} ∧
    ({w, x, y, z} : Finset (Fin n)).erase y = {w, x, z} ∧
    ({w, x, y, z} : Finset (Fin n)).erase z = {w, x, y} := by
  rw [Fin.lt_def] at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;>
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, ne_eq, Fin.ext_iff] <;>
    constructor <;> intro hv <;> omega

theorem card3 {n : ℕ} (a b c : Fin n) (h1 : a < b) (h2 : b < c) :
    ({a, b, c} : Finset (Fin n)).card = 3 :=
  Finset.card_eq_three.mpr ⟨a, b, c, ne_of_lt h1, ne_of_lt (h1.trans h2), ne_of_lt h2, rfl⟩

theorem card4 {n : ℕ} (w x y z : Fin n) (h1 : w < x) (h2 : x < y) (h3 : y < z) :
    ({w, x, y, z} : Finset (Fin n)).card = 4 := by
  rw [Finset.card_insert_of_notMem, card3 x y z h2 h3]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rw [Fin.lt_def] at h1 h2 h3
  omega

theorem memU (K h M t : ℕ) (a b c : Fin (nn K h M)) (h1 : a < b) (h2 : b < c) :
    ({a, b, c} : Finset _) ∈ U K h M t ↔ inFN K h M a b c ∧ rkN K h M a b c ≤ t := by
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a', b', c', h1', h2', he, hi, hr⟩
    obtain ⟨rfl, rfl, rfl⟩ := sorted_unique a b c a' b' c' h1 h2 h1' h2' he
    exact ⟨hi, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨a, b, c, h1, h2, rfl, hi, hr⟩

theorem decFacts (K h M : ℕ) (w x : Fin (nn K h M)) (h1 : w < x) :
    valid K h M (dec K h w.val) ∧ enc K h (dec K h w.val) < enc K h (dec K h x.val) := by
  have hw := valid_dec K h M w.val w.isLt
  have hx := valid_dec K h M x.val x.isLt
  refine ⟨hw.1, ?_⟩
  rw [hw.2, hx.2]
  exact h1

theorem localStep (K h M : ℕ) (hh : 1 ≤ h) (hM : 2 ≤ M) (t : ℕ) (S e : Finset (Fin (nn K h M)))
    (hS : S.card = 4) (he : e.card = 3) (hsub : e ⊆ S)
    (hf : ∀ f ∈ S.powerset, f.card = 3 → f ≠ e → f ∈ U K h M t) : e ∈ U K h M (t + 1) := by
  obtain ⟨w, x, y, z, h1, h2, h3, rfl⟩ := sort4 S hS
  obtain ⟨d, hd, rfl⟩ := face_erase _ e hS he hsub
  have mem : ∀ a b c : Fin (nn K h M), a < b → b < c →
      a ∈ ({w, x, y, z} : Finset _) → b ∈ ({w, x, y, z} : Finset _) →
      c ∈ ({w, x, y, z} : Finset _) →
      d ∈ ({a, b, c} : Finset _) → inFN K h M a b c ∧ rkN K h M a b c ≤ t := by
    intro a b c hab hbc ha hb hc hda
    have hmem := hf {a, b, c} (by
        rw [Finset.mem_powerset]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption)
      (card3 a b c hab hbc) (by intro heq; rw [heq] at hda; exact Finset.notMem_erase _ _ hda)
    exact (memU K h M t a b c hab hbc).mp hmem
  obtain ⟨e1, e2, e3, e4⟩ := erase4 w x y z h1 h2 h3
  have hw := decFacts K h M w x h1
  have hx := decFacts K h M x y h2
  have hy := decFacts K h M y z h3
  have hz := (valid_dec K h M z.val z.isLt).1
  have h13 := h1.trans h2
  have h24 := h2.trans h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd | hd | hd | hd
  · rw [hd, e1, memU K h M _ x y z h2 h3]
    have A := mem w x y h1 h2 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have B := mem w x z h1 h24 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have C := mem w y z h13 h3 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have := core1 K h M hh hM _ _ _ _ hw.1 hx.1 hy.1 hz hw.2 hx.2 hy.2 A.1 B.1 C.1
    refine ⟨this.1, ?_⟩
    unfold rkN at *
    omega
  · rw [hd, e2, memU K h M _ w y z h13 h3]
    have A := mem w x y h1 h2 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have B := mem w x z h1 h24 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have C := mem x y z h2 h3 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have := core2 K h M hh hM _ _ _ _ hw.1 hx.1 hy.1 hz hw.2 hx.2 hy.2 A.1 B.1 C.1
    refine ⟨this.1, ?_⟩
    unfold rkN at *
    omega
  · rw [hd, e3, memU K h M _ w x z h1 h24]
    have A := mem w x y h1 h2 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have B := mem w y z h13 h3 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have C := mem x y z h2 h3 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have := core3 K h M hh hM _ _ _ _ hw.1 hx.1 hy.1 hz hw.2 hx.2 hy.2 A.1 B.1 C.1
    refine ⟨this.1, ?_⟩
    unfold rkN at *
    omega
  · rw [hd, e4, memU K h M _ w x y h1 h2]
    have A := mem w x z h1 h24 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have B := mem w y z h13 h3 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have C := mem x y z h2 h3 (by simp) (by simp) (by simp) (by rw [hd]; simp)
    have := core4 K h M hh hM _ _ _ _ hw.1 hx.1 hy.1 hz hw.2 hx.2 hy.2 A.1 B.1 C.1
    refine ⟨this.1, ?_⟩
    unfold rkN at *
    omega

theorem U_mono (K h M : ℕ) {t t' : ℕ} (htt : t ≤ t') : U K h M t ⊆ U K h M t' := by
  intro e he
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := he
  exact ⟨a, b, c, h1, h2, h3, h4, le_trans h5 htt⟩

theorem upper (K h M : ℕ) (hh : 1 ≤ h) (hM : 2 ≤ M) (t : ℕ) :
    S_arxiv_2206_02940.step^[t] (U K h M 0) ⊆ U K h M t := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    intro e he
    unfold S_arxiv_2206_02940.step at he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · exact U_mono K h M (Nat.le_succ t) (ih he)
    · rw [Finset.mem_filter] at he
      obtain ⟨_, hc, S, hS, hsub, hf⟩ := he
      exact localStep K h M hh hM t S e hS hc hsub (fun f hf1 hf2 hf3 => ih (hf f hf1 hf2 hf3))

theorem iter_sub {n : ℕ} (X : Finset (Finset (Fin n))) : X ⊆ S_arxiv_2206_02940.step X :=
  Finset.subset_union_left

theorem iter_mono {n : ℕ} (X : Finset (Finset (Fin n))) (a d : ℕ) :
    S_arxiv_2206_02940.step^[a] X ⊆ S_arxiv_2206_02940.step^[a + d] X := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (iter_sub _)

theorem iter_le {n : ℕ} (X : Finset (Finset (Fin n))) {a b : ℕ} (hab : a ≤ b) :
    S_arxiv_2206_02940.step^[a] X ⊆ S_arxiv_2206_02940.step^[b] X := by
  have := iter_mono X a (b - a)
  rwa [Nat.add_sub_cancel' hab] at this

theorem stab {n : ℕ} (X : Finset (Finset (Fin n))) :
    ∃ t, S_arxiv_2206_02940.step^[t + 1] X = S_arxiv_2206_02940.step^[t] X := by
  by_contra hne
  simp only [not_exists] at hne
  have key : ∀ t, t ≤ (S_arxiv_2206_02940.step^[t] X).card := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hs : S_arxiv_2206_02940.step^[t] X ⊂ S_arxiv_2206_02940.step^[t + 1] X := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨iter_mono X t 1, fun h => hne t h.symm⟩
      have := Finset.card_lt_card hs
      omega
  have h1 := key (Fintype.card (Finset (Fin n)) + 1)
  have h2 := Finset.card_le_univ (S_arxiv_2206_02940.step^[Fintype.card (Finset (Fin n)) + 1] X)
  omega

theorem all_le_runTime {n : ℕ} (X : Finset (Finset (Fin n))) (N : ℕ) :
    S_arxiv_2206_02940.step^[N] X ⊆
      S_arxiv_2206_02940.step^[S_arxiv_2206_02940.runTime X] X := by
  have hr : S_arxiv_2206_02940.runTime X ∈
      {t : ℕ | S_arxiv_2206_02940.step^[t + 1] X = S_arxiv_2206_02940.step^[t] X} :=
    Nat.sInf_mem (stab X)
  have hd : ∀ d, S_arxiv_2206_02940.step^[S_arxiv_2206_02940.runTime X + d] X =
      S_arxiv_2206_02940.step^[S_arxiv_2206_02940.runTime X] X := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      have hr' : S_arxiv_2206_02940.step^[S_arxiv_2206_02940.runTime X + 1] X =
          S_arxiv_2206_02940.step^[S_arxiv_2206_02940.runTime X] X := hr
      rw [Function.iterate_succ_apply'] at hr'
      exact hr'
  rcases le_total N (S_arxiv_2206_02940.runTime X) with hN | hN
  · exact iter_le X hN
  · rw [← Nat.add_sub_cancel' hN, hd]

theorem stepF {n : ℕ} (X : Finset (Finset (Fin n))) (S e : Finset (Fin n)) (hS : S.card = 4)
    (he : e.card = 3) (hsub : e ⊆ S) (hN : ∀ v ∈ S, S.erase v ≠ e → S.erase v ∈ X) :
    e ∈ S_arxiv_2206_02940.step X := by
  unfold S_arxiv_2206_02940.step
  rw [Finset.mem_union, Finset.mem_filter]
  right
  refine ⟨Finset.mem_univ _, he, S, hS, hsub, ?_⟩
  intro f hf hf3 hfe
  rw [Finset.mem_powerset] at hf
  obtain ⟨v, hv, rfl⟩ := face_erase S f hS hf3 hf
  exact hN v hv hfe

def Reach {n : ℕ} (X : Finset (Finset (Fin n))) (e : Finset (Fin n)) : Prop :=
  ∃ N, e ∈ S_arxiv_2206_02940.step^[N] X

theorem reach_step {n : ℕ} (X : Finset (Finset (Fin n))) (w x y z : Fin n) (h1 : w < x)
    (h2 : x < y) (h3 : y < z) (d0 : Fin n) (hd0 : d0 = w ∨ d0 = x ∨ d0 = y ∨ d0 = z)
    (hall : ∀ v, (v = w ∨ v = x ∨ v = y ∨ v = z) → v ≠ d0 →
      Reach X (({w, x, y, z} : Finset (Fin n)).erase v)) :
    Reach X (({w, x, y, z} : Finset (Fin n)).erase d0) := by
  have g : ∀ v, (v = w ∨ v = x ∨ v = y ∨ v = z) → ∃ N, ∀ N', N ≤ N' → v ≠ d0 →
      ({w, x, y, z} : Finset (Fin n)).erase v ∈ S_arxiv_2206_02940.step^[N'] X := by
    intro v hv
    by_cases hvd : v = d0
    · exact ⟨0, fun _ _ h => absurd hvd h⟩
    · obtain ⟨N, hN⟩ := hall v hv hvd
      exact ⟨N, fun N' hN' _ => iter_le X hN' hN⟩
  obtain ⟨Nw, hw⟩ := g w (Or.inl rfl)
  obtain ⟨Nx, hx⟩ := g x (Or.inr (Or.inl rfl))
  obtain ⟨Ny, hy⟩ := g y (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨Nz, hz⟩ := g z (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨Nw + Nx + Ny + Nz + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  have hS := card4 w x y z h1 h2 h3
  have hmem : d0 ∈ ({w, x, y, z} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact hd0
  apply stepF _ _ _ hS (by rw [Finset.card_erase_of_mem hmem, hS]) (Finset.erase_subset _ _)
  intro v hv hne
  have hvd : v ≠ d0 := fun h => hne (h ▸ rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with hv | hv | hv | hv
  · rw [hv] at hvd ⊢; exact hw _ (by omega) hvd
  · rw [hv] at hvd ⊢; exact hx _ (by omega) hvd
  · rw [hv] at hvd ⊢; exact hy _ (by omega) hvd
  · rw [hv] at hvd ⊢; exact hz _ (by omega) hvd

theorem reach1 {n : ℕ} (X : Finset (Finset (Fin n))) (w x y z : Fin n) (h1 : w < x)
    (h2 : x < y) (h3 : y < z) (A : Reach X {w, x, y}) (B : Reach X {w, x, z})
    (C : Reach X {w, y, z}) : Reach X {x, y, z} := by
  obtain ⟨e1, e2, e3, e4⟩ := erase4 w x y z h1 h2 h3
  rw [← e1]
  apply reach_step X w x y z h1 h2 h3 w (Or.inl rfl)
  intro v hv hne
  rcases hv with hv | hv | hv | hv
  · exact absurd hv hne
  · rw [hv, e2]; exact C
  · rw [hv, e3]; exact B
  · rw [hv, e4]; exact A

theorem reach2 {n : ℕ} (X : Finset (Finset (Fin n))) (w x y z : Fin n) (h1 : w < x)
    (h2 : x < y) (h3 : y < z) (A : Reach X {w, x, y}) (B : Reach X {w, x, z})
    (C : Reach X {x, y, z}) : Reach X {w, y, z} := by
  obtain ⟨e1, e2, e3, e4⟩ := erase4 w x y z h1 h2 h3
  rw [← e2]
  apply reach_step X w x y z h1 h2 h3 x (Or.inr (Or.inl rfl))
  intro v hv hne
  rcases hv with hv | hv | hv | hv
  · rw [hv, e1]; exact C
  · exact absurd hv hne
  · rw [hv, e3]; exact B
  · rw [hv, e4]; exact A

theorem reach3 {n : ℕ} (X : Finset (Finset (Fin n))) (w x y z : Fin n) (h1 : w < x)
    (h2 : x < y) (h3 : y < z) (A : Reach X {w, x, y}) (B : Reach X {w, y, z})
    (C : Reach X {x, y, z}) : Reach X {w, x, z} := by
  obtain ⟨e1, e2, e3, e4⟩ := erase4 w x y z h1 h2 h3
  rw [← e3]
  apply reach_step X w x y z h1 h2 h3 y (Or.inr (Or.inr (Or.inl rfl)))
  intro v hv hne
  rcases hv with hv | hv | hv | hv
  · rw [hv, e1]; exact C
  · rw [hv, e2]; exact B
  · exact absurd hv hne
  · rw [hv, e4]; exact A

theorem reach4 {n : ℕ} (X : Finset (Finset (Fin n))) (w x y z : Fin n) (h1 : w < x)
    (h2 : x < y) (h3 : y < z) (A : Reach X {w, x, z}) (B : Reach X {w, y, z})
    (C : Reach X {x, y, z}) : Reach X {w, x, y} := by
  obtain ⟨e1, e2, e3, e4⟩ := erase4 w x y z h1 h2 h3
  rw [← e4]
  apply reach_step X w x y z h1 h2 h3 z (Or.inr (Or.inr (Or.inr rfl)))
  intro v hv hne
  rcases hv with hv | hv | hv | hv
  · rw [hv, e1]; exact C
  · rw [hv, e2]; exact B
  · rw [hv, e3]; exact A
  · exact absurd hv hne

def V (K h M : ℕ) (v : Vt) : Fin (nn K h M) :=
  ⟨enc K h v % nn K h M, Nat.mod_lt _ (by unfold nn; omega)⟩

theorem V_val (K h M : ℕ) (v : Vt) (hv : valid K h M v) : (V K h M v).val = enc K h v :=
  Nat.mod_eq_of_lt (enc_lt K h M v hv)

theorem V_lt (K h M : ℕ) (a b : Vt) (ha : valid K h M a) (hb : valid K h M b)
    (hab : enc K h a < enc K h b) : V K h M a < V K h M b := by
  rw [Fin.lt_def, V_val K h M a ha, V_val K h M b hb]; exact hab

theorem dec_V (K h M : ℕ) (v : Vt) (hv : valid K h M v) : dec K h (V K h M v).val = v := by
  rw [V_val K h M v hv, dec_enc K h M v hv]

def RH (K h M : ℕ) (a b c : Vt) : Prop :=
  Reach (U K h M 0) ({V K h M a, V K h M b, V K h M c} : Finset _)

theorem reachH (K h M : ℕ) (a b c : Vt) (ha : valid K h M a) (hb : valid K h M b)
    (hc : valid K h M c) (h1 : enc K h a < enc K h b) (h2 : enc K h b < enc K h c)
    (hi : inF3 h M a b c) (hr : rk3 h M a b c = 0) : RH K h M a b c := by
  refine ⟨0, ?_⟩
  rw [Function.iterate_zero_apply, memU K h M 0 _ _ _ (V_lt K h M a b ha hb h1)
    (V_lt K h M b c hb hc h2)]
  unfold inFN rkN
  rw [dec_V K h M a ha, dec_V K h M b hb, dec_V K h M c hc]
  exact ⟨hi, hr.le⟩

theorem stepV1 (K h M : ℕ) (a b c d : Vt) (ha : valid K h M a) (hb : valid K h M b)
    (hc : valid K h M c) (hd : valid K h M d) (h1 : enc K h a < enc K h b)
    (h2 : enc K h b < enc K h c) (h3 : enc K h c < enc K h d)
    (A : RH K h M a b c) (B : RH K h M a b d) (C : RH K h M a c d) : RH K h M b c d :=
  reach1 _ _ _ _ _ (V_lt K h M a b ha hb h1) (V_lt K h M b c hb hc h2) (V_lt K h M c d hc hd h3)
    A B C

theorem stepV2 (K h M : ℕ) (a b c d : Vt) (ha : valid K h M a) (hb : valid K h M b)
    (hc : valid K h M c) (hd : valid K h M d) (h1 : enc K h a < enc K h b)
    (h2 : enc K h b < enc K h c) (h3 : enc K h c < enc K h d)
    (A : RH K h M a b c) (B : RH K h M a b d) (C : RH K h M b c d) : RH K h M a c d :=
  reach2 _ _ _ _ _ (V_lt K h M a b ha hb h1) (V_lt K h M b c hb hc h2) (V_lt K h M c d hc hd h3)
    A B C

theorem stepV3 (K h M : ℕ) (a b c d : Vt) (ha : valid K h M a) (hb : valid K h M b)
    (hc : valid K h M c) (hd : valid K h M d) (h1 : enc K h a < enc K h b)
    (h2 : enc K h b < enc K h c) (h3 : enc K h c < enc K h d)
    (A : RH K h M a b c) (B : RH K h M a c d) (C : RH K h M b c d) : RH K h M a b d :=
  reach3 _ _ _ _ _ (V_lt K h M a b ha hb h1) (V_lt K h M b c hb hc h2) (V_lt K h M c d hc hd h3)
    A B C

theorem stepV4 (K h M : ℕ) (a b c d : Vt) (ha : valid K h M a) (hb : valid K h M b)
    (hc : valid K h M c) (hd : valid K h M d) (h1 : enc K h a < enc K h b)
    (h2 : enc K h b < enc K h c) (h3 : enc K h c < enc K h d)
    (A : RH K h M a b d) (B : RH K h M a c d) (C : RH K h M b c d) : RH K h M a b c :=
  reach4 _ _ _ _ _ (V_lt K h M a b ha hb h1) (V_lt K h M b c hb hc h2) (V_lt K h M c d hc hd h3)
    A B C

theorem rowSpread (K h M : ℕ) (s j k0 : ℕ) (hs : s < K) (hj : j ≤ 2 * h) (hk0 : k0 < M)
    (H0 : RH K h M (.x s) (.f j) (.b k0)) : ∀ k < M, RH K h M (.x s) (.f j) (.b k) := by
  have up : ∀ d, k0 + d < M → RH K h M (.x s) (.f j) (.b (k0 + d)) := by
    intro d
    induction d with
    | zero => intro _; exact H0
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      exact stepV3 K h M (.x s) (.f j) (.b (k0 + d)) (.b (k0 + d + 1))
        (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        hprev
        (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
          (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
          (by simp [inF3]) rfl)
        (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
          (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
          (by simp [inF3]) rfl)
  have down : ∀ d, d ≤ k0 → RH K h M (.x s) (.f j) (.b (k0 - d)) := by
    intro d
    induction d with
    | zero => intro _; exact H0
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have e : k0 - d = k0 - (d + 1) + 1 := by omega
      rw [e] at hprev
      exact stepV4 K h M (.x s) (.f j) (.b (k0 - (d + 1))) (.b (k0 - (d + 1) + 1))
        (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        hprev
        (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
          (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
          (by simp [inF3]) rfl)
        (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
          (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
          (by simp [inF3]) rfl)
  intro k hk
  rcases le_total k0 k with hkk | hkk
  · have := up (k - k0) (by omega)
    rwa [Nat.add_sub_cancel' hkk] at this
  · have := down (k0 - k) (by omega)
    rwa [Nat.sub_sub_self hkk] at this

def cpos (M j : ℕ) : ℕ := if j % 2 = 0 then M - 1 else 0

theorem cpos_spec (M j : ℕ) : (j % 2 = 0 ∧ cpos M j = M - 1) ∨ (j % 2 = 1 ∧ cpos M j = 0) := by
  unfold cpos; split_ifs <;> omega

theorem rows (K h M : ℕ) (hM : 2 ≤ M) (s : ℕ) (hs : s < K)
    (H0 : RH K h M (.x s) (.f 0) (.b 0)) : ∀ j ≤ 2 * h, ∀ k < M, RH K h M (.x s) (.f j) (.b k) := by
  intro j
  induction j with
  | zero => intro _; exact rowSpread K h M s 0 0 hs (by omega) (by omega) H0
  | succ j ih =>
    intro hj
    have hrow := ih (by omega)
    have hcs := cpos_spec M j
    have hcell := hrow (cpos M j) (by omega)
    have hconn : RH K h M (.x s) (.c j) (.b (cpos M j)) :=
      stepV2 K h M (.x s) (.f j) (.c j) (.b (cpos M j))
        (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
          (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
          (by simp [inF3]) rfl)
        hcell
        (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
          (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
          (by simp only [inF3, true_or, or_true, true_and]; omega) rfl)
    have hnext : RH K h M (.x s) (.f (j + 1)) (.b (cpos M j)) :=
      stepV3 K h M (.x s) (.f (j + 1)) (.c j) (.b (cpos M j))
        (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
          (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
          (by simp [inF3]) rfl)
        hconn
        (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
          (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
          (by simp only [inF3, true_or, or_true, true_and]; omega) rfl)
    exact rowSpread K h M s (j + 1) (cpos M j) hs hj (by omega) hnext

theorem link (K h M : ℕ) (hh : 1 ≤ h) (hM : 2 ≤ M) (s : ℕ) (hs : s < K)
    (H0 : RH K h M (.x s) (.p s) (.q s)) : RH K h M (.x s) (.p (s + 1)) (.q (s + 1)) := by
  have L1 : RH K h M (.x s) (.q s) (.f 0) :=
    stepV2 K h M (.x s) (.p s) (.q s) (.f 0)
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
      H0
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
  have L2 : RH K h M (.x s) (.f 0) (.b 0) :=
    stepV2 K h M (.x s) (.q s) (.f 0) (.b 0)
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
      L1
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
  have Lr := rows K h M hM s hs L2 (2 * h) le_rfl (M - 1) (by omega)
  have E1 : RH K h M (.x s) (.q (s + 1)) (.f (2 * h)) :=
    stepV4 K h M (.x s) (.q (s + 1)) (.f (2 * h)) (.b (M - 1))
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
      Lr
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
  exact stepV4 K h M (.x s) (.p (s + 1)) (.q (s + 1)) (.f (2 * h))
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
      E1
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)

theorem allLinks (K h M : ℕ) (hh : 1 ≤ h) (hM : 2 ≤ M) :
    ∀ s < K, RH K h M (.x s) (.p s) (.q s) := by
  intro s
  induction s with
  | zero =>
    intro hK
    exact reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
      (by simp [inF3]) (by simp [rk3])
  | succ s ih =>
    intro hs
    have hl := link K h M hh hM s (by omega) (ih (by omega))
    exact stepV1 K h M (.x s) (.x (s + 1)) (.p (s + 1)) (.q (s + 1))
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [valid]; omega) (by simp only [valid]; omega)
      (by simp only [enc]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
      (reachH K h M _ _ _ (by simp only [valid]; omega) (by simp only [valid]; omega)
        (by simp only [valid]; omega) (by simp only [enc]; omega) (by simp only [enc]; omega)
        (by simp [inF3]) rfl)
      hl

theorem finalReach (K h M : ℕ) (hK : 1 ≤ K) (hh : 1 ≤ h) (hM : 2 ≤ M) :
    RH K h M (.x (K - 1)) (.p K) (.q K) := by
  have := link K h M hh hM (K - 1) (by omega) (allLinks K h M hh hM (K - 1) (by omega))
  rwa [Nat.sub_add_cancel hK] at this

theorem runTime_ge (K h M : ℕ) (hK : 1 ≤ K) (hh : 1 ≤ h) (hM : 2 ≤ M) :
    rk3 h M (.x (K - 1)) (.p K) (.q K) ≤ S_arxiv_2206_02940.runTime (U K h M 0) := by
  obtain ⟨N, hN⟩ := finalReach K h M hK hh hM
  have h1 := all_le_runTime (U K h M 0) N hN
  have h2 := upper K h M hh hM _ h1
  have va : valid K h M (.x (K - 1)) := by simp only [valid]; omega
  have vb : valid K h M (.p K) := by simp only [valid]; omega
  have vc : valid K h M (.q K) := by simp only [valid]; omega
  rw [memU K h M _ _ _ _ (V_lt K h M _ _ va vb (by simp only [enc]; omega))
    (V_lt K h M _ _ vb vc (by simp only [enc]; omega))] at h2
  have h3 := h2.2
  unfold rkN at h3
  rwa [dec_V K h M _ va, dec_V K h M _ vb, dec_V K h M _ vc] at h3

theorem U_card (K h M : ℕ) : ∀ e ∈ U K h M 0, e.card = 3 := by
  intro e he
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨a, b, c, h1, h2, rfl, _, _⟩ := he
  exact card3 a b c h1 h2

theorem big (C : ℕ) : ¬ ((200 * (C + 1) - 1) * ((2 * (200 * (C + 1)) + 1) * (200 * (C + 1) + 1) + 3) +
    (2 * (200 * (C + 1)) + 1) * (200 * (C + 1) + 1) + 2 ≤
    C * (3 * (200 * (C + 1)) + 3 + 4 * (200 * (C + 1)) + 200 * (C + 1)) ^ 2) := by
  have e : 200 * (C + 1) - 1 = 200 * C + 199 := by omega
  rw [e]
  intro hle
  nlinarith [hle, Nat.zero_le C, sq_nonneg C]
end OMA.W6

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_02940.main) := by
  rintro ⟨C, hC⟩
  have h1 := hC (OMA.W6.nn (200 * (C + 1)) (200 * (C + 1)) (200 * (C + 1)))
    (OMA.W6.U (200 * (C + 1)) (200 * (C + 1)) (200 * (C + 1)) 0) (OMA.W6.U_card _ _ _)
  have h2 := OMA.W6.runTime_ge (200 * (C + 1)) (200 * (C + 1)) (200 * (C + 1))
    (by omega) (by omega) (by omega)
  have h3 : OMA.W6.rk3 (200 * (C + 1)) (200 * (C + 1)) (.x (200 * (C + 1) - 1)) (.p (200 * (C + 1)))
      (.q (200 * (C + 1))) = (200 * (C + 1) - 1) * ((2 * (200 * (C + 1)) + 1) * (200 * (C + 1) + 1) + 3) +
      (2 * (200 * (C + 1)) + 1) * (200 * (C + 1) + 1) + 2 := by
    simp only [OMA.W6.rk3]
    rw [if_neg (by omega)]
  apply OMA.W6.big C
  rw [← h3]
  exact h2.trans h1
