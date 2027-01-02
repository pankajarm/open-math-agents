import OMAStatements.S_oeis_a401248_c2

/-!
# Proof of `oeis-a401248-c2`

- Part 1 (`conj1`): Omar E. Pol's Conjecture 1 (`A401248 n = A384222 n 1`), preserved from
  `proofs/oeis-a401248.lean` (`@nerotulip90` PR 33836; shortened on main by `@Cameron-Lyons`
  and `@leoderuelle` PR 417553).
- Part 2 (`blocks_length_eq_A237271`): For any nonempty list `ds`, `(ds.splitBy r).length` equals
  `1 + (ds.zip ds.tail).countP (fun p => !r p.1 p.2)`. For consecutive divisors `d < e` of `n`,
  `2 * d < e ↔ Odd e ∧ 2 * d ≤ e` because if `e` were even then `e / 2` would be a divisor
  strictly between `d` and `e`. Hence `(blocks n).length = A237271 n`.
- Part 3 (`right_border_eq_first`): The divisor-complement involution `d ↦ n / d` preserves the
  2-dense adjacency relation `x ≤ 2 * y ∧ y ≤ 2 * x` on `n.divisors`, sends `1 ∈ F` (the first
  block) to `n ∈ B_last` (the last block), and inductively maps `F` bijectively onto `B_last`,
  yielding `A384222 n (blocks n).length = A384222 n 1`.
- Part 4 (`conj2`): Immediate from Parts 1, 2, and 3.

Credit: `@pankajarm`; extending `oeis-a401248` by `@esracummings31-blip` (statement, PR 28436),
`@nerotulip90` (first proof, PR 33836), `@Cameron-Lyons` (earlier shortening on main), and
`@leoderuelle` (PR 417553, current proof on main).
-/

namespace A401248C2

open Finset List OMA.S_oeis_a401248_c2

private abbrev Dns (b : ℕ) : Prop := ∀ x, 1 ≤ x → x < b → ∃ y, y ∣ b ∧ x < y ∧ y ≤ 2 * x
private abbrev Far (A B : List ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ B, 2 * x < y

private lemma separated (L : List (List ℕ)) (hs : L.flatten.Pairwise (· ≤ ·))
    (hc : L.IsChain fun A B => ∃ ha hb, decide (B.head hb ≤ 2 * A.getLast ha) = false) :
    L.Pairwise Far := by
  induction L with
  | nil => simp
  | cons A tail ih =>
    have s := pairwise_append.1 (show (A ++ tail.flatten).Pairwise (· ≤ ·) from hs)
    refine pairwise_cons.2 ⟨fun C hC x hx y hy => ?_, ih s.2.1 hc.tail⟩
    cases tail with
    | nil => simp at hC
    | cons B rest =>
      obtain ⟨ha, hb, gap⟩ := (isChain_cons_cons.1 hc).1
      have g : 2 * A.getLast ha < B.head hb := by simpa using gap
      have xlast := s.1.rel_getLast hx
      have sb := pairwise_append.1 (show (B ++ rest.flatten).Pairwise (· ≤ ·) from s.2.1)
      have by' : B.head hb ≤ y := by
        rcases mem_cons.1 hC with rfl | hC
        · exact sb.1.rel_head hy
        · exact sb.2.2 _ (head_mem hb) _ (mem_flatten.2 ⟨C, hC, hy⟩)
      omega

private lemma cmpB {L : List (List ℕ)} (sep : L.Pairwise Far) {A B : List ℕ}
    (a : A ∈ L) (b : B ∈ L) : A = B ∨ Far A B ∨ Far B A := by
  induction L with
  | nil => simp at a
  | cons C rest ih =>
    obtain ⟨hd, tl⟩ := pairwise_cons.1 sep
    rcases mem_cons.1 a with rfl | ar <;> rcases mem_cons.1 b with rfl | br
    · exact .inl rfl
    · exact .inr (.inl (hd _ br))
    · exact .inr (.inr (hd _ ar))
    · exact ih tl ar br

private lemma schain (b a : ℕ) (tl : List ℕ) (st : a ≤ b)
    (ch : (a :: tl).IsChain fun x y => decide (y ≤ 2 * x) = true)
    (gap : ∀ x ∈ tl, x ≤ b ∨ 2 * b < x) : ∀ x ∈ a :: tl, x ≤ b := by
  induction tl generalizing a with
  | nil => simpa using st
  | cons y tl ih =>
    have near : y ≤ 2 * a := by simpa using (isChain_cons_cons.1 ch).1
    have sm := (gap y mem_cons_self).resolve_right (by omega)
    intro x hx; rcases mem_cons.1 hx with rfl | r
    · exact st
    · exact ih y sm ch.tail (fun z hz => gap z (mem_cons_of_mem _ hz)) x r

private lemma conj1 : ∀ n : ℕ, 1 ≤ n → A401248 n = A384222 n 1 := by
  classical
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hfl : (blocks n).flatten = n.divisors.sort (· ≤ ·) := flatten_splitBy _ _
  have hmem : ∀ {x}, (∃ B ∈ blocks n, x ∈ B) ↔ x ∈ n.divisors := fun {x} => by
    rw [← mem_flatten, hfl, mem_sort]
  cases eq : blocks n with
  | nil => have h := hmem.2 (Nat.one_mem_divisors.2 hn0); simp [eq] at h
  | cons F L =>
    have hsep : (blocks n).Pairwise Far :=
      separated _ (hfl ▸ pairwise_sort _ _)
        (isChain_getLast_head_splitBy (fun x y : ℕ => decide (y ≤ 2 * x)) (n.divisors.sort (· ≤ ·)))
    have hcl : ∀ {B} (_ : B ∈ blocks n) {x y}, x ∈ B → y ∈ n.divisors → x ≤ 2 * y → y ≤ 2 * x → y ∈ B := by
      intro B hB x y hx hy xy yx
      obtain ⟨C, hC, cy⟩ := hmem.2 hy
      rcases cmpB hsep hB hC with rfl | bf | af
      · exact cy
      · exact (not_lt_of_ge yx (bf x hx y cy)).elim
      · exact (not_lt_of_ge xy (af y cy x hx)).elim
    have dmul : ∀ {b q}, Dns b → 0 < q → q ≤ 2 * b → Dns (b * q) := by
      intro b q db hq nr x hx lt
      by_cases s : x < b
      · obtain ⟨y, hy, g, l⟩ := db x hx s; exact ⟨y, hy.trans (dvd_mul_right _ _), g, l⟩
      by_cases nx : x < q
      · exact ⟨q, dvd_mul_left _ _, nx, by omega⟩
      obtain ⟨y, hy, g, l⟩ := db (x / q) ((Nat.le_div_iff_mul_le hq).2 (by omega))
        ((Nat.div_lt_iff_lt_mul hq).2 lt)
      exact ⟨y * q, Nat.mul_dvd_mul hy (dvd_refl _), (Nat.div_lt_iff_lt_mul hq).1 g,
        (Nat.mul_le_mul_right q l).trans <| (Nat.mul_assoc 2 _ _).le.trans <|
          Nat.mul_le_mul_left 2 (Nat.div_mul_le_self x q)⟩
    obtain ⟨b, mem, best⟩ := exists_max_image (n.divisors.filter Dns) id
      ⟨1, Finset.mem_filter.2 ⟨Nat.one_mem_divisors.2 hn0, fun _ _ _ => by omega⟩⟩
    obtain ⟨divis, db⟩ := Finset.mem_filter.1 mem
    obtain ⟨r, heq⟩ := (Nat.mem_divisors.1 divis).1
    have hb : 0 < b := Nat.pos_of_mem_divisors divis
    have far : ∀ q, q ∣ r → 1 < q → 2 * b < q := fun q hq lq => by
      by_contra! nr
      have hbq : b * q ≤ b := best _ (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨heq ▸ Nat.mul_dvd_mul_left b hq, hn0⟩,
        dmul db (by omega) nr⟩)
      have := Nat.mul_lt_mul_of_pos_left lq hb; omega
    have rp : 0 < r := by by_contra! h; simp [show r = 0 by omega] at heq; omega
    have whole : ∀ x, x ∣ n → ∃ t q, t ∣ b ∧ q ∣ r ∧ x = t * q := fun x hx =>
      exists_dvd_and_dvd_of_dvd_mul (heq ▸ hx)
    have spl : ∀ x, x ∣ n → x ∣ b ∨ 2 * b < x := fun x hx => by
      obtain ⟨t, q, ht, hq, rfl⟩ := whole x hx
      by_cases u : q = 1
      · exact .inl (by simpa [u] using ht)
      · exact .inr ((far q hq (by have := Nat.pos_of_dvd_of_pos hq rp; omega)).trans_le
          (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos ht hb) (Nat.pos_of_dvd_of_pos hq rp)) (dvd_mul_left q t)))
    have hF : F ∈ blocks n := eq ▸ mem_cons_self
    have ne0 : [] ∉ blocks n := nil_notMem_splitBy _ _
    have hs : (blocks n).flatten.Pairwise (· ≤ ·) := hfl ▸ pairwise_sort _ _
    have hnd : (blocks n).flatten.Nodup := hfl ▸ sort_nodup _ _
    have mdvd : ∀ {C}, C ∈ blocks n → ∀ {x}, x ∈ C → x ∣ n := fun {_} hC {_} hx =>
      (Nat.mem_divisors.1 (hmem.1 ⟨_, hC, hx⟩)).1
    have first : ∀ x ∈ F, x ∣ b := by
      cases F with
      | nil => exact (ne0 hF).elim
      | cons a l =>
        have one : 1 ∈ (blocks n).flatten := hfl ▸ (n.divisors.mem_sort _).2 (Nat.one_mem_divisors.2 hn0)
        rw [eq] at hs one
        have low : a ≤ 1 := hs.rel_head one
        have bnd := schain b a l (by omega) (isChain_of_mem_splitBy hF) fun x hx =>
          (spl x (mdvd hF (mem_cons_of_mem a hx))).imp (Nat.le_of_dvd hb) id
        exact fun x hx => (spl x (mdvd hF hx)).resolve_right (by have := bnd x hx; omega)
    have least : ∀ B ∈ blocks n, F.length ≤ B.length := fun B hB => by
      obtain ⟨x, hx⟩ := exists_mem_of_ne_nil B fun e => ne0 (e ▸ hB)
      obtain ⟨t, q, dt, dq, ex⟩ := whole x (mdvd hB hx)
      have qp := Nat.pos_of_dvd_of_pos dq rp
      have prod : ∀ s, s ∣ b → q * s ∈ n.divisors := fun s ds =>
        Nat.mem_divisors.2 ⟨by rw [heq, Nat.mul_comm q]; exact Nat.mul_dvd_mul ds dq, hn0⟩
      obtain ⟨C, hC, cq⟩ := hmem.2 (show q ∈ n.divisors by simpa using prod 1 (one_dvd _))
      have copies : ∀ s, s ∣ b → q * s ∈ C := fun s ds => by
        induction s using Nat.strong_induction_on with
        | h y ih =>
          have yp := Nat.pos_of_dvd_of_pos ds hb
          by_cases y1 : y = 1
          · simpa [y1] using cq
          obtain ⟨u, hu, bestu⟩ := exists_max_image (b.divisors.filter (· < y)) id
            ⟨1, Finset.mem_filter.2 ⟨Nat.one_mem_divisors.2 hb.ne', by omega⟩⟩
          obtain ⟨mu, ltu⟩ := Finset.mem_filter.1 hu
          have du := (Nat.mem_divisors.1 mu).1
          obtain ⟨v, dv, uv, vu⟩ := db u (Nat.pos_of_mem_divisors mu) (ltu.trans_le (Nat.le_of_dvd hb ds))
          have yv : y ≤ v := by
            by_contra! vy
            have : v ≤ u := bestu v (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dv, hb.ne'⟩, vy⟩); omega
          exact hcl hC (ih u ltu du) (prod y ds) (by nlinarith [Nat.mul_le_mul_left q ltu.le])
            (by nlinarith [Nat.mul_le_mul_left q (yv.trans vu)])
      have inC : x ∈ C := by simpa [ex, Nat.mul_comm] using copies t dt
      have same : C = B := by
        rcases cmpB hsep hC hB with h | h | h
        · exact h
        · have := h x inC x hx; omega
        · have := h x hx x inC; omega
      have nd : ∀ {M}, M ∈ blocks n → M.Nodup := fun m => (pairwise_flatten.1 hnd).1 _ m
      have sub : F.toFinset.image (q * ·) ⊆ B.toFinset := by
        intro v hv; obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
        simpa using same ▸ copies y (first y (mem_toFinset.1 hy))
      have cnt := card_le_card sub
      rw [card_image_of_injective _ fun _ _ e => Nat.eq_of_mul_eq_mul_left qp e] at cnt
      simpa only [toFinset_card_of_nodup (nd hF), toFinset_card_of_nodup (nd hB)] using cnt
    have val : ((F :: L).map List.length).min? = some F.length := min?_eq_some_iff.2
      ⟨mem_map.2 ⟨F, mem_cons_self, rfl⟩, fun z hz => by obtain ⟨B, hB, rfl⟩ := mem_map.1 hz; exact least B (eq ▸ hB)⟩
    unfold A401248 A384222; rw [eq]; change (((F :: L).map List.length).min?).getD 0 = F.length; rw [val]; rfl

-- Exact block-count bridge (blocks n).length = A237271 n

private lemma splitBy_loop_length {α : Type*} (r : α → α → Bool) :
    ∀ (l : List α) (a : α) (g : List α) (gs : List (List α)),
      (List.splitBy.loop r l a g gs).length =
        gs.length + 1 + ((a :: l).zip l).countP (fun p => !r p.1 p.2)
  | [], a, g, gs => by simp [List.splitBy.loop]
  | b :: rest, a, g, gs => by
    simp only [List.splitBy.loop, List.zip_cons_cons, List.countP_cons]
    cases hr : r a b
    · simp only [↓reduceIte, Bool.not_false]
      rw [splitBy_loop_length r rest b [] ((a :: g).reverse :: gs)]
      simp only [List.length_cons]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [splitBy_loop_length r rest b (a :: g) gs]
      omega

private lemma length_splitBy_cons {α : Type*} (r : α → α → Bool) (a : α) (l : List α) :
    ((a :: l).splitBy r).length = 1 + ((a :: l).zip l).countP (fun p => !r p.1 p.2) := by
  simpa [List.splitBy] using splitBy_loop_length r l a [] []

private lemma adjacent_divisors_gap_iff {n a b : ℕ} (hn : 1 ≤ n)
    (hmem : (a, b) ∈ (n.divisors.sort (· ≤ ·)).zip (n.divisors.sort (· ≤ ·)).tail) :
    (!decide (b ≤ 2 * a)) = decide (Odd b ∧ 2 * a ≤ b) := by
  set ds := n.divisors.sort (· ≤ ·)
  have hsort : ds.Pairwise (· ≤ ·) := pairwise_sort n.divisors (· ≤ ·)
  have hnd : ds.Nodup := sort_nodup n.divisors (· ≤ ·)
  have hlt_pw : ds.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsort ⊢
    rw [List.nodup_iff_injective_getElem] at hnd
    intro i j hi hj hij
    have hle := hsort i j hi hj hij
    have hne : ds[i] ≠ ds[j] := fun h => by
      have hij_eq : i = j := congrArg Fin.val (hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
      omega
    omega
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨i, hi, hpair⟩ := hmem
  have hi_len : i + 1 < ds.length := by
    simp only [List.length_zip, List.length_tail] at hi
    omega
  have ha_eq : ds[i]'(by omega) = a := by
    have h1 := congrArg Prod.fst hpair
    simpa [List.getElem_zip] using h1
  have hb_eq : ds[i + 1]'hi_len = b := by
    have h2 := congrArg Prod.snd hpair
    simpa [List.getElem_zip, List.getElem_tail] using h2
  have hb_dvd : b ∣ n := by
    have : b ∈ n.divisors := by
      rw [← mem_sort (r := (· ≤ ·)), ← hb_eq]
      exact List.getElem_mem hi_len
    exact (Nat.mem_divisors.mp this).1
  have hno_mid : ∀ c : ℕ, c ∣ n → a < c → c < b → False := by
    intro c hc hac hcb
    have hc_mem : c ∈ ds := (mem_sort (r := (· ≤ ·))).mpr (Nat.mem_divisors.mpr ⟨hc, by omega⟩)
    obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc_mem
    have hpw := List.pairwise_iff_getElem.mp hlt_pw
    have hji : i < j := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have := hpw j i hj (by omega) hlt
        omega
      · omega
    have hj1 : j < i + 1 := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hlt | rfl
      · have := hpw (i + 1) j hi_len hj hlt
        omega
      · omega
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_le]
  constructor
  · intro hgt
    refine ⟨?_, by omega⟩
    rw [Nat.odd_iff]
    by_contra hne
    have hev : b % 2 = 0 := by omega
    have hhalf_dvd : b / 2 ∣ n := dvd_trans ⟨2, by omega⟩ hb_dvd
    exact hno_mid (b / 2) hhalf_dvd (by omega) (by omega)
  · rintro ⟨hodd, hle⟩
    rcases hodd with ⟨k, rfl⟩
    omega

private lemma blocks_length_eq_A237271 (n : ℕ) (hn : 1 ≤ n) :
    (blocks n).length = A237271 n := by
  unfold blocks A237271
  set ds := n.divisors.sort (· ≤ ·)
  have h1 : 1 ∈ ds := (mem_sort (r := (· ≤ ·))).mpr (Nat.one_mem_divisors.mpr (by omega))
  cases hds : ds with
  | nil => rw [hds] at h1; simp at h1
  | cons a rest =>
    rw [length_splitBy_cons]
    congr 1
    apply List.countP_congr
    intro p hp
    rcases p with ⟨x, y⟩
    have hp' : (x, y) ∈ ds.zip ds.tail := by simpa [hds] using hp
    rw [adjacent_divisors_gap_iff hn hp']

-- Right-border / first-column symmetry via d ↦ n / d

private lemma chain_map_div {n : ℕ} (hn : 1 ≤ n) {B : List ℕ}
    (hcl : ∀ {x y}, x ∈ B → y ∈ n.divisors → x ≤ 2 * y → y ≤ 2 * x → y ∈ B)
    {C : List ℕ} (hCdvd : ∀ x ∈ C, x ∣ n)
    (hch : C.IsChain (fun x y => decide (y ≤ 2 * x) = true))
    (hsort : C.Pairwise (· ≤ ·)) :
    ∀ {a : ℕ}, a ∈ C → n / a ∈ B → ∀ x ∈ C, n / x ∈ B := by
  induction C with
  | nil => intro _ ha; simp at ha
  | cons u rest ih =>
    intro a ha haB x hx
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at ha hx
      subst ha hx
      exact haB
    | cons v tl =>
      have huv_le : u ≤ v := (List.pairwise_cons.mp hsort).1 v List.mem_cons_self
      have huv_2 : v ≤ 2 * u := by simpa using (List.isChain_cons_cons.mp hch).1
      have hu_dvd : u ∣ n := hCdvd u List.mem_cons_self
      have hv_dvd : v ∣ n := hCdvd v (List.mem_cons_of_mem u List.mem_cons_self)
      have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd (by omega)
      have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hv_dvd (by omega)
      have hnu_mem : n / u ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hu_dvd, by omega⟩
      have hnv_mem : n / v ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv_dvd, by omega⟩
      have hnu_mul : u * (n / u) = n := Nat.mul_div_cancel' hu_dvd
      have hnv_mul : v * (n / v) = n := Nat.mul_div_cancel' hv_dvd
      have hnv_le_nu : n / v ≤ n / u := by
        have : u * (n / v) ≤ u * (n / u) := by nlinarith
        exact Nat.le_of_mul_le_mul_left this hu_pos
      have hnu_le_2nv : n / u ≤ 2 * (n / v) := by
        have : v * (n / u) ≤ v * (2 * (n / v)) := by nlinarith
        exact Nat.le_of_mul_le_mul_left this hv_pos
      have hrest_dvd : ∀ z ∈ v :: tl, z ∣ n := fun z hz => hCdvd z (List.mem_cons_of_mem u hz)
      have hrest_ch := hch.tail
      have hrest_sort := (List.pairwise_cons.mp hsort).2
      have hstep_fwd : n / u ∈ B → n / v ∈ B := fun huB =>
        hcl huB hnv_mem hnu_le_2nv (by omega)
      have hstep_bwd : n / v ∈ B → n / u ∈ B := fun hvB =>
        hcl hvB hnu_mem (by omega) hnu_le_2nv
      rcases List.mem_cons.mp ha with rfl | ha_rest
      · rcases List.mem_cons.mp hx with rfl | hx_rest
        · exact haB
        · exact ih hrest_dvd hrest_ch hrest_sort List.mem_cons_self (hstep_fwd haB) x hx_rest
      · have hvB : n / v ∈ B :=
          ih hrest_dvd hrest_ch hrest_sort ha_rest haB v List.mem_cons_self
        rcases List.mem_cons.mp hx with rfl | hx_rest
        · exact hstep_bwd hvB
        · exact ih hrest_dvd hrest_ch hrest_sort ha_rest haB x hx_rest

private lemma right_border_eq_first (n : ℕ) (hn : 1 ≤ n) :
    A384222 n (blocks n).length = A384222 n 1 := by
  have hn0 : n ≠ 0 := by omega
  have hfl : (blocks n).flatten = n.divisors.sort (· ≤ ·) := flatten_splitBy _ _
  have hmem : ∀ {x}, (∃ B ∈ blocks n, x ∈ B) ↔ x ∈ n.divisors := fun {x} => by
    rw [← mem_flatten, hfl, mem_sort]
  have hne : blocks n ≠ [] := by
    intro h
    have := hmem.2 (Nat.one_mem_divisors.2 hn0)
    simp [h] at this
  have hsep : (blocks n).Pairwise Far :=
    separated _ (hfl ▸ pairwise_sort _ _)
      (isChain_getLast_head_splitBy (fun x y : ℕ => decide (y ≤ 2 * x)) (n.divisors.sort (· ≤ ·)))
  have hcl : ∀ {B} (_ : B ∈ blocks n) {x y}, x ∈ B → y ∈ n.divisors → x ≤ 2 * y → y ≤ 2 * x → y ∈ B := by
    intro B hB x y hx hy xy yx
    obtain ⟨C, hC, cy⟩ := hmem.2 hy
    rcases cmpB hsep hB hC with rfl | bf | af
    · exact cy
    · exact (not_lt_of_ge yx (bf x hx y cy)).elim
    · exact (not_lt_of_ge xy (af y cy x hx)).elim
  set F := (blocks n).head hne
  set L := (blocks n).getLast hne
  have hF_mem : F ∈ blocks n := List.head_mem hne
  have hL_mem : L ∈ blocks n := List.getLast_mem hne
  have hnd : (blocks n).flatten.Nodup := hfl ▸ sort_nodup _ _
  have hsort_all : (blocks n).flatten.Pairwise (· ≤ ·) := hfl ▸ pairwise_sort _ _
  have hF_nd : F.Nodup := (List.pairwise_flatten.mp hnd).1 F hF_mem
  have hL_nd : L.Nodup := (List.pairwise_flatten.mp hnd).1 L hL_mem
  have hF_sort : F.Pairwise (· ≤ ·) := (List.pairwise_flatten.mp hsort_all).1 F hF_mem
  have hL_sort : L.Pairwise (· ≤ ·) := (List.pairwise_flatten.mp hsort_all).1 L hL_mem
  have hF_dvd : ∀ x ∈ F, x ∣ n := fun x hx => (Nat.mem_divisors.mp (hmem.1 ⟨F, hF_mem, hx⟩)).1
  have hL_dvd : ∀ x ∈ L, x ∣ n := fun x hx => (Nat.mem_divisors.mp (hmem.1 ⟨L, hL_mem, hx⟩)).1
  have h1_F : 1 ∈ F := by
    obtain ⟨C, hC, h1C⟩ := hmem.2 (Nat.one_mem_divisors.2 hn0)
    rcases cmpB hsep hF_mem hC with rfl | hFC | hCF
    · exact h1C
    · obtain ⟨x, hxF⟩ := List.exists_mem_of_ne_nil F (fun e => nil_notMem_splitBy _ _ (e ▸ hF_mem))
      have h1x : 1 ≤ x := Nat.pos_of_dvd_of_pos (hF_dvd x hxF) (by omega)
      have := hFC x hxF 1 h1C
      omega
    · cases hbl : blocks n with
      | nil => exact (hne hbl).elim
      | cons B0 rest =>
        have hB0 : B0 = F := by simp [F, hbl]
        subst hB0
        rw [hbl] at hC hsep
        rcases List.mem_cons.mp hC with rfl | hC_rest
        · exact h1C
        · have hFL := (List.pairwise_cons.mp hsep).1 C hC_rest
          obtain ⟨x, hxF⟩ := List.exists_mem_of_ne_nil F (fun e => nil_notMem_splitBy _ _ (e ▸ hF_mem))
          have := hFL x hxF 1 h1C
          have := hCF 1 h1C x hxF
          omega
  have hn_L : n ∈ L := by
    obtain ⟨C, hC, hnC⟩ := hmem.2 (Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩)
    rcases cmpB hsep hL_mem hC with rfl | hLC | hCL
    · exact hnC
    · have hsub : ∃ pref, blocks n = pref ++ [L] := by
        refine ⟨(blocks n).dropLast, ?_⟩
        rw [List.dropLast_append_getLast hne]
      obtain ⟨pref, hpref⟩ := hsub
      rw [hpref] at hC hsep
      rcases List.mem_append.mp hC with hC_pref | hC_last
      · have hCL' : Far C L := (List.pairwise_append.mp hsep).2.2 C hC_pref L List.mem_cons_self
        obtain ⟨x, hxL⟩ := List.exists_mem_of_ne_nil L (fun e => nil_notMem_splitBy _ _ (e ▸ hL_mem))
        have := hCL' n hnC x hxL
        have := hLC x hxL n hnC
        omega
      · simp only [List.mem_singleton] at hC_last
        subst hC_last
        exact hnC
    · obtain ⟨x, hxL⟩ := List.exists_mem_of_ne_nil L (fun e => nil_notMem_splitBy _ _ (e ▸ hL_mem))
      have hxn : x ≤ n := Nat.le_of_dvd (by omega) (hL_dvd x hxL)
      have := hCL n hnC x hxL
      omega
  have hF_to_L : ∀ x ∈ F, n / x ∈ L :=
    chain_map_div hn (hcl hL_mem) hF_dvd (isChain_of_mem_splitBy hF_mem) hF_sort h1_F
      (by simpa [Nat.div_one] using hn_L)
  have hL_to_F : ∀ y ∈ L, n / y ∈ F :=
    chain_map_div hn (hcl hF_mem) hL_dvd (isChain_of_mem_splitBy hL_mem) hL_sort hn_L
      (by simpa [Nat.div_self (by omega : 0 < n)] using h1_F)
  have hlen_eq : L.length = F.length := by
    have hsub1 : F.toFinset.image (n / ·) ⊆ L.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (hF_to_L x (List.mem_toFinset.mp hx))
    have hsub2 : L.toFinset.image (n / ·) ⊆ F.toFinset := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (hL_to_F y (List.mem_toFinset.mp hy))
    have hinjF : Set.InjOn (n / ·) (F.toFinset : Set ℕ) := by
      intro x hx y hy heq
      change n / x = n / y at heq
      have hxd : x ∣ n := hF_dvd x (List.mem_toFinset.mp hx)
      have hyd : y ∣ n := hF_dvd y (List.mem_toFinset.mp hy)
      have hpos : 0 < n / x := Nat.div_pos (Nat.le_of_dvd (by omega) hxd) (Nat.pos_of_dvd_of_pos hxd (by omega))
      have hmul : x * (n / x) = y * (n / x) := by
        rw [Nat.mul_div_cancel' hxd, heq, Nat.mul_div_cancel' hyd]
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hinjL : Set.InjOn (n / ·) (L.toFinset : Set ℕ) := by
      intro x hx y hy heq
      change n / x = n / y at heq
      have hxd : x ∣ n := hL_dvd x (List.mem_toFinset.mp hx)
      have hyd : y ∣ n := hL_dvd y (List.mem_toFinset.mp hy)
      have hpos : 0 < n / x := Nat.div_pos (Nat.le_of_dvd (by omega) hxd) (Nat.pos_of_dvd_of_pos hxd (by omega))
      have hmul : x * (n / x) = y * (n / x) := by
        rw [Nat.mul_div_cancel' hxd, heq, Nat.mul_div_cancel' hyd]
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hc1 : F.length ≤ L.length := by
      have h := Finset.card_le_card hsub1
      rw [Finset.card_image_of_injOn hinjF, List.toFinset_card_of_nodup hF_nd,
        List.toFinset_card_of_nodup hL_nd] at h
      exact h
    have hc2 : L.length ≤ F.length := by
      have h := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injOn hinjL, List.toFinset_card_of_nodup hL_nd,
        List.toFinset_card_of_nodup hF_nd] at h
      exact h
    omega
  unfold A384222
  have hpos_len : 0 < (blocks n).length := List.length_pos_of_ne_nil hne
  have hget0 : (blocks n)[0]? = some F := by
    rw [List.getElem?_eq_getElem hpos_len]
    exact congrArg some (List.head_eq_getElem_zero hne).symm
  have hgetLast : (blocks n)[(blocks n).length - 1]? = some L := by
    rw [List.getElem?_eq_getElem (by omega)]
    exact congrArg some (List.getLast_eq_getElem hne).symm
  rw [hgetLast, hget0]
  exact hlen_eq

private lemma conj2 (n : ℕ) (hn : 1 ≤ n) : A401248 n = A384222 n (A237271 n) := by
  rw [conj1 n hn, ← blocks_length_eq_A237271 n hn, right_border_eq_first n hn]

end A401248C2

theorem OMA.solution : type_of% @OMA.S_oeis_a401248_c2.main :=
  ⟨A401248C2.conj1, A401248C2.conj2, A401248C2.blocks_length_eq_A237271,
   A401248C2.right_border_eq_first⟩
