import OMAStatements.S_mo_293777

namespace OMA_mo_293777

open OMA.S_mo_293777

noncomputable section

-- Section 1: Finite types helpers

private lemma isFiniteType_of_surj {α β : Type} (hα : IsFiniteType α)
    (f : α → β) (hf : Function.Surjective f) : IsFiniteType β := by
  obtain ⟨n, e, he⟩ := hα
  exact ⟨n, f ∘ e, hf.comp he⟩

private lemma isFiniteType_of_inj {α β : Type} (hβ : IsFiniteType β)
    (f : α → β) (hf : Function.Injective f) : IsFiniteType α := by
  classical
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    obtain ⟨n, e, he⟩ := hβ
    refine ⟨n, fun i => if h : ∃ a : α, f a = e i then Classical.choose h else a₀, ?_⟩
    intro a
    obtain ⟨i, hi⟩ := he (f a)
    refine ⟨i, ?_⟩
    have hex : ∃ a' : α, f a' = e i := ⟨a, hi.symm⟩
    dsimp only
    rw [dif_pos hex]
    exact hf ((Classical.choose_spec hex).trans hi)
  · refine ⟨0, fun i => absurd i.isLt (Nat.not_lt_zero _), fun a => absurd ⟨a⟩ hne⟩

private lemma isFiniteType_fin (n : ℕ) : IsFiniteType (Fin n) :=
  ⟨n, id, Function.surjective_id⟩

private lemma isFiniteType_prod {α β : Type} (hα : IsFiniteType α) (hβ : IsFiniteType β) :
    IsFiniteType (α × β) := by
  obtain ⟨m, e₁, he₁⟩ := hα
  obtain ⟨n, e₂, he₂⟩ := hβ
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun i => absurd i.isLt (Nat.not_lt_zero _), fun p => ?_⟩
    obtain ⟨j, _⟩ := he₂ p.2
    exact absurd j.isLt (Nat.not_lt_zero _)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    refine ⟨m * n, fun k =>
      (e₁ ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))⟩,
       e₂ ⟨k.val % n, Nat.mod_lt _ hn_pos⟩), ?_⟩
    rintro ⟨a, b⟩
    obtain ⟨i, rfl⟩ := he₁ a
    obtain ⟨j, rfl⟩ := he₂ b
    have hlt : i.val * n + j.val < m * n := by
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := by rw [Nat.succ_mul]
        _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
    refine ⟨⟨i.val * n + j.val, hlt⟩, ?_⟩
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    simp [hdiv, hmod]

private lemma isFiniteType_finset_fun {P : Type} (S : Finset P) (k : ℕ) :
    IsFiniteType ({ v : P // v ∈ S } → Fin k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun _ v => absurd v.2 (Finset.notMem_empty _), fun f => ⟨⟨0, by decide⟩, ?_⟩⟩
    funext v
    exact absurd v.2 (Finset.notMem_empty _)
  | @insert a s ha ih =>
    have hprod := isFiniteType_prod (isFiniteType_fin k) ih
    refine isFiniteType_of_surj hprod
      (fun p v => if h : v.1 = a then p.1
        else p.2 ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left h⟩) ?_
    intro f
    refine ⟨(f ⟨a, Finset.mem_insert_self a s⟩,
      fun v => f ⟨v.1, Finset.mem_insert_of_mem v.2⟩), ?_⟩
    funext ⟨v, hv⟩
    by_cases hva : v = a
    · subst hva; simp
    · simp [hva]

-- Section 2: Finitely generated abelian groups (direct elementary theory)

private lemma isFG_of_fin_type {G : Type} [AddCommGroup G] (hG : IsFiniteType G) :
    IsFinitelyGenerated G := by
  obtain ⟨n, e, he⟩ := hG
  let f : (Fin n → ℤ) →+ G :=
    { toFun := fun v => Finset.univ.sum (fun i => v i • e i)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  refine ⟨n, f, fun g => ?_⟩
  obtain ⟨i, rfl⟩ := he g
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [f]

private lemma addMonoidHom_of_gens {G : Type} [AddCommGroup G] {n : ℕ} (g : Fin n → G) :
    ∃ f : (Fin n → ℤ) →+ G, ∀ v, f v = Finset.univ.sum (fun i => v i • g i) :=
  ⟨{ toFun := fun v => Finset.univ.sum (fun i => v i • g i)
     map_zero' := by simp
     map_add' := fun u v => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] },
   fun _ => rfl⟩

private lemma sum_univ_succ {M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    Finset.univ.sum f = f 0 + Finset.univ.sum (fun i : Fin n => f i.succ) := by
  classical
  have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  have hnot : (0 : Fin (n + 1)) ∉ Finset.univ.image Fin.succ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j
    exact Fin.succ_ne_zero j
  rw [huniv, Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => Fin.succ_inj.mp h)]

private lemma sum_univ_castSucc {M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    Finset.univ.sum f = Finset.univ.sum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  classical
  have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  have hnot : Fin.last n ∉ Finset.univ.image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j
    exact Fin.castSucc_ne_last j
  rw [huniv, Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => Fin.castSucc_inj.mp h), add_comm]

private lemma sum_univ_add {M : Type} [AddCommMonoid M] {m n : ℕ} (f : Fin (m + n) → M) :
    Finset.univ.sum f =
      Finset.univ.sum (fun k : Fin m => f (Fin.castAdd n k)) +
      Finset.univ.sum (fun k : Fin n => f (Fin.natAdd m k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_univ_castSucc, sum_univ_castSucc, ← add_assoc, ih]
    rfl

/-- Every subgroup of `Fin n → ℤ` is finitely generated. -/
private lemma subgroup_fin_int_fg :
    ∀ (n : ℕ) (H : (Fin n → ℤ) → Prop),
      H 0 →
      (∀ {u v}, H u → H v → H (u + v)) →
      (∀ {u}, H u → H (-u)) →
      ∃ (m : ℕ) (g : Fin m → (Fin n → ℤ)),
        (∀ k, H (g k)) ∧
        ∀ v, H v → ∃ c : Fin m → ℤ, v = Finset.univ.sum (fun k => c k • g k) := by
  intro n
  induction n with
  | zero =>
    intro H h0 _ _
    refine ⟨0, fun k => absurd k.isLt (Nat.not_lt_zero _), fun k => absurd k.isLt (Nat.not_lt_zero _),
      fun v _ => ⟨fun k => absurd k.isLt (Nat.not_lt_zero _), ?_⟩⟩
    funext i
    exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H h0 hadd hneg
    classical
    let tail : (Fin (n + 1) → ℤ) → (Fin n → ℤ) := fun v i => v i.succ
    let H' : (Fin n → ℤ) → Prop := fun w => ∃ v, H v ∧ tail v = w
    have hH'0 : H' 0 := ⟨0, h0, rfl⟩
    have hH'add : ∀ {u v}, H' u → H' v → H' (u + v) := by
      rintro u v ⟨u₀, hu₀, rfl⟩ ⟨v₀, hv₀, rfl⟩
      exact ⟨u₀ + v₀, hadd hu₀ hv₀, rfl⟩
    have hH'neg : ∀ {u}, H' u → H' (-u) := by
      rintro u ⟨u₀, hu₀, rfl⟩
      exact ⟨-u₀, hneg hu₀, rfl⟩
    obtain ⟨m, g', hg'H, hg'span⟩ := ih H' hH'0 hH'add hH'neg
    -- Lift each g' k to u k ∈ H
    let u : Fin m → (Fin (n + 1) → ℤ) := fun k => Classical.choose (hg'H k)
    have huH : ∀ k, H (u k) := fun k => (Classical.choose_spec (hg'H k)).1
    have hutail : ∀ k, tail (u k) = g' k := fun k => (Classical.choose_spec (hg'H k)).2
    -- Kernel K = { v ∈ H | tail v = 0 }
    let K : (Fin (n + 1) → ℤ) → Prop := fun v => H v ∧ tail v = 0
    have hK_gen : ∃ w : Fin (n + 1) → ℤ, H w ∧ ∀ v, K v → ∃ q : ℤ, v = q • w := by
      by_cases hpos : ∃ d : ℕ, 0 < d ∧ ∃ v, K v ∧ v 0 = (d : ℤ)
      · let d := Nat.find hpos
        have hd_spec : 0 < d ∧ ∃ v, K v ∧ v 0 = (d : ℤ) := Nat.find_spec hpos
        have hd_pos : 0 < d := hd_spec.1
        obtain ⟨w, hwK, hw0⟩ := hd_spec.2
        refine ⟨w, hwK.1, fun v hvK => ?_⟩
        let q : ℤ := v 0 / (d : ℤ)
        let r : ℤ := v 0 % (d : ℤ)
        have hremK : K (v - q • w) := by
          have hsub : ∀ {a b}, K a → K b → K (a - b) := by
            rintro a b ⟨haH, hat⟩ ⟨hbH, hbt⟩
            refine ⟨by rw [sub_eq_add_neg]; exact hadd haH (hneg hbH), ?_⟩
            funext i; simp [tail, congrFun hat i, congrFun hbt i]
          have hsmul : ∀ (z : ℤ), K (z • w) := by
            intro z
            have hnsmul : ∀ (k : ℕ), K ((k : ℤ) • w) := by
              intro k
              induction k with
              | zero => simp [K, h0]; rfl
              | succ k ihk =>
                rw [Nat.cast_succ, add_zsmul, one_zsmul]
                refine ⟨hadd ihk.1 hwK.1, ?_⟩
                funext i; simp [tail, congrFun hwK.2 i]
            rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
            · exact hnsmul k
            · rw [neg_zsmul]
              exact ⟨hneg (hnsmul k).1, by funext i; simp [tail, congrFun hwK.2 i]⟩
          exact hsub hvK (hsmul q)
        have hrem0 : (v - q • w) 0 = r := by
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw0]
          dsimp only [q, r]
          have hdiv := Int.mul_ediv_add_emod (v 0) (d : ℤ)
          rw [mul_comm] at hdiv
          omega
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd_pos))
        have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ (by omega)
        have hr_zero : r = 0 := by
          by_contra hr_ne
          have hr_pos : 0 < r.toNat := by omega
          have hlt_d : r.toNat < d := by omega
          have hmin := Nat.find_min hpos hlt_d
          exact hmin ⟨hr_pos, v - q • w, hremK, by rw [hrem0]; omega⟩
        refine ⟨q, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · have : (v - q • w) 0 = 0 := by rw [hrem0, hr_zero]
          simp only [Pi.sub_apply, sub_eq_zero] at this
          exact this
        · intro j
          have h1 : v j.succ = 0 := congrFun hvK.2 j
          have h2 : w j.succ = 0 := congrFun hwK.2 j
          simp [h1, h2]
      · refine ⟨0, h0, fun v hvK => ⟨0, ?_⟩⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · by_contra hv0
          rcases lt_trichotomy (v 0) 0 with hlt | heq | hgt
          · have hnegv : K (-v) := ⟨hneg hvK.1, by funext j; simp [tail, congrFun hvK.2 j]⟩
            exact hpos ⟨(-v 0).toNat, by omega, -v, hnegv, by simp; omega⟩
          · exact hv0 heq
          · exact hpos ⟨(v 0).toNat, by omega, v, hvK, by omega⟩
        · intro j
          exact congrFun hvK.2 j
    obtain ⟨w, hwH, hwK⟩ := hK_gen
    let g : Fin (m + 1) → (Fin (n + 1) → ℤ) := Fin.cons w u
    refine ⟨m + 1, g, ?_, ?_⟩
    · intro k
      refine Fin.cases hwH huH k
    · intro v hvH
      obtain ⟨c', hc'⟩ := hg'span (tail v) ⟨v, hvH, rfl⟩
      have hsumH : H (Finset.univ.sum (fun k : Fin m => c' k • u k)) := by
        have hsmul : ∀ (z : ℤ) {a}, H a → H (z • a) := by
          intro z a ha
          have hnat : ∀ (k : ℕ), H ((k : ℤ) • a) := by
            intro k
            induction k with
            | zero => simpa using h0
            | succ k ihk => rw [Nat.cast_succ, add_zsmul, one_zsmul]; exact hadd ihk ha
          rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
          · exact hnat k
          · rw [neg_zsmul]; exact hneg (hnat k)
        have hfin : ∀ (S : Finset (Fin m)), H (S.sum (fun k => c' k • u k)) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using h0
          | @insert a s ha ihs => rw [Finset.sum_insert ha]; exact hadd (hsmul (c' a) (huH a)) ihs
        exact hfin Finset.univ
      have hdiffK : K (v - Finset.univ.sum (fun k : Fin m => c' k • u k)) := by
        refine ⟨by rw [sub_eq_add_neg]; exact hadd hvH (hneg hsumH), ?_⟩
        funext j
        simp only [tail, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        have hj := congrFun hc' j
        simp only [tail, Finset.sum_apply, Pi.smul_apply] at hj
        have hEq : (∑ x : Fin m, c' x • u x j.succ) = ∑ x : Fin m, c' x • g' x j := by
          congr 1; ext x; rw [← hutail x]
        rw [hEq, ← hj, sub_self]
      obtain ⟨q, hq⟩ := hwK _ hdiffK
      refine ⟨Fin.cons q c', ?_⟩
      rw [sum_univ_succ]
      simp only [g, Fin.cons_zero, Fin.cons_succ]
      rw [← hq, sub_add_cancel]

private lemma isFG_of_inj {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (j : A →+ B) (hj : Function.Injective j) (hB : IsFinitelyGenerated B) :
    IsFinitelyGenerated A := by
  classical
  obtain ⟨n, f, hf⟩ := hB
  let H : (Fin n → ℤ) → Prop := fun v => ∃ a : A, j a = f v
  have hH0 : H 0 := ⟨0, by simp⟩
  have hHadd : ∀ {u v}, H u → H v → H (u + v) := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  have hHneg : ∀ {u}, H u → H (-u) := by
    rintro u ⟨a, ha⟩
    exact ⟨-a, by rw [map_neg, map_neg, ha]⟩
  obtain ⟨m, g, hgH, hgspan⟩ := subgroup_fin_int_fg n H hH0 hHadd hHneg
  let gens : Fin m → A := fun k => Classical.choose (hgH k)
  have hgens : ∀ k, j (gens k) = f (g k) := fun k => Classical.choose_spec (hgH k)
  obtain ⟨φ, hφ⟩ := addMonoidHom_of_gens gens
  refine ⟨m, φ, fun a => ?_⟩
  obtain ⟨v, hv⟩ := hf (j a)
  obtain ⟨c, hc⟩ := hgspan v ⟨a, hv.symm⟩
  refine ⟨c, ?_⟩
  apply hj
  rw [hφ c, map_sum]
  have hsum : (∑ k : Fin m, j (c k • gens k)) = f (∑ k : Fin m, c k • g k) := by
    rw [map_sum]
    congr 1; ext k
    rw [map_zsmul, map_zsmul, hgens k]
  rw [hsum, ← hc, hv]

private lemma isFG_of_shortExact {Pic0 Pic NS : Type}
    [AddCommGroup Pic0] [AddCommGroup Pic] [AddCommGroup NS]
    (i : Pic0 →+ Pic) (p : Pic →+ NS) (hex : IsShortExact i p)
    (h0 : IsFinitelyGenerated Pic0) (hNS : IsFinitelyGenerated NS) :
    IsFinitelyGenerated Pic := by
  classical
  obtain ⟨m, f0, hf0⟩ := h0
  obtain ⟨n, f1, hf1⟩ := hNS
  let e0 : Fin m → Pic := fun k => i (f0 (fun r => if r = k then 1 else 0))
  let lift : Fin n → Pic := fun k => Classical.choose (hex.2.1 (f1 (fun r => if r = k then 1 else 0)))
  have hlift : ∀ k, p (lift k) = f1 (fun r => if r = k then 1 else 0) :=
    fun k => Classical.choose_spec (hex.2.1 _)
  let gens : Fin (m + n) → Pic := Fin.append e0 lift
  obtain ⟨φ, hφ⟩ := addMonoidHom_of_gens gens
  refine ⟨m + n, φ, fun x => ?_⟩
  obtain ⟨v, hv⟩ := hf1 (p x)
  have hv_sum : v = Finset.univ.sum (fun k : Fin n => v k • (fun r : Fin n => if r = k then (1 : ℤ) else 0)) := by
    funext r
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hpx : p (x - Finset.univ.sum (fun k : Fin n => v k • lift k)) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero, ← hv]
    conv => lhs; rw [hv_sum]
    rw [map_sum]
    congr 1; ext k
    rw [map_zsmul, map_zsmul, hlift k]
  obtain ⟨a, ha⟩ := (hex.2.2 _).mp hpx
  obtain ⟨u, hu⟩ := hf0 a
  have hu_sum : u = Finset.univ.sum (fun k : Fin m => u k • (fun r : Fin m => if r = k then (1 : ℤ) else 0)) := by
    funext r
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine ⟨Fin.append u v, ?_⟩
  rw [hφ, sum_univ_add]
  have h1 : (∑ k : Fin m, Fin.append u v (Fin.castAdd n k) • gens (Fin.castAdd n k)) = i a := by
    rw [← hu]
    conv => rhs; rw [hu_sum]
    rw [map_sum, map_sum]
    congr 1; ext k
    dsimp only [gens]
    rw [Fin.append_left, Fin.append_left, map_zsmul, map_zsmul]
  have h2 : (∑ k : Fin n, Fin.append u v (Fin.natAdd m k) • gens (Fin.natAdd m k)) =
      ∑ k : Fin n, v k • lift k := by
    congr 1; ext k
    simp [gens]
  rw [h1, h2, ha, sub_add_cancel]

-- Part 1
private lemma part1 {Pic0 Pic NS : Type}
    [AddCommGroup Pic0] [AddCommGroup Pic] [AddCommGroup NS]
    (i : Pic0 →+ Pic) (p : Pic →+ NS)
    (hex : IsShortExact i p) (hNS : IsFinitelyGenerated NS) :
    IsFinitelyGenerated Pic ↔ IsFinitelyGenerated Pic0 :=
  ⟨fun hPic => isFG_of_inj i hex.1 hPic, fun h0 => isFG_of_shortExact i p hex h0 hNS⟩

-- Part 2
private lemma part2 {Pic0 Pic NS A_k NS_bar : Type}
    [AddCommGroup Pic0] [AddCommGroup Pic] [AddCommGroup NS] [AddCommGroup NS_bar]
    (i : Pic0 →+ Pic) (p : Pic →+ NS) (j₀ : Pic0 → A_k) (j₁ : NS →+ NS_bar)
    (hex : IsShortExact i p)
    (hj₀ : Function.Injective j₀) (hAk : IsFiniteType A_k)
    (hj₁ : Function.Injective j₁) (hNSbar : IsFinitelyGenerated NS_bar) :
    IsFiniteType Pic0 ∧ IsFinitelyGenerated Pic := by
  have hfin0 : IsFiniteType Pic0 := isFiniteType_of_inj hAk j₀ hj₀
  have hFG0 : IsFinitelyGenerated Pic0 := isFG_of_fin_type hfin0
  have hFGNS : IsFinitelyGenerated NS := isFG_of_inj j₁ hj₁ hNSbar
  exact ⟨hfin0, isFG_of_shortExact i p hex hFG0 hFGNS⟩

-- Part 3: Curve / global function field over a finite field

private lemma effDiv_finite {P : Type} (deg : P → ℕ)
    (hpos : ∀ v : P, 0 < deg v)
    (hfin : ∀ d : ℕ, ∃ S : Finset P, ∀ v : P, deg v ≤ d → v ∈ S)
    (d : ℕ) : IsFiniteType (EffDiv deg d) := by
  classical
  obtain ⟨S, hS⟩ := hfin d
  have hsum_nonneg : ∀ (T : Finset P) (f : P → ℤ), (∀ w ∈ T, 0 ≤ f w) → 0 ≤ T.sum f := by
    intro T f hf
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a t ha iht =>
      rw [Finset.sum_insert ha]
      exact add_nonneg (hf a (Finset.mem_insert_self a t))
        (iht (fun w hw => hf w (Finset.mem_insert_of_mem hw)))
  have hsingle_le : ∀ (T : Finset P) (f : P → ℤ) (v : P),
      (∀ w ∈ T, 0 ≤ f w) → v ∈ T → f v ≤ T.sum f := by
    intro T f v hf hv
    rw [← Finset.add_sum_erase T f hv]
    have hrest : 0 ≤ (T.erase v).sum f :=
      hsum_nonneg (T.erase v) f (fun w hw => hf w (Finset.mem_of_mem_erase hw))
    exact le_add_of_nonneg_right hrest
  have hterm_le : ∀ (D : EffDiv deg d) (v : P), D.1 v * (deg v : ℤ) ≤ (d : ℤ) := by
    rintro ⟨D, hDeff, hDdeg⟩ v
    dsimp only
    have hsum : divDegree deg D = D.sum (fun w n => n * (deg w : ℤ)) := rfl
    rw [← hDdeg, hsum]
    by_cases hv : v ∈ D.support
    · exact hsingle_le D.support (fun w => D w * (deg w : ℤ)) v
        (fun w _ => Int.mul_nonneg (hDeff w) (Int.natCast_nonneg _)) hv
    · have hv0 : D v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [hv0, zero_mul]
      exact hsum_nonneg D.support (fun w => D w * (deg w : ℤ))
        (fun w _ => Int.mul_nonneg (hDeff w) (Int.natCast_nonneg _))
  have hval_le : ∀ (D : EffDiv deg d) (v : P), (D.1 v).toNat < d + 1 := by
    intro D v
    have h1 := hterm_le D v
    have h2 : (1 : ℤ) ≤ (deg v : ℤ) := Int.ofNat_le.mpr (hpos v)
    have h3 : D.1 v ≤ D.1 v * (deg v : ℤ) := by
      calc D.1 v = D.1 v * 1 := (mul_one _).symm
        _ ≤ D.1 v * (deg v : ℤ) := Int.mul_le_mul_of_nonneg_left h2 (D.2.1 v)
    have h4 : D.1 v ≤ (d : ℤ) := le_trans h3 h1
    omega
  have hsupp : ∀ (D : EffDiv deg d) (v : P), v ∉ S → D.1 v = 0 := by
    intro D v hvS
    by_contra hne
    have hge1 : (1 : ℤ) ≤ D.1 v := by have := D.2.1 v; omega
    have h1 := hterm_le D v
    have h2 : (deg v : ℤ) ≤ D.1 v * (deg v : ℤ) := by
      calc (deg v : ℤ) = 1 * (deg v : ℤ) := (one_mul _).symm
        _ ≤ D.1 v * (deg v : ℤ) := Int.mul_le_mul_of_nonneg_right hge1 (Int.natCast_nonneg _)
    have hdeg_le : deg v ≤ d := Int.ofNat_le.mp (le_trans h2 h1)
    exact hvS (hS v hdeg_le)
  let emb : EffDiv deg d → ({ v : P // v ∈ S } → Fin (d + 1)) :=
    fun D v => ⟨(D.1 v.1).toNat, hval_le D v.1⟩
  have hemb_inj : Function.Injective emb := by
    intro D₁ D₂ hEq
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ S
    · have hval := congrArg Fin.val (congrFun hEq ⟨v, hv⟩)
      dsimp only [emb] at hval
      have h1 := D₁.2.1 v
      have h2 := D₂.2.1 v
      omega
    · rw [hsupp D₁ v hv, hsupp D₂ v hv]
  exact isFiniteType_of_inj (isFiniteType_finset_fun S (d + 1)) emb hemb_inj

private lemma part3 {P : Type} (deg : P → ℕ) (Prin : PrincipalSubgroup deg)
    (hpos : ∀ v : P, 0 < deg v)
    (hfin : ∀ d : ℕ, ∃ S : Finset P, ∀ v : P, deg v ≤ d → v ∈ S) :
    (∀ d : ℕ, IsFiniteType (EffDiv deg d)) ∧
    (∀ (v₀ : P) (g : ℕ), HasRiemannRochBound Prin g →
      IsFiniteType (PicardZero Prin) ∧
      IsFinitelyGenerated (PicardGroup Prin) ∧
      ∃ e : PicardGroup Prin, ∀ x : PicardGroup Prin,
        ∃ (k : ℤ) (t : PicardZero Prin),
          x = k • e + t.1 ∧ ∀ k' t', x = k' • e + t'.1 → k' = k ∧ t' = t) := by
  refine ⟨effDiv_finite deg hpos hfin, fun v₀ g hRR => ?_⟩
  -- 1. IsFiniteType (PicardZero Prin)
  let D₀ : P →₀ ℤ := Finsupp.single v₀ (g : ℤ)
  have hD₀_deg : divDegree deg D₀ = (g * deg v₀ : ℕ) := by
    change (Finsupp.single v₀ (g : ℤ)).sum (fun v n => n * (deg v : ℤ)) = ((g * deg v₀ : ℕ) : ℤ)
    rw [Finsupp.sum_single_index (zero_mul _), Nat.cast_mul]
  have hPic0_fin : IsFiniteType (PicardZero Prin) := by
    let φ : EffDiv deg (g * deg v₀) → PicardZero Prin := fun E =>
      ⟨Quotient.mk (linEquivSetoid Prin) (E.1 - D₀), by
        change divDegree deg (E.1 - D₀) = 0
        rw [map_sub, E.2.2, hD₀_deg, sub_self]⟩
    refine isFiniteType_of_surj (effDiv_finite deg hpos hfin (g * deg v₀)) φ ?_
    rintro ⟨x, hx⟩
    induction x using Quotient.inductionOn with
    | h D =>
      have hDdeg : divDegree deg D = 0 := hx
      have hge : (g : ℤ) ≤ divDegree deg (D + D₀) := by
        rw [map_add, hDdeg, zero_add, hD₀_deg]
        have hv0 : 1 ≤ deg v₀ := hpos v₀
        exact_mod_cast Nat.le_mul_of_pos_right g hv0
      obtain ⟨E, hEeff, hEprin⟩ := hRR (D + D₀) hge
      have hEdeg : divDegree deg E = ((g * deg v₀ : ℕ) : ℤ) := by
        have h0 := Prin.deg_eq_zero hEprin
        rw [map_sub, map_add, hDdeg, zero_add, hD₀_deg, sub_eq_zero] at h0
        exact h0.symm
      refine ⟨⟨E, hEeff, hEdeg⟩, ?_⟩
      apply Subtype.ext
      apply Quotient.sound
      change Prin.mem ((E - D₀) - D)
      have hEq : (E - D₀) - D = -((D + D₀) - E) := by
        rw [neg_sub, sub_sub, add_comm D D₀]
      rw [hEq]
      exact Prin.neg_mem hEprin
  -- 2. Splitting Pic ≅ ℤ ⊕ Pic⁰
  classical
  have hex_pos : ∃ d : ℕ, 0 < d ∧ ∃ e : PicardGroup Prin, picDegree Prin e = (d : ℤ) := by
    refine ⟨deg v₀, hpos v₀, Quotient.mk (linEquivSetoid Prin) (Finsupp.single v₀ 1), ?_⟩
    change (Finsupp.single v₀ (1 : ℤ)).sum (fun v n => n * (deg v : ℤ)) = (deg v₀ : ℤ)
    rw [Finsupp.sum_single_index (zero_mul _), one_mul]
  let δ := Nat.find hex_pos
  have hδ_spec : 0 < δ ∧ ∃ e : PicardGroup Prin, picDegree Prin e = (δ : ℤ) := Nat.find_spec hex_pos
  have hδ_pos : 0 < δ := hδ_spec.1
  obtain ⟨e, he_deg⟩ := hδ_spec.2
  have hsplit : ∀ x : PicardGroup Prin,
      ∃ (k : ℤ) (t : PicardZero Prin),
        x = k • e + t.1 ∧ ∀ k' t', x = k' • e + t'.1 → k' = k ∧ t' = t := by
    intro x
    let k : ℤ := picDegree Prin x / (δ : ℤ)
    let r : ℤ := picDegree Prin x % (δ : ℤ)
    have hrem_deg : picDegree Prin (x - k • e) = r := by
      rw [map_sub, map_zsmul, he_deg, smul_eq_mul]
      dsimp only [k, r]
      have hdiv := Int.mul_ediv_add_emod (picDegree Prin x) (δ : ℤ)
      rw [mul_comm] at hdiv
      omega
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hδ_pos))
    have hr_lt : r < (δ : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r.toNat := by omega
      have hlt_δ : r.toNat < δ := by omega
      exact Nat.find_min hex_pos hlt_δ ⟨hr_pos, x - k • e, by rw [hrem_deg]; omega⟩
    let t : PicardZero Prin := ⟨x - k • e, by rw [hrem_deg, hr_zero]⟩
    refine ⟨k, t, by simp [t], ?_⟩
    intro k' t' hEq
    have hdeg := congrArg (picDegree Prin) hEq
    rw [map_add, map_zsmul, he_deg, t'.2, add_zero, smul_eq_mul] at hdeg
    have hk_deg : picDegree Prin x = k * (δ : ℤ) := by
      dsimp only [k]
      have hdiv := Int.mul_ediv_add_emod (picDegree Prin x) (δ : ℤ)
      rw [mul_comm] at hdiv
      omega
    rw [hk_deg] at hdeg
    have hk' : k' = k := by
      have hδ_ne : (δ : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hδ_pos)
      exact (mul_right_cancel₀ hδ_ne hdeg.symm)
    subst hk'
    refine ⟨rfl, ?_⟩
    apply Subtype.ext
    have : k • e + t'.1 = k • e + t.1 := by rw [← hEq]; simp [t]
    exact add_left_cancel this
  -- 3. IsFinitelyGenerated (PicardGroup Prin)
  have hPic_fg : IsFinitelyGenerated (PicardGroup Prin) := by
    obtain ⟨n, f0, hf0⟩ := isFG_of_fin_type hPic0_fin
    let g0 : Fin n → PicardGroup Prin := fun i => (f0 (fun r => if r = i then 1 else 0)).1
    let gens : Fin (n + 1) → PicardGroup Prin := Fin.cons e g0
    obtain ⟨φ, hφ⟩ := addMonoidHom_of_gens gens
    refine ⟨n + 1, φ, fun x => ?_⟩
    obtain ⟨k, t, hxt, _⟩ := hsplit x
    obtain ⟨u, hu⟩ := hf0 t
    have hu_sum : u = Finset.univ.sum (fun i : Fin n => u i • (fun r : Fin n => if r = i then (1 : ℤ) else 0)) := by
      funext r
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine ⟨Fin.cons k u, ?_⟩
    rw [hφ, sum_univ_succ]
    simp only [gens, Fin.cons_zero, Fin.cons_succ]
    have hsum : (∑ i : Fin n, u i • g0 i) = t.1 := by
      rw [← hu]
      conv => rhs; rw [hu_sum]
      rw [map_sum]
      have hval_sum : ∀ (S : Finset (Fin n)) (F : Fin n → PicardZero Prin),
          (S.sum F).1 = S.sum (fun i => (F i).1) := by
        intro S F
        induction S using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (fun z => (F a).1 + z) ihs
      rw [hval_sum]
      congr 1; ext i
      have hval_zsmul : ∀ (z : ℤ) (y : PicardZero Prin), (z • y).1 = z • y.1 := by
        intro z y
        let inc : PicardZero Prin →+ PicardGroup Prin :=
          { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
        exact map_zsmul inc z y
      rw [map_zsmul, hval_zsmul]
    rw [hsum, ← hxt]
  exact ⟨hPic0_fin, hPic_fg, e, hsplit⟩

end
end OMA_mo_293777

theorem OMA.solution : type_of% @OMA.S_mo_293777.main :=
  ⟨fun i p hex hNS => OMA_mo_293777.part1 i p hex hNS,
   fun i p j₀ j₁ hex hj₀ hAk hj₁ hNSbar => OMA_mo_293777.part2 i p j₀ j₁ hex hj₀ hAk hj₁ hNSbar,
   fun deg Prin hpos hfin => OMA_mo_293777.part3 deg Prin hpos hfin⟩
