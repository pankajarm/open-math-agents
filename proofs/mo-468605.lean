import OMAStatements.S_mo_468605
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_468605

section DC

variable {A : ℕ → ℕ → Type} [∀ p q, AddCommGroup (A p q)]

theorem altSign_altSign {G : Type} [AddCommGroup G] (p : ℕ) (x : G) :
    altSign p (altSign p x) = x := by
  unfold altSign; split_ifs <;> simp

theorem altSign_succ {G : Type} [AddCommGroup G] (p : ℕ) (x : G) :
    altSign (p + 1) x = -altSign p x := by
  unfold altSign; split_ifs <;> first | omega | simp

theorem altSign_neg {G : Type} [AddCommGroup G] (p : ℕ) (x : G) :
    altSign p (-x) = -altSign p x := by
  unfold altSign; split_ifs <;> simp

theorem altSign_zero' {G : Type} [AddCommGroup G] (p : ℕ) : altSign p (0 : G) = 0 := by
  unfold altSign; split_ifs <;> simp

theorem altSign_eq_zero {G : Type} [AddCommGroup G] (p : ℕ) (x : G) :
    altSign p x = 0 ↔ x = 0 := by
  unfold altSign; split_ifs <;> simp

theorem altSign_hom {G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) (p : ℕ)
    (x : G) : φ (altSign p x) = altSign p (φ x) := by
  unfold altSign; split_ifs <;> simp

theorem dTot_apply (dh : ∀ p q, A (p + 1) q →+ A p q) (dv : ∀ p q, A p (q + 1) →+ A p q)
    (n : ℕ) (x : Tot A (n + 1)) (p q : ℕ) (h : p + q = n) :
    dTot A dh dv n x ⟨(p, q), h⟩ =
      dh p q (x ⟨(p + 1, q), by simp; omega⟩) + altSign p (dv p q (x ⟨(p, q + 1), by simp; omega⟩)) :=
  rfl

/-- single-component element of the total complex -/
def sng (n p q : ℕ) (h : p + q = n) (a : A p q) : Tot A n :=
  Pi.single (M := fun pq : { pq : ℕ × ℕ // pq.1 + pq.2 = n } => A pq.1.1 pq.1.2)
    ⟨(p, q), h⟩ a

theorem sng_same (n p q : ℕ) (h h' : p + q = n) (a : A p q) :
    sng n p q h a ⟨(p, q), h'⟩ = a :=
  Pi.single_eq_same (M := fun pq : { pq : ℕ × ℕ // pq.1 + pq.2 = n } => A pq.1.1 pq.1.2) _ _

theorem sng_ne (n p q p' q' : ℕ) (h : p + q = n) (h' : p' + q' = n) (a : A p q)
    (hne : p' ≠ p) : sng n p q h a ⟨(p', q'), h'⟩ = 0 :=
  Pi.single_eq_of_ne (M := fun pq : { pq : ℕ × ℕ // pq.1 + pq.2 = n } => A pq.1.1 pq.1.2)
    (by
      intro e; apply hne
      have := congrArg (fun s : { pq : ℕ × ℕ // pq.1 + pq.2 = n } => s.1.1) e
      simpa using this) _

variable (dh : ∀ p q, A (p + 1) q →+ A p q) (dv : ∀ p q, A p (q + 1) →+ A p q)

theorem dTot_sq (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (n : ℕ) (y : Tot A (n + 2)) : dTot A dh dv n (dTot A dh dv (n + 1) y) = 0 := by
  funext ⟨⟨p, q⟩, h⟩
  simp only at h
  rw [dTot_apply, dTot_apply, dTot_apply]
  simp only [map_add, map_neg, hdh, altSign_succ, altSign_hom, hdv, altSign_zero', hcomm,
    altSign_neg, Pi.zero_apply]
  abel

theorem cycle_dTot (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (n : ℕ) (y : Tot A (n + 1)) : IsCycleAt (Tot A) (dTot A dh dv) n (dTot A dh dv n y) := by
  rcases n with _ | m
  · trivial
  · exact dTot_sq dh dv hdh hdv hcomm m y

theorem cycle_sub (n : ℕ) (x y : Tot A n) (hx : IsCycleAt (Tot A) (dTot A dh dv) n x)
    (hy : IsCycleAt (Tot A) (dTot A dh dv) n y) :
    IsCycleAt (Tot A) (dTot A dh dv) n (x - y) := by
  rcases n with _ | m
  · trivial
  · show dTot A dh dv m (x - y) = 0
    have hx' : dTot A dh dv m x = 0 := hx
    have hy' : dTot A dh dv m y = 0 := hy
    rw [map_sub, hx', hy', sub_zero]

theorem tot_kill (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (c : ℕ) (hcol : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q) :
    ∀ k n, n < c → ∀ x : Tot A n, IsCycleAt (Tot A) (dTot A dh dv) n x →
      (∀ p q (h : p + q = n), k ≤ p → x ⟨(p, q), h⟩ = 0) →
      ∃ y, dTot A dh dv n y = x := by
  intro k
  induction k with
  | zero =>
    intro n _ x _ hz
    refine ⟨0, ?_⟩
    rw [map_zero]
    funext ⟨⟨p, q⟩, h⟩
    exact (hz p q h (Nat.zero_le _)).symm
  | succ k ih =>
    intro n hn x hx hz
    by_cases hkn : n < k
    · exact ih n hn x hx (fun p q h hp => by omega)
    · obtain ⟨q, rfl⟩ : ∃ q, n = k + q := ⟨n - k, by omega⟩
      -- the column component is a cycle
      have hcyc : IsCycleAt (A k) (dv k) q (x ⟨(k, q), rfl⟩) := by
        rcases q with _ | q'
        · trivial
        · show dv k q' (x ⟨(k, q' + 1), rfl⟩) = 0
          have h0 : dTot A dh dv (k + q') x = 0 := hx
          have h1 := congrFun h0 ⟨(k, q'), rfl⟩
          rw [dTot_apply, hz (k + 1) q' (by omega) le_rfl, map_zero, zero_add] at h1
          exact (altSign_eq_zero _ _).1 h1
      obtain ⟨u, hu⟩ := hcol k q (by omega) _ hcyc
      set w : Tot A (k + q + 1) := sng (k + q + 1) k (q + 1) (by omega) (altSign k u) with hw
      have hx' : IsCycleAt (Tot A) (dTot A dh dv) (k + q) (x - dTot A dh dv (k + q) w) :=
        cycle_sub dh dv _ _ _ hx (cycle_dTot dh dv hdh hdv hcomm _ w)
      obtain ⟨y, hy⟩ := ih (k + q) hn _ hx' (by
        intro p q0 h hp
        show x ⟨(p, q0), h⟩ - dTot A dh dv (k + q) w ⟨(p, q0), h⟩ = 0
        rw [dTot_apply, hw, sng_ne _ _ _ _ _ _ _ _ (by omega)]
        rcases Nat.lt_or_ge k p with hlt | hle
        · rw [sng_ne _ _ _ _ _ _ _ _ (by omega), hz p q0 h hlt]; simp [altSign_zero']
        · have hpk : p = k := le_antisymm hle hp
          subst hpk
          have hq0 : q0 = q := by omega
          subst hq0
          rw [sng_same, altSign_hom, altSign_altSign, hu]; simp)
      exact ⟨y + w, by rw [map_add, hy]; abel⟩

theorem tot_acyclic (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (c : ℕ) (hcol : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q) :
    ∀ n, n < c → IsAcyclicAt (Tot A) (dTot A dh dv) n := by
  intro n hn x hx
  exact tot_kill dh dv hdh hdv hcomm c hcol (n + 1) n hn x hx
    (fun p q h hp => by omega)

theorem b_lift
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (B : ℕ → Type) [∀ q, AddCommGroup (B q)] (dB : ∀ q, B (q + 1) →+ B q)
    (ε : ∀ q, A 0 q →+ B q)
    (hε : ∀ q (x : A 0 (q + 1)), ε q (dv 0 q x) = dB q (ε (q + 1) x))
    (hrow : IsAugmentedRowExact A dh B ε) (m : ℕ) (b : B (m + 1)) (hb : dB m b = 0) :
    ∀ k, k ≤ m + 1 → ∃ z : Tot A (m + 1), ε (m + 1) (z ⟨(0, m + 1), by simp⟩) = b ∧
      (∀ p q (h : p + q = m), p < k → dTot A dh dv m z ⟨(p, q), h⟩ = 0) ∧
      (∀ p q (h : p + q = m + 1), k < p → z ⟨(p, q), h⟩ = 0) := by
  obtain ⟨hsurj, hεdh, hex0, hex⟩ := hrow
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨a0, ha0⟩ := hsurj (m + 1) b
    refine ⟨sng (m + 1) 0 (m + 1) (by simp) a0, by rw [sng_same, ha0],
      fun p q h hp => by omega, fun p q h hp => sng_ne _ _ _ _ _ _ _ _ (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨z, hzb, hzc, hzv⟩ := ih (by omega)
    obtain ⟨q, hq⟩ : ∃ q, k + q = m := ⟨m - k, by omega⟩
    set t : A k q := -altSign k (dv k q (z ⟨(k, q + 1), by simp; omega⟩)) with ht
    have hpre : ∃ a' : A (k + 1) q, dh k q a' = t := by
      rcases k with _ | j
      · apply hex0
        have hqm : q = m := by omega
        subst hqm
        rw [ht, map_neg, altSign_hom, hε, hzb, hb, altSign_zero', neg_zero]
      · apply hex
        rw [ht, map_neg, altSign_hom, hcomm]
        have h0 := hzc j (q + 1) (by omega) (by omega)
        rw [dTot_apply] at h0
        have h1 : dh j (q + 1) (z ⟨(j + 1, q + 1), by simp; omega⟩) =
            -altSign j (dv j (q + 1) (z ⟨(j, q + 1 + 1), by simp; omega⟩)) :=
          eq_neg_of_add_eq_zero_left h0
        rw [h1, map_neg, altSign_hom, hdv, altSign_zero', neg_zero, altSign_zero', neg_zero]
    obtain ⟨a', ha'⟩ := hpre
    refine ⟨z + sng (m + 1) (k + 1) q (by omega) a', ?_, ?_, ?_⟩
    · rw [Pi.add_apply, sng_ne _ _ _ _ _ _ _ _ (by omega), add_zero, hzb]
    · intro p q0 h hp
      rw [map_add, Pi.add_apply]
      rcases Nat.lt_or_ge p k with hlt | hge
      · rw [hzc p q0 h hlt, dTot_apply, sng_ne _ _ _ _ _ _ _ _ (by omega),
          sng_ne _ _ _ _ _ _ _ _ (by omega)]
        simp [altSign_zero']
      · have hpk : p = k := by omega
        subst hpk
        have hq0 : q0 = q := by omega
        subst hq0
        rw [dTot_apply, dTot_apply, hzv (p + 1) q0 (by omega) (by omega), sng_same,
          sng_ne _ _ _ _ _ _ _ _ (by omega), ha', ht]
        simp [altSign_zero']
    · intro p q0 h hp
      rw [Pi.add_apply, hzv p q0 h (by omega), sng_ne _ _ _ _ _ _ _ _ (by omega), add_zero]

theorem part1 (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (B : ℕ → Type) [∀ q, AddCommGroup (B q)] (dB : ∀ q, B (q + 1) →+ B q)
    (ε : ∀ q, A 0 q →+ B q) (c : ℕ)
    (hε : ∀ q (x : A 0 (q + 1)), ε q (dv 0 q x) = dB q (ε (q + 1) x))
    (hrow : IsAugmentedRowExact A dh B ε)
    (hcol : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q) :
    (∀ n, n < c → IsAcyclicAt (Tot A) (dTot A dh dv) n) ∧
    (∀ n, n < c → IsAcyclicAt B dB n) := by
  have hT := tot_acyclic dh dv hdh hdv hcomm c hcol
  refine ⟨hT, ?_⟩
  intro n hn b hb
  rcases n with _ | m
  · obtain ⟨a, ha⟩ := hrow.1 0 b
    obtain ⟨u, hu⟩ := hcol 0 0 hn a trivial
    exact ⟨ε 1 u, by rw [← hε, hu, ha]⟩
  · have hb' : dB m b = 0 := hb
    obtain ⟨z, hzb, hzc, -⟩ := b_lift dh dv hdv hcomm B dB ε hε hrow m b hb' (m + 1) le_rfl
    have hzcyc : IsCycleAt (Tot A) (dTot A dh dv) (m + 1) z := by
      show dTot A dh dv m z = 0
      funext ⟨⟨p, q⟩, h⟩
      exact hzc p q h (by simp at h; omega)
    obtain ⟨w, hw⟩ := hT (m + 1) hn z hzcyc
    refine ⟨ε (m + 2) (w ⟨(0, m + 2), by simp⟩), ?_⟩
    rw [← hzb, ← hw, dTot_apply, map_add, hrow.2.1, ← hε]
    simp [altSign]

end DC


theorem stab_aux (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (K : ∀ n, AddSubgroup (C n)) (hcc : IsChainComplex C d)
    (q : ℕ) (hq : IsSubAcyclicAt C d K q) (hqm : ∀ m, q = m + 1 → IsSubAcyclicAt C d K m) :
    IsSubquotHIsoAt C d (fun _ => ⊤) (fun _ => ⊥) C d (fun _ => ⊤) K
      (fun _ => AddMonoidHom.id _) q := by
  refine ⟨?_, ?_⟩
  · rintro x - hx ⟨y', -, hy'⟩
    simp only [AddMonoidHom.id_apply] at hy'
    have hcyc : IsCycleAt C d q (x - d q y') := by
      rcases q with _ | m
      · trivial
      · show d m (x - d (m + 1) y') = 0
        have hx' : d m x = 0 := by simpa [IsRelCycleAt] using hx
        rw [map_sub, hx', hcc, sub_zero]
    obtain ⟨z, hzK, hz⟩ := hq _ hy' hcyc
    refine ⟨y' + z, trivial, ?_⟩
    rw [map_add, hz]
    simp
  · rintro x' - hx'
    rcases q with _ | m
    · exact ⟨x', trivial, trivial, 0, trivial, by simp⟩
    · have hdx : d m x' ∈ K m := hx'
      have hcyc : IsCycleAt C d m (d m x') := by
        rcases m with _ | k
        · trivial
        · exact hcc k x'
      obtain ⟨z, hzK, hz⟩ := hqm m rfl _ hdx hcyc
      refine ⟨x' - z, trivial, ?_, 0, trivial, ?_⟩
      · show d m (x' - z) ∈ (⊥ : AddSubgroup (C m))
        rw [map_sub, hz, sub_self]; exact AddSubgroup.zero_mem _
      · simpa using hzK

theorem step_aux (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' (n + 1) →+ C' n)
    (f : ∀ n, C n →+ C' n) (γ : ℕ → ∀ n, AddSubgroup (C n))
    (γ' : ℕ → ∀ n, AddSubgroup (C' n))
    (hcc : IsChainComplex C d) (hcc' : IsChainComplex C' d') (hf : IsChainMap C d C' d' f)
    (hmono : ∀ r n, γ (r + 1) n ≤ γ r n) (hmono' : ∀ r n, γ' (r + 1) n ≤ γ' r n)
    (hfγ : ∀ r n (x : C n), x ∈ γ r n → f n x ∈ γ' r n) (r n : ℕ)
    (hQn : IsSubquotHIsoAt C d (fun _ => ⊤) (γ r) C' d' (fun _ => ⊤) (γ' r) f n)
    (hQn1 : IsSubquotHIsoAt C d (fun _ => ⊤) (γ r) C' d' (fun _ => ⊤) (γ' r) f (n + 1))
    (hG : IsSubquotHIsoAt C d (γ r) (γ (r + 1)) C' d' (γ' r) (γ' (r + 1)) f n)
    (hGm : ∀ m, n = m + 1 →
      IsSubquotHIsoAt C d (γ r) (γ (r + 1)) C' d' (γ' r) (γ' (r + 1)) f m) :
    IsSubquotHIsoAt C d (fun _ => ⊤) (γ (r + 1)) C' d' (fun _ => ⊤) (γ' (r + 1)) f n := by
  refine ⟨?_, ?_⟩
  · clear hGm
    rintro x - hx ⟨y', -, hy'⟩
    have hxr : IsRelCycleAt C d (γ r) n x := by
      rcases n with _ | m
      · trivial
      · exact hmono r m hx
    obtain ⟨y1, -, hy1⟩ := hQn.1 x trivial hxr ⟨y', trivial, hmono' r n hy'⟩
    set u := x - d n y1 with hu
    set v' := y' - f (n + 1) y1 with hv'
    have hfu : f n u - d' n v' = f n x - d' n y' := by
      rw [hu, hv', map_sub, map_sub, hf]; abel
    have hdv' : d' n v' ∈ γ' r n := by
      have h1 : f n u ∈ γ' r n := hfγ r n u hy1
      have h2 : f n u - d' n v' ∈ γ' r n := by rw [hfu]; exact hmono' r n hy'
      have := sub_mem h1 h2
      simpa using this
    obtain ⟨w, -, hw, y'', -, hy''⟩ := hQn1.2 v' trivial hdv'
    have hw' : d n w ∈ γ r n := hw
    set t' := v' - f (n + 1) w - d' (n + 1) y'' with ht'
    have hrel : IsRelCycleAt C d (γ (r + 1)) n (u - d n w) := by
      rcases n with _ | m
      · trivial
      · show d m (u - d (m + 1) w) ∈ γ (r + 1) m
        rw [hu, map_sub, map_sub, hcc, hcc, sub_zero, sub_zero]; exact hx
    have hft : f n (u - d n w) - d' n t' ∈ γ' (r + 1) n := by
      have : f n (u - d n w) - d' n t' = f n u - d' n v' := by
        rw [ht', map_sub, map_sub, map_sub, map_sub, hcc', hf n w]; abel
      rw [this, hfu]; exact hy'
    obtain ⟨s, -, hs⟩ := hG.1 (u - d n w) (sub_mem hy1 hw') hrel ⟨t', hy'', hft⟩
    refine ⟨y1 + w + s, trivial, ?_⟩
    have : x - d n (y1 + w + s) = u - d n w - d n s := by rw [hu, map_add, map_add]; abel
    rw [this]; exact hs
  · clear hQn1
    rintro x' - hx'
    have hx'r : IsRelCycleAt C' d' (γ' r) n x' := by
      rcases n with _ | m
      · trivial
      · exact hmono' r m hx'
    obtain ⟨x1, -, hx1, y1', -, he'⟩ := hQn.2 x' trivial hx'r
    -- find x2 with relative cycle mod γ (r+1) and x' - f x2 - d' y1' ∈ γ' r
    have key : ∃ x2 : C n, IsRelCycleAt C d (γ (r + 1)) n x2 ∧
        x' - f n x2 - d' n y1' ∈ γ' r n := by
      rcases n with _ | m
      · exact ⟨x1, trivial, he'⟩
      · have hdx1 : d m x1 ∈ γ r m := hx1
        have hrel : IsRelCycleAt C d (γ (r + 1)) m (d m x1) := by
          rcases m with _ | k
          · trivial
          · show d k (d (k + 1) x1) ∈ γ (r + 1) k
            rw [hcc]; exact AddSubgroup.zero_mem _
        have hfd : f m (d m x1) - d' m (-(x' - f (m + 1) x1 - d' (m + 1) y1')) ∈ γ' (r + 1) m := by
          have : f m (d m x1) - d' m (-(x' - f (m + 1) x1 - d' (m + 1) y1')) = d' m x' := by
            rw [map_neg, map_sub, map_sub, hcc', hf]; abel
          rw [this]; exact hx'
        obtain ⟨s, hs, hds⟩ := (hGm m rfl).1 (d m x1) hdx1 hrel ⟨_, neg_mem he', hfd⟩
        refine ⟨x1 - s, ?_, ?_⟩
        · show d m (x1 - s) ∈ γ (r + 1) m
          rw [map_sub]; exact hds
        · have : x' - f (m + 1) (x1 - s) - d' (m + 1) y1' =
              (x' - f (m + 1) x1 - d' (m + 1) y1') + f (m + 1) s := by rw [map_sub]; abel
          rw [this]; exact add_mem he' (hfγ r _ s hs)
    obtain ⟨x2, hx2, he2⟩ := key
    have he2rel : IsRelCycleAt C' d' (γ' (r + 1)) n (x' - f n x2 - d' n y1') := by
      rcases n with _ | m
      · trivial
      · show d' m (x' - f (m + 1) x2 - d' (m + 1) y1') ∈ γ' (r + 1) m
        rw [map_sub, map_sub, hcc', sub_zero, ← hf]
        exact sub_mem hx' (hfγ (r + 1) m _ hx2)
    obtain ⟨x3, hx3, hx3rel, y3', hy3', hfin⟩ := hG.2 _ he2 he2rel
    refine ⟨x2 + x3, trivial, ?_, y1' + y3', trivial, ?_⟩
    · rcases n with _ | m
      · trivial
      · show d m (x2 + x3) ∈ γ (r + 1) m
        rw [map_add]; exact add_mem hx2 hx3rel
    · have : x' - f n (x2 + x3) - d' n (y1' + y3') =
          x' - f n x2 - d' n y1' - f n x3 - d' n y3' := by rw [map_add, map_add]; abel
      rw [this]; exact hfin

theorem part2a (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' (n + 1) →+ C' n)
    (f : ∀ n, C n →+ C' n) (γ : ℕ → ∀ n, AddSubgroup (C n))
    (γ' : ℕ → ∀ n, AddSubgroup (C' n))
    (hcc : IsChainComplex C d) (hcc' : IsChainComplex C' d') (hf : IsChainMap C d C' d' f)
    (h1 : ∀ n, γ 1 n = ⊤) (h1' : ∀ n, γ' 1 n = ⊤)
    (hmono : ∀ r n, γ (r + 1) n ≤ γ r n) (hmono' : ∀ r n, γ' (r + 1) n ≤ γ' r n)
    (hfγ : ∀ r n (x : C n), x ∈ γ r n → f n x ∈ γ' r n)
    (hG : ∀ r, 1 ≤ r → ∀ n,
      IsSubquotHIsoAt C d (γ r) (γ (r + 1)) C' d' (γ' r) (γ' (r + 1)) f n) :
    ∀ r, 1 ≤ r → ∀ n,
      IsSubquotHIsoAt C d (fun _ => ⊤) (γ r) C' d' (fun _ => ⊤) (γ' r) f n := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro n
    have e1 : γ 1 = fun _ => ⊤ := funext h1
    have e1' : γ' 1 = fun _ => ⊤ := funext h1'
    rw [e1, e1']
    exact ⟨fun _ _ _ _ => ⟨0, trivial, AddSubgroup.mem_top _⟩,
      fun _ _ _ => ⟨0, trivial, by cases n <;> first | trivial | exact AddSubgroup.mem_top _,
        0, trivial, AddSubgroup.mem_top _⟩⟩
  | succ r hr ih =>
    intro n
    exact step_aux C d C' d' f γ γ' hcc hcc' hf hmono hmono' hfγ r n (ih n) (ih (n + 1))
      (hG r hr n) (fun m _ => hG r hr m)

theorem part2b (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' (n + 1) →+ C' n)
    (f : ∀ n, C n →+ C' n) (γ : ℕ → ∀ n, AddSubgroup (C n))
    (γ' : ℕ → ∀ n, AddSubgroup (C' n))
    (hcc : IsChainComplex C d) (hcc' : IsChainComplex C' d') (hf : IsChainMap C d C' d' f)
    (hfγ : ∀ r n (x : C n), x ∈ γ r n → f n x ∈ γ' r n)
    (hQ : ∀ r, 1 ≤ r → ∀ n,
      IsSubquotHIsoAt C d (fun _ => ⊤) (γ r) C' d' (fun _ => ⊤) (γ' r) f n)
    (hc : ∀ r q, 2 ^ q < r → IsSubAcyclicAt C d (γ r) q)
    (hc' : ∀ r q, 2 ^ q < r → IsSubAcyclicAt C' d' (γ' r) q) (q : ℕ) :
    IsSubquotHIsoAt C d (fun _ => ⊤) (fun _ => ⊥) C' d' (fun _ => ⊤) (fun _ => ⊥) f q := by
  set r := 2 ^ q + 1 with hr
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hq : 2 ^ q < r := Nat.lt_succ_self _
  have hqm : ∀ m, q = m + 1 → 2 ^ m < r := by
    intro m hm; subst hm; rw [pow_succ] at hr; have := Nat.one_le_two_pow (n := m); omega
  obtain ⟨hinj, hsurj⟩ := hQ r hr1 q
  refine ⟨?_, ?_⟩
  · rintro x - hx ⟨y', -, hy'⟩
    have hy'0 : f q x - d' q y' = 0 := by simpa using hy'
    have hxr : IsRelCycleAt C d (γ r) q x := by
      rcases q with _ | m
      · trivial
      · have : d m x = 0 := by simpa [IsRelCycleAt] using hx
        show d m x ∈ γ r m
        rw [this]; exact AddSubgroup.zero_mem _
    obtain ⟨y, -, hy⟩ := hinj x trivial hxr ⟨y', trivial, by rw [hy'0]; exact AddSubgroup.zero_mem _⟩
    have hcyc : IsCycleAt C d q (x - d q y) := by
      rcases q with _ | m
      · trivial
      · show d m (x - d (m + 1) y) = 0
        have hx' : d m x = 0 := by simpa [IsRelCycleAt] using hx
        rw [map_sub, hx', hcc, sub_zero]
    obtain ⟨z, -, hz⟩ := hc r q hq _ hy hcyc
    refine ⟨y + z, trivial, ?_⟩
    rw [map_add, hz]
    simp
  · rintro x' - hx'
    have hx'0 : IsCycleAt C' d' q x' := by
      rcases q with _ | m
      · trivial
      · show d' m x' = 0
        simpa [IsRelCycleAt] using hx'
    have hx'r : IsRelCycleAt C' d' (γ' r) q x' := by
      rcases q with _ | m
      · trivial
      · have : d' m x' = 0 := hx'0
        show d' m x' ∈ γ' r m
        rw [this]; exact AddSubgroup.zero_mem _
    obtain ⟨x1, -, hx1, y1', -, he⟩ := hsurj x' trivial hx'r
    -- make x1 an honest cycle
    have key : ∃ x0 : C q, IsCycleAt C d q x0 ∧ x' - f q x0 - d' q y1' ∈ γ' r q := by
      rcases q with _ | m
      · exact ⟨x1, trivial, he⟩
      · have hdx1 : d m x1 ∈ γ r m := hx1
        have hcyc : IsCycleAt C d m (d m x1) := by
          rcases m with _ | k
          · trivial
          · exact hcc k x1
        obtain ⟨z, hzK, hz⟩ := hc r m (hqm m rfl) _ hdx1 hcyc
        refine ⟨x1 - z, ?_, ?_⟩
        · show d m (x1 - z) = 0
          rw [map_sub, hz, sub_self]
        · have : x' - f (m + 1) (x1 - z) - d' (m + 1) y1' =
              (x' - f (m + 1) x1 - d' (m + 1) y1') + f (m + 1) z := by rw [map_sub]; abel
          rw [this]; exact add_mem he (hfγ r _ z hzK)
    obtain ⟨x0, hx0, he0⟩ := key
    have hcyc' : IsCycleAt C' d' q (x' - f q x0 - d' q y1') := by
      rcases q with _ | m
      · trivial
      · show d' m (x' - f (m + 1) x0 - d' (m + 1) y1') = 0
        have a1 : d' m x' = 0 := hx'0
        have a2 : d m x0 = 0 := hx0
        rw [map_sub, map_sub, hcc', ← hf, a1, a2]; simp
    obtain ⟨u, -, hu⟩ := hc' r q hq _ he0 hcyc'
    refine ⟨x0, trivial, ?_, y1' + u, trivial, ?_⟩
    · rcases q with _ | m
      · trivial
      · show d m x0 ∈ (⊥ : AddSubgroup (C m))
        have a2 : d m x0 = 0 := hx0
        rw [a2]; exact AddSubgroup.zero_mem _
    · rw [map_add, hu]
      simp

theorem all_aux : type_of% @main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ dh dv B _ dB ε c hdh hdv hcomm hε hrow hcol
    exact part1 dh dv hdh hdv hcomm B dB ε c hε hrow hcol
  · intro C _ d C' _ d' f γ γ' hcc hcc' hf h1 h1' hm hm' _ _ hfγ hG
    have hQ := part2a C d C' d' f γ γ' hcc hcc' hf h1 h1' hm hm' hfγ hG
    exact ⟨hQ, fun hc hc' q => part2b C d C' d' f γ γ' hcc hcc' hf hfγ hQ hc hc' q⟩
  · intro C _ d γ hcc _ hc q r hqr
    refine stab_aux C d (γ r) hcc q (hc r q hqr) (fun m hm => hc r m ?_)
    subst hm; rw [pow_succ] at hqr; have := Nat.one_le_two_pow (n := m); omega

end OMA.S_mo_468605

theorem OMA.solution : type_of% @OMA.S_mo_468605.main := OMA.S_mo_468605.all_aux
