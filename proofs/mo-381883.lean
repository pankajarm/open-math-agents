import OMAStatements.S_mo_381883
import Mathlib.Tactic.NormNum

open OMA.S_mo_381883 Cardinal

private lemma aleph_lt_alephOmega (n : ℕ) : Cardinal.aleph.{0} n < alephOmega := by
  exact Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)

private lemma aleph0_lt_alephOmega : Cardinal.aleph0.{0} < alephOmega := by
  simpa using aleph_lt_alephOmega 0

private lemma aleph0_le_alephOmega : Cardinal.aleph0.{0} ≤ alephOmega :=
  aleph0_lt_alephOmega.le

private lemma alephOmega_eq_iSup : alephOmega = ⨆ n : ℕ, Cardinal.aleph.{0} n := by
  rw [alephOmega, ← Ordinal.iSup_natCast]
  exact Cardinal.isNormal_aleph.map_iSup Ordinal.bddAbove_of_small

private lemma exists_lt_aleph_of_lt_alephOmega {c : Cardinal.{0}} (hc : c < alephOmega) :
    ∃ n : ℕ, c < Cardinal.aleph.{0} n := by
  rw [alephOmega_eq_iSup] at hc
  by_contra h
  push_neg at h
  exact not_lt_of_ge (ciSup_le' h) hc

private lemma alephOmega_eq_sum : alephOmega = Cardinal.sum (fun n : ℕ => Cardinal.aleph.{0} n) := by
  apply le_antisymm
  · rw [alephOmega_eq_iSup]
    exact ciSup_le' fun n => Cardinal.le_sum (fun m : ℕ => Cardinal.aleph.{0} m) n
  · calc Cardinal.sum (fun n : ℕ => Cardinal.aleph.{0} n)
        ≤ Cardinal.sum (fun _ : ℕ => alephOmega) :=
          Cardinal.sum_le_sum _ _ fun n => (aleph_lt_alephOmega n).le
      _ = Cardinal.aleph0.{0} * alephOmega := by simp [Cardinal.sum_const]
      _ = alephOmega := Cardinal.mul_eq_right aleph0_le_alephOmega aleph0_le_alephOmega Cardinal.aleph0_ne_zero

private lemma power_alephOmega_eq_prod :
    (2 : Cardinal.{0}) ^ alephOmega = Cardinal.prod (fun n : ℕ => (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} n) := by
  conv_lhs => rw [alephOmega_eq_sum]
  exact Cardinal.power_sum 2 (fun n : ℕ => Cardinal.aleph.{0} n)

private lemma power_alephOmega_eq_pow_aleph0 (hsl : Cardinal.IsStrongLimit alephOmega) :
    (2 : Cardinal.{0}) ^ alephOmega = alephOmega ^ Cardinal.aleph0.{0} := by
  apply le_antisymm
  · rw [power_alephOmega_eq_prod]
    calc Cardinal.prod (fun n : ℕ => (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} n)
        ≤ Cardinal.prod (fun _ : ℕ => alephOmega) :=
          Cardinal.prod_le_prod _ _ fun n => (hsl.2 (aleph_lt_alephOmega n)).le
      _ = alephOmega ^ Cardinal.aleph0.{0} := by
          simp [Cardinal.prod_const, Cardinal.mk_nat]
  · calc alephOmega ^ Cardinal.aleph0.{0}
        ≤ ((2 : Cardinal.{0}) ^ alephOmega) ^ Cardinal.aleph0.{0} :=
          Cardinal.power_le_power_right (Cardinal.cantor alephOmega).le
      _ = (2 : Cardinal.{0}) ^ (alephOmega * Cardinal.aleph0.{0}) := Cardinal.power_mul.symm
      _ = (2 : Cardinal.{0}) ^ alephOmega := by
          rw [Cardinal.mul_eq_left aleph0_le_alephOmega aleph0_le_alephOmega Cardinal.aleph0_ne_zero]

theorem OMA.solution : type_of% @OMA.S_mo_381883.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: cofinality and strong limit characterization
    constructor
    · apply le_antisymm
      · rw [alephOmega, Cardinal.ord_aleph, ← Ordinal.iSup_natCast,
            Ordinal.isNormal_omega.map_iSup Ordinal.bddAbove_of_small]
        calc (⨆ n : ℕ, Ordinal.omega (n : Ordinal.{0})).cof
            ≤ Cardinal.mk ℕ := Ordinal.cof_iSup_le (fun n =>
              (Ordinal.omega_lt_omega.mpr (by exact_mod_cast Nat.lt_succ_self n)).trans_le
                (le_ciSup Ordinal.bddAbove_of_small (n + 1)))
          _ = Cardinal.aleph0.{0} := Cardinal.mk_nat
      · exact Ordinal.aleph0_le_cof.mpr (Cardinal.isSuccLimit_ord aleph0_le_alephOmega)
    · constructor
      · intro hsl n
        exact hsl.2 (aleph_lt_alephOmega n)
      · intro h
        refine ⟨(aleph_lt_alephOmega 0).ne_bot, fun c hc => ?_⟩
        obtain ⟨n, hn⟩ := exists_lt_aleph_of_lt_alephOmega hc
        exact (Cardinal.power_le_power_left (by norm_num) hn.le).trans_lt (h n)
  · -- Part 2: König's theorem lower bound
    constructor
    · exact Cardinal.lt_cof_power aleph0_le_alephOmega (by norm_num)
    · rw [← Order.succ_eq_add_one, Cardinal.aleph_succ]
      exact Order.succ_le_of_lt (Cardinal.cantor alephOmega)
  · -- Part 3: Bukovský-Tarski singular cardinal reduction
    refine ⟨power_alephOmega_eq_prod, fun hsl => ?_⟩
    have hpow := power_alephOmega_eq_pow_aleph0 hsl
    refine ⟨hpow, ?_⟩
    apply le_antisymm
    · rw [← hpow, power_alephOmega_eq_prod]
      have hex : ∀ n : ℕ, ∃ m : ℕ, (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} n ≤ Cardinal.aleph.{0} m := by
        intro n
        obtain ⟨m, hm⟩ := exists_lt_aleph_of_lt_alephOmega (hsl.2 (aleph_lt_alephOmega n))
        exact ⟨m, hm.le⟩
      choose f hf using hex
      let g : ℕ → ℕ := Nat.rec (f 0) (fun n acc => max (acc + 1) (f (n + 1)))
      have hg_mono : StrictMono g := by
        apply strictMono_nat_of_lt_succ
        intro n
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have hg_le : ∀ n : ℕ, (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} n ≤ Cardinal.aleph.{0} (Nat.cast (g n) : Ordinal.{0}) := by
        intro n
        cases n with
        | zero => exact hf 0
        | succ k =>
          exact (hf (k + 1)).trans (Cardinal.aleph_le_aleph.mpr (by exact_mod_cast le_max_right _ _))
      calc Cardinal.prod (fun n : ℕ => (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} n)
          ≤ Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} (Nat.cast (g n) : Ordinal.{0})) :=
            Cardinal.prod_le_prod _ _ hg_le
        _ ≤ Cardinal.prod (fun m : ℕ => Cardinal.aleph.{0} m) := by
            classical
            let A : ℕ → Type 0 := fun m => (Cardinal.aleph.{0} m).out
            have hA : ∀ m, Cardinal.mk (A m) = Cardinal.aleph.{0} m := fun m => Cardinal.mk_out _
            have hne : ∀ m, Nonempty (A m) := fun m => by
              rw [← Cardinal.mk_ne_zero_iff, hA]
              exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_aleph m)).ne'
            have h1 : Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} (Nat.cast (g n) : Ordinal.{0})) =
                Cardinal.mk (∀ n : ℕ, A (g n)) := by
              rw [Cardinal.mk_pi]; simp [hA]
            have h2 : Cardinal.prod (fun m : ℕ => Cardinal.aleph.{0} m) =
                Cardinal.mk (∀ m : ℕ, A m) := by
              rw [Cardinal.mk_pi]; simp [hA]
            rw [h1, h2]
            let emb : (∀ n : ℕ, A (g n)) → (∀ m : ℕ, A m) := fun x m =>
              if h : ∃ n, g n = m then h.choose_spec ▸ x h.choose else (hne m).some
            refine Cardinal.mk_le_of_injective (f := emb) ?_
            intro x y hxy
            funext n
            have hm := congrFun hxy (g n)
            have hex : ∃ k, g k = g n := ⟨n, rfl⟩
            have hch : hex.choose = n := hg_mono.injective hex.choose_spec
            simp only [emb, dif_pos hex] at hm
            have hcast : ∀ {a b : ℕ} (h : a = b) (u v : A a),
                (h ▸ u : A b) = (h ▸ v : A b) → u = v := by
              rintro a _ rfl u v h; exact h
            have hm' := hcast hex.choose_spec (x hex.choose) (y hex.choose) hm
            rwa [hch] at hm'
    · calc Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n)
          ≤ Cardinal.prod (fun _ : ℕ => alephOmega) :=
            Cardinal.prod_le_prod _ _ fun n => (aleph_lt_alephOmega n).le
        _ = alephOmega ^ Cardinal.aleph0.{0} := by
            simp [Cardinal.prod_const]
  · -- Part 4: PCF-free covering bound
    intro hsl 𝒞 h𝒞_small h𝒞_cov
    have hpow := power_alephOmega_eq_pow_aleph0 hsl
    have hIio_mk : Cardinal.mk (Set.Iio alephOmega.ord) = Cardinal.lift.{1, 0} alephOmega := by
      rw [Ordinal.mk_Iio_ordinal, Cardinal.card_ord]
    have hfun_mk : Cardinal.mk (ℕ → Set.Iio alephOmega.ord) = Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ alephOmega) := by
      simp [Cardinal.mk_pi, Cardinal.prod_const, hIio_mk, hpow]
    rw [← hfun_mk]
    have hinj : Cardinal.mk (ℕ → Set.Iio alephOmega.ord) ≤
        Cardinal.mk (Σ S : 𝒞, (ℕ → (S.1 : Set (Set.Iio alephOmega.ord)))) := by
      have hchoice : ∀ f : ℕ → Set.Iio alephOmega.ord,
          ∃ S : 𝒞, ∀ n : ℕ, f n ∈ S.1 := by
        intro f
        obtain ⟨S, hS, hsub⟩ := h𝒞_cov f
        exact ⟨⟨S, hS⟩, fun n => hsub ⟨n, rfl⟩⟩
      choose φ hφ using hchoice
      refine Cardinal.mk_le_of_injective (f := fun f => ⟨φ f, fun n => ⟨f n, hφ f n⟩⟩) ?_
      intro f1 f2 h
      funext n
      exact congrArg (fun p : Σ S : 𝒞, (ℕ → S.1) => (p.2 n).1) h
    have hterm : ∀ S : 𝒞, Cardinal.mk (ℕ → (S.1 : Set (Set.Iio alephOmega.ord))) ≤
        Cardinal.lift.{1, 0} alephOmega := by
      intro S
      have hS := h𝒞_small S.1 S.2
      obtain ⟨c, hc⟩ := Cardinal.lt_lift_iff.mp hS
      have hmk : Cardinal.mk (ℕ → (S.1 : Set (Set.Iio alephOmega.ord))) =
          Cardinal.lift.{1, 0} (c ^ Cardinal.aleph0.{0}) := by
        simp [Cardinal.mk_pi, Cardinal.prod_const, ← hc.2]
      rw [hmk, Cardinal.lift_le]
      let d := max c Cardinal.aleph0.{0}
      have hd : d < alephOmega := max_lt hc.1 aleph0_lt_alephOmega
      calc c ^ Cardinal.aleph0.{0}
          ≤ d ^ Cardinal.aleph0.{0} := Cardinal.power_le_power_right (le_max_left _ _)
        _ ≤ d ^ d := Cardinal.power_le_power_left
            (lt_of_lt_of_le Cardinal.aleph0_pos (le_max_right _ _)).ne' (le_max_right _ _)
        _ ≤ ((2 : Cardinal.{0}) ^ d) ^ d := Cardinal.power_le_power_right (Cardinal.cantor d).le
        _ = (2 : Cardinal.{0}) ^ (d * d) := Cardinal.power_mul.symm
        _ = (2 : Cardinal.{0}) ^ d := by rw [Cardinal.mul_eq_self (le_max_right _ _)]
        _ ≤ alephOmega := (hsl.2 hd).le
    calc Cardinal.mk (ℕ → Set.Iio alephOmega.ord)
        ≤ Cardinal.mk (Σ S : 𝒞, (ℕ → (S.1 : Set (Set.Iio alephOmega.ord)))) := hinj
      _ = Cardinal.sum (fun S : 𝒞 => Cardinal.mk (ℕ → (S.1 : Set (Set.Iio alephOmega.ord)))) :=
          Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : 𝒞 => Cardinal.lift.{1, 0} alephOmega) :=
          Cardinal.sum_le_sum _ _ hterm
      _ = Cardinal.mk 𝒞 * Cardinal.lift.{1, 0} alephOmega := by simp [Cardinal.sum_const]
      _ ≤ max (Cardinal.mk 𝒞) (Cardinal.lift.{1, 0} alephOmega) := by
          have hge : Cardinal.aleph0.{1} ≤ Cardinal.lift.{1, 0} alephOmega := by
            rw [← Cardinal.lift_aleph0.{1, 0}]
            exact Cardinal.lift_le.mpr aleph0_le_alephOmega
          exact Cardinal.mul_le_max_of_aleph0_le_right hge
  · -- Part 5: Tame-forcing nice-name bound
    intro P _ κ hκ hP hant
    have hIio_mk : Cardinal.mk (Set.Iio alephOmega.ord) = Cardinal.lift.{1, 0} alephOmega := by
      rw [Ordinal.mk_Iio_ordinal, Cardinal.card_ord]
    have h2_ge : Cardinal.aleph0.{0} ≤ (2 : Cardinal.{0}) ^ alephOmega :=
      aleph0_le_alephOmega.trans (Cardinal.cantor alephOmega).le
    have hA_bound : Cardinal.lift.{1, 0} (Cardinal.mk { A : Set P // IsForcingAntichain A }) ≤
        Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ alephOmega) := by
      have hinj : Cardinal.lift.{1, 0} (Cardinal.mk { A : Set P // IsForcingAntichain A }) ≤
          Cardinal.mk (Set.Iio alephOmega.ord → Option P) := by
        rw [← Cardinal.mk_uLift]
        have hsurj : ∀ A : { A : Set P // IsForcingAntichain A },
            ∃ g : Set.Iio alephOmega.ord → Option P,
              ∀ p : P, p ∈ A.1 ↔ ∃ α, g α = some p := by
          intro A
          have hle : Cardinal.mk (ULift.{1, 0} A.1) ≤ Cardinal.mk (Set.Iio alephOmega.ord) := by
            rw [Cardinal.mk_uLift, hIio_mk, Cardinal.lift_le]
            exact (hant A.1 A.2).trans hκ
          by_cases hne : Nonempty A.1
          · obtain ⟨⟨e, he_inj⟩⟩ := hle
            haveI : Nonempty (ULift.{1, 0} A.1) := ⟨ULift.up hne.some⟩
            let s : Set.Iio alephOmega.ord → ULift.{1, 0} A.1 := Function.invFun e
            have hs : Function.Surjective s := (Function.leftInverse_invFun he_inj).surjective
            refine ⟨fun α => some (s α).down.1, fun p => ?_⟩
            constructor
            · intro hp
              obtain ⟨α, hα⟩ := hs (ULift.up ⟨p, hp⟩)
              exact ⟨α, by simp [hα]⟩
            · rintro ⟨α, hα⟩
              injection hα with hα'
              rw [← hα']
              exact (s α).down.2
          · refine ⟨fun _ => none, fun p => ?_⟩
            constructor
            · intro hp; exact absurd ⟨⟨p, hp⟩⟩ hne
            · rintro ⟨_, h⟩; cases h
        choose g hg using hsurj
        refine Cardinal.mk_le_of_injective (f := fun A : ULift.{1, 0} { A : Set P // IsForcingAntichain A } => g A.down) ?_
        intro A1 A2 h
        apply ULift.ext
        apply Subtype.ext
        ext p
        dsimp only at h
        rw [hg A1.down p, hg A2.down p, h]
      calc Cardinal.lift.{1, 0} (Cardinal.mk { A : Set P // IsForcingAntichain A })
          ≤ Cardinal.mk (Set.Iio alephOmega.ord → Option P) := hinj
        _ = Cardinal.lift.{1, 0} (Cardinal.mk (Option P)) ^ Cardinal.mk (Set.Iio alephOmega.ord) := by
            simp [Cardinal.mk_pi, Cardinal.prod_const]
        _ = Cardinal.lift.{1, 0} ((Cardinal.mk P + 1) ^ alephOmega) := by
            rw [Cardinal.mk_option, hIio_mk, Cardinal.lift_power]
        _ ≤ Cardinal.lift.{1, 0} (((2 : Cardinal.{0}) ^ alephOmega) ^ alephOmega) := by
            rw [Cardinal.lift_le]
            apply Cardinal.power_le_power_right
            calc Cardinal.mk P + 1
                ≤ (2 : Cardinal.{0}) ^ alephOmega + 1 := add_le_add hP le_rfl
              _ = (2 : Cardinal.{0}) ^ alephOmega :=
                  Cardinal.add_eq_left h2_ge (Cardinal.one_le_aleph0.trans h2_ge)
        _ = Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ alephOmega) := by
            rw [← Cardinal.power_mul, Cardinal.mul_eq_self aleph0_le_alephOmega]
    calc Cardinal.mk (NiceName P)
        = Cardinal.lift.{1, 0} (Cardinal.mk { A : Set P // IsForcingAntichain A }) ^
            Cardinal.mk (Set.Iio alephOmega.ord) := by
          simp [NiceName, Cardinal.mk_pi, Cardinal.prod_const]
      _ ≤ (Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ alephOmega)) ^ Cardinal.lift.{1, 0} alephOmega := by
          rw [hIio_mk]
          exact Cardinal.power_le_power_right hA_bound
      _ = Cardinal.lift.{1, 0} (((2 : Cardinal.{0}) ^ alephOmega) ^ alephOmega) :=
          (Cardinal.lift_power _ _).symm
      _ = Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ alephOmega) := by
          rw [← Cardinal.power_mul, Cardinal.mul_eq_self aleph0_le_alephOmega]
