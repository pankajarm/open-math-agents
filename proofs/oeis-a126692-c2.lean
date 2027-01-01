import OMAStatements.S_oeis_a126692_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a126692_c2

private theorem avoid5 (n p : Nat) (hn : 5 ∣ n) (hb : 10 < n)
    (hp : p.Prime) (hq : (n-p).Prime) : ¬ 5 ∣ p := by
  intro hd
  have ht : p = 5 := by
    by_cases h : p ≤ 5
    · have := hp.two_le
      omega
    · exact False.elim ((Nat.prime_def_lt'.mp hp).2 5 (by decide) (by omega) hd)
  exact (Nat.prime_def_lt'.mp hq).2 5 (by decide) (by omega) (by omega)

private theorem residue (k p : Nat) (hk : 0 < k) (hr : run (30*k+10) p 4) :
    p % 30 = 11 := by
  have h5 (i : Nat) (hi : i < 4) := avoid5 _ _ (by omega : 5 ∣ 30*k+10)
    (by omega) (hr i hi).1 (hr i hi).2
  have a := h5 0 (by decide)
  have b := h5 1 (by decide)
  have c := h5 2 (by decide)
  have d := h5 3 (by decide)
  have hlast := (hr 3 (by decide)).2.two_le
  have hleft := (Nat.prime_def_lt'.mp (hr 1 (by decide)).1).2
  have hright := (Nat.prime_def_lt'.mp (hr 1 (by decide)).2).2
  have h2 := hleft 2 (by decide) (by omega)
  have h3 := hleft 3 (by decide) (by omega)
  have h3' := hright 3 (by decide) (by omega)
  have hm : p%5 = 1 := by
    have f : ∀ i : Fin 5, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by decide
    have r := f ⟨p%5,by omega⟩
    change p%5=0 ∨ p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 at r
    rcases r with r|r|r|r|r
    · exact False.elim (a (by omega))
    · exact r
    · exact False.elim (d (by omega))
    · exact False.elim (c (by omega))
    · exact False.elim (b (by omega))
  have hn : p%3 = 2 := by
    have r : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
    rcases r with r|r|r
    · exact False.elim (h3 (by omega))
    · exact False.elim (h3' (by omega))
    · exact r
  have ho : p%2 = 1 := by omega
  have residues : ∀ r : Fin 30, r.val%5=1 → r.val%3=2 → r.val%2=1 → r.val=11 := by decide
  apply residues ⟨p%30,by omega⟩
  · exact (Nat.mod_mod_of_dvd p (show 5 ∣ 30 by decide)).trans hm
  · exact (Nat.mod_mod_of_dvd p (show 3 ∣ 30 by decide)).trans hn
  · exact (Nat.mod_mod_of_dvd p (show 2 ∣ 30 by decide)).trans ho

private def witness : Nat → Nat × Nat
  | 0 => (0,23)
  | 1 => (0,7)
  | 2 => (1,7)
  | 3 => (3,7)
  | 4 => (0,11)
  | 5 => (0,7)
  | 6 => (2,7)
  | 7 => (0,13)
  | 8 => (0,7)
  | 9 => (1,7)
  | 10 => (3,7)
  | 11 => (0,11)
  | 12 => (0,7)
  | 13 => (2,7)
  | 14 => (1,19)
  | 15 => (0,7)
  | 16 => (1,7)
  | 17 => (3,7)
  | 18 => (0,19)
  | 19 => (0,7)
  | 20 => (2,7)
  | 21 => (3,11)
  | 22 => (0,7)
  | 23 => (1,7)
  | 24 => (3,7)
  | 25 => (1,13)
  | 26 => (0,7)
  | 27 => (2,7)
  | 28 => (1,11)
  | 29 => (0,7)
  | 30 => (1,7)
  | 31 => (3,7)
  | 32 => (3,23)
  | _ => (0,1)

private theorem cert : ∀ k : Fin 33,
    let j := (witness k.val).1
    let d := (witness k.val).2
    let x := 30*k.val+11+6*j
    j < 4 ∧ 2 ≤ d ∧ ((d < x ∧ d ∣ x) ∨ (d < 1000-x ∧ d ∣ 1000-x)) := by
  decide +kernel

private theorem small (n : Nat) (hn : n ≤ 1000) (h : 2 ≤ n)
    (ht : ∀ d : Fin 32, 2 ≤ d.val → d.val < n → ¬ d.val ∣ n) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h,fun m hm hs => ?_⟩
  have hb : Nat.sqrt n < 32 := Nat.sqrt_lt.mpr (by omega)
  exact ht ⟨m,by omega⟩ hm (Nat.lt_of_le_of_lt hs (Nat.sqrt_lt_self h))

theorem OMA.solution : type_of% @OMA.S_oeis_a126692_c2.main := by
  refine ⟨residue,?_,?_,?_,?_⟩
  · intro k p hk hr
    have he := residue k p hk (fun j hj => hr j (by omega))
    obtain ⟨hp,hq⟩ := hr 4 (by decide)
    exact avoid5 _ _ (by omega : 5 ∣ 30*k+10) (by omega) hp hq (by omega)
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide +kernel
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> constructor <;>
      apply small <;> decide +kernel
  · intro p hr
    have he := residue 33 p (by decide) hr
    have hb := (hr 3 (by decide)).2.two_le
    let k : Fin 33 := ⟨p/30, by omega⟩
    have e : p = 30*k.val+11 := by unfold k; simp; omega
    rw [e] at hr
    obtain ⟨hj,hd,hf⟩ := cert k
    obtain ⟨hp,hq⟩ := hr _ hj
    rcases hf with ⟨hlt,dvd⟩|⟨hlt,dvd⟩
    · exact (Nat.prime_def_lt'.mp hp).2 _ hd hlt dvd
    · exact (Nat.prime_def_lt'.mp hq).2 _ hd hlt dvd
