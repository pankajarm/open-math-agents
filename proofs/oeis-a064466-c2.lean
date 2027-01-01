import OMAStatements.S_oeis_a064466_c2
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a064466_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a064466_c2.main := by
  classical
  have odd : ∀ p : Nat, p.Prime → p ≠ 2 → p%2 = 1 := by
    intro p hp h2
    have le := hp.two_le
    have nd := (Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega)
    by_contra hn
    exact nd (Nat.dvd_of_mod_eq_zero (by omega))
  have stays : ∀ x y, valid x → step x y → valid y := by
    rintro x y ⟨h6,he,_⟩ ⟨lt,p,q,r,hp,hq,hr,eq,eq'⟩
    have po : p%2 = 1 := by
      apply odd p hp
      intro h
      have := odd q hq (by omega)
      omega
    have q2 := hq.two_le
    have ro := odd r hr (by omega)
    exact ⟨by omega, by omega, p, r, hp, hr, eq'⟩
  have succ : ∀ x, valid x → ∃ y, first x y ∧ valid y := by
    intro x hx
    obtain ⟨p,q,hp,hq,eq⟩ := hx.2.2
    obtain ⟨r,lt,hr⟩ := Nat.exists_infinite_primes (q+1)
    have e : ∃ y, step x y :=
      ⟨p+r, by omega, p, q, r, hp, hq, hr, eq, rfl⟩
    exact ⟨Nat.find e, ⟨Nat.find_spec e, fun _ h => Nat.find_min' e h⟩,
      stays _ _ hx (Nat.find_spec e)⟩
  constructor
  · let nxt : {x // valid x} → {x // valid x} := fun x =>
      ⟨Classical.choose (succ x.val x.property),
       (Classical.choose_spec (succ x.val x.property)).2⟩
    have init : valid 6 := ⟨by decide, by decide, 3,3,by decide,by decide,rfl⟩
    let u : Nat → {x // valid x} := Nat.rec ⟨6,init⟩ (fun _ x => nxt x)
    refine ⟨fun n => (u n).val, rfl, fun n => ⟨(u n).property, ?_⟩⟩
    exact (Classical.choose_spec (succ _ (u n).property)).1
  intro x y hx hf
  have hy := stays _ _ hx hf.1
  have xe := hx.2.1
  have ye := hy.2.1
  have lt := hf.1.1
  refine ⟨hy, by omega, ?_, ?_⟩
  · intro h
    obtain ⟨p,q,r,hp,hq,hr,hx',hy'⟩ := hf.1.2
    exact ⟨p,q,hp,hq,by rwa [show q+2=r by omega],hx'⟩
  · rintro ⟨p,q,hp,hq,hr,h⟩
    have ub := hf.2 (x+2) ⟨by omega,p,q,q+2,hp,hq,hr,h,by omega⟩
    omega
