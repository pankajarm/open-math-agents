import OMAStatements.S_oeis_a214028_c2
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

open OMA.S_oeis_a214028_c2

private def agrees (m i j : Nat) :=
  pell i ≡ pell j [MOD m] ∧ pell (i+1) ≡ pell (j+1) [MOD m]

private lemma back {m i j : Nat} (h : agrees m (i+1) (j+1)) : agrees m i j := by
  refine ⟨?_,h.1⟩
  have hh := h.2
  rw [pell,pell] at hh
  exact (h.1.mul_left 2).add_left_cancel hh

private lemma descend {m i t : Nat} (h : agrees m i (i+t)) : agrees m 0 t := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.succ_add] at h
    exact ih (back h)

private lemma advance {m t : Nat} (h : agrees m 0 t) (i : Nat) : agrees m i (i+t) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.succ_add]
    refine ⟨ih.2,?_⟩
    rw [pell,pell]
    exact (ih.2.mul_left 2).add ih.1

private lemma collision (m : Nat) (hm : 0 < m) : ∃ t, period m t := by
  classical
  let f : Fin (m*m+1) → Fin m × Fin m := fun i =>
    (⟨pell i.val % m,Nat.mod_lt _ hm⟩, ⟨pell (i.val+1) % m,Nat.mod_lt _ hm⟩)
  have collide : ∃ i j, f i = f j ∧ i.val < j.val := by
    by_contra no
    have inj : Function.Injective f := by
      intro i j e
      apply Fin.ext
      have a : ¬i.val < j.val := fun lt => no ⟨i,j,e,lt⟩
      have b : ¬j.val < i.val := fun lt => no ⟨j,i,e.symm,lt⟩
      omega
    have := Fintype.card_le_of_injective _ inj
    simp at this
  obtain ⟨i,j,eq,lt⟩ := collide
  have both : agrees m i.val j.val :=
    ⟨congrArg (fun z : Fin m × Fin m => z.1.val) eq,
      congrArg (fun z : Fin m × Fin m => z.2.val) eq⟩
  let t := j.val - i.val
  have a : agrees m i.val (i.val+t) := by
    rw [show i.val+t=j.val by unfold t; omega]
    exact both
  exact ⟨t,by unfold t; omega,fun k => ((advance (descend a) k).1).symm⟩

private lemma cop (r : Nat) : Nat.Coprime (pell (r+1)) (pell r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    unfold Nat.Coprime
    rw [pell,Nat.add_comm,Nat.gcd_add_mul_right_left]
    exact ih.symm

private lemma addition (r k : Nat) :
    pell (r+(k+1)) = pell (r+1) * pell (k+1) + pell r * pell k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [pell]
    | 1 =>
      rw [show r+(1+1) = r+2 by omega, pell]
      simp [pell, Nat.mul_comm]
    | j+2 =>
      have a := ih j (by omega)
      have b := ih (j+1) (by omega)
      rw [show r+(j+2+1) = r+(j+1)+2 by omega, pell]
      rw [show r+(j+1)+1 = r+(j+1+1) by omega, b,a]
      have three : pell (j+2+1) = 2*pell (j+2) + pell (j+1) := by
        rw [show j+2+1=j+1+2 by omega,pell]
      have two : pell (j+2) = 2*pell (j+1) + pell j := by rw [pell]
      rw [three,two]
      ring

private lemma shift {m r : Nat} (h : m ∣ pell r) (k : Nat) :
    m ∣ pell (r+k) ↔ m ∣ pell k := by
  cases k with
  | zero => simp [pell,h]
  | succ k =>
    rw [addition, ← Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd h (pell k))]
    have cp : Nat.Coprime m (pell (r+1)) := ((cop r).coprime_dvd_right h).symm
    exact ⟨fun e => cp.dvd_of_dvd_mul_left e,fun e => Nat.dvd_mul_left_of_dvd e _⟩

private lemma spacing {m r : Nat} (h : m ∣ pell r) (pos : 0 < r)
    (small : ∀ k, 0 < k → m ∣ pell k → r ≤ k) (k : Nat) : m ∣ pell k ↔ r ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k = 0
    · simp [e,pell]
    by_cases lt : k < r
    · constructor
      · intro a
        have := small k (by omega) a
        omega
      · intro a
        have := Nat.le_of_dvd (by omega : 0 < k) a
        omega
    have hk : r+(k-r)=k := by omega
    have reduce := shift h (k-r)
    rw [hk] at reduce
    have sub : r ∣ k-r ↔ r ∣ k := by
      have eq := Nat.dvd_add_iff_right (n:=k-r) (Nat.dvd_refl r)
      rw [hk] at eq
      exact eq
    exact reduce.trans ((ih (k-r) (by omega)).trans sub)

theorem OMA.solution : type_of% @OMA.S_oeis_a214028_c2.main := by
  classical
  intro m hm
  have per := collision m hm
  let t := Nat.find per
  have pt : period m t := Nat.find_spec per
  have tz : m ∣ pell t := by
    have e := pt.2 0
    rw [Nat.zero_add, pell, Nat.zero_mod] at e
    exact Nat.dvd_of_mod_eq_zero e
  have zeros : ∃ r, 0 < r ∧ m ∣ pell r := ⟨t,pt.1,tz⟩
  let r := Nat.find zeros
  have hr : 0 < r ∧ m ∣ pell r := Nat.find_spec zeros
  have least : ∀ k, 0 < k → m ∣ pell k → r ≤ k :=
    fun k hk e => Nat.find_min' zeros ⟨hk,e⟩
  have iffZero := spacing hr.2 hr.1 least
  obtain ⟨z,eq⟩ := (iffZero t).mp tz
  have zp : 0 < z := by
    by_contra no
    have e : z = 0 := by omega
    have := pt.1
    rw [e, Nat.mul_zero] at eq
    omega
  refine ⟨r,t,z,hr.1,hr.2,least,pt,fun p hp => Nat.find_min' per hp,iffZero,
    ?_,zp,eq,by rw [eq, Nat.mul_div_cancel _ zp]⟩
  let f : Fin z → {k : Fin t // m ∣ pell k.val} := fun i =>
    ⟨⟨r*i.val, by rw [eq];exact Nat.mul_lt_mul_of_pos_left i.isLt hr.1⟩,
      (iffZero _).mpr (Nat.dvd_mul_right r i.val)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      have k : r*i.val = r*j.val := congrArg (fun k => k.val.val) e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr.1 k)
    · intro y
      obtain ⟨k,ek⟩ := (iffZero _).mp y.property
      have lt : r * k < r * z := by
        have hh : y.val.val < t := y.val.isLt
        omega
      exact ⟨⟨k,Nat.lt_of_mul_lt_mul_left lt⟩, Subtype.ext (Fin.ext ek.symm)⟩
  exact ⟨Equiv.ofBijective f bij,fun _ => rfl⟩
