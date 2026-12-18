import OMAStatements.S_mo_513730
import Mathlib.Tactic.Tauto

namespace OMA_mo_513730

open OMA.S_mo_513730

private lemma cm_inv_unique {G : Type} (M : CMGroup G) {a b : G} (h : M.mul a b = M.one) :
    M.inv a = b := by
  calc M.inv a = M.mul (M.inv a) M.one := (M.mul_one _).symm
    _ = M.mul (M.inv a) (M.mul a b) := by rw [h]
    _ = M.mul (M.mul (M.inv a) a) b := (M.mul_assoc _ _ _).symm
    _ = M.mul M.one b := by rw [M.inv_mul_cancel]
    _ = b := M.one_mul b

private lemma cm_inv_inv {G : Type} (M : CMGroup G) (a : G) : M.inv (M.inv a) = a :=
  cm_inv_unique M (M.inv_mul_cancel a)

private lemma cm_inv_mul {G : Type} (M : CMGroup G) (a b : G) :
    M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) := by
  apply cm_inv_unique M
  calc M.mul (M.mul a b) (M.mul (M.inv b) (M.inv a))
      = M.mul a (M.mul (M.mul b (M.inv b)) (M.inv a)) := by
          rw [M.mul_assoc, ← M.mul_assoc b]
    _ = M.mul a (M.mul M.one (M.inv a)) := by rw [M.mul_inv_cancel]
    _ = M.mul a (M.inv a) := by rw [M.one_mul]
    _ = M.one := M.mul_inv_cancel a

private lemma cm_inv_conj {G : Type} (M : CMGroup G) : M.inv M.conj = M.conj :=
  cm_inv_unique M M.conj_sq

private lemma reflexSubgroup_isSubgroup {G : Type} (M : CMGroup G) (Φ : G → Prop) :
    IsSubgroup G M (reflexSubgroup G M Φ) := by
  refine ⟨fun x => by rw [M.one_mul], fun a b ha hb x => ?_, fun a ha x => ?_⟩
  · rw [M.mul_assoc]; exact (hb x).trans (ha (M.mul b x))
  · have h := ha (M.mul (M.inv a) x)
    rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at h
    exact h.symm

private lemma rightStab_isSubgroup {G : Type} (M : CMGroup G) (Φ : G → Prop) :
    IsSubgroup G M (rightStab G M Φ) := by
  refine ⟨fun x => by rw [M.mul_one], fun a b ha hb x => ?_, fun a ha x => ?_⟩
  · rw [← M.mul_assoc]; exact (ha x).trans (hb (M.mul x a))
  · have h := ha (M.mul x (M.inv a))
    rw [M.mul_assoc, M.inv_mul_cancel, M.mul_one] at h
    exact h.symm

private lemma part1 (G : Type) (M : CMGroup G) (H Φ : G → Prop) (hΦ : IsCMType G M H Φ) :
    IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
    IsPrimitive G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
    (∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g) ∧
    (∀ g, reflexType G M (reflexType G M Φ) g ↔ Φ g) ∧
    (IsPrimitive G M H Φ ↔ ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ H g) := by
  have hsub := reflexSubgroup_isSubgroup M Φ
  have hrsub := rightStab_isSubgroup M Φ
  have hdbl : ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g := by
    intro g
    constructor
    · intro hg
      have hinv : rightStab G M Φ (M.inv g) := by
        intro x
        have h := hg (M.inv x)
        simp only [reflexType, cm_inv_inv, cm_inv_mul] at h
        exact h
      simpa [cm_inv_inv] using hrsub.2.2 (M.inv g) hinv
    · intro hg x
      have hinv : rightStab G M Φ (M.inv g) := hrsub.2.2 g hg
      simp only [reflexType, cm_inv_mul]
      exact hinv (M.inv x)
  have hcm : IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) := by
    refine ⟨hsub, ?_, ?_, ?_⟩
    · intro hc
      have h0 := hc M.one
      obtain ⟨hor, hnot⟩ := hΦ.2.2.2 M.one
      rcases hor with h1 | h2
      · exact hnot ⟨h1, h0.mp h1⟩
      · exact hnot ⟨h0.mpr h2, h2⟩
    · intro g h hg hh
      have hinv : reflexSubgroup G M Φ (M.inv h) := hsub.2.2 h hh
      simp only [reflexType, cm_inv_mul]
      exact (hinv (M.inv g)).mp hg
    · intro g
      simp only [reflexType, cm_inv_mul, cm_inv_conj, ← M.conj_comm]
      exact hΦ.2.2.2 (M.inv g)
  have hprim : IsPrimitive G M (reflexSubgroup G M Φ) (reflexType G M Φ) := by
    intro g
    constructor
    · intro hg
      have hinv : reflexSubgroup G M Φ (M.inv g) := by
        intro x
        have h := hg (M.inv x)
        simp only [reflexType, cm_inv_inv, cm_inv_mul] at h
        exact h
      simpa [cm_inv_inv] using hsub.2.2 (M.inv g) hinv
    · intro hg x
      have hinv : reflexSubgroup G M Φ (M.inv g) := hsub.2.2 g hg
      simp only [reflexType, cm_inv_mul]
      exact hinv (M.inv x)
  refine ⟨hcm, hprim, hdbl, fun g => by simp [reflexType, cm_inv_inv], ?_⟩
  constructor
  · intro hp g; exact (hdbl g).trans (hp g)
  · intro h g; exact (hdbl g).symm.trans (h g)

private lemma part2 (G : Type) (M : CMGroup G) (H Φ : G → Prop)
    (hcomm : ∀ a b, M.mul a b = M.mul b a) (_ : IsCMType G M H Φ)
    (hprim : IsPrimitive G M H Φ) (g : G) :
    reflexSubgroup G M Φ g ↔ H g := by
  have heq : reflexSubgroup G M Φ g ↔ rightStab G M Φ g := by
    constructor
    · intro h x; rw [hcomm x g]; exact h x
    · intro h x; rw [hcomm g x]; exact h x
  exact heq.trans (hprim g)

private lemma part3 (Φ : Fin 4 → Prop)
    (hΦ : IsCMType (Fin 4) c4Group (fun g => g = 0) Φ) :
    IsPrimitive (Fin 4) c4Group (fun g => g = 0) Φ ∧
    (∀ g, reflexSubgroup (Fin 4) c4Group Φ g ↔ g = 0) := by
  have hprim : IsPrimitive (Fin 4) c4Group (fun g => g = 0) Φ := by
    intro g
    constructor
    · intro hg
      have h02 : ¬ (Φ 0 ↔ Φ 2) := by
        intro hiff
        obtain ⟨hor, hnot⟩ := hΦ.2.2.2 0
        have hc : c4Group.mul c4Group.conj 0 = 2 := rfl
        rw [hc] at hor hnot
        rcases hor with h0 | h2
        · exact hnot ⟨h0, hiff.mp h0⟩
        · exact hnot ⟨hiff.mpr h2, h2⟩
      rcases g with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rfl
      · exfalso; exact h02 ((hg 0).trans (hg 1))
      · exfalso; exact h02 (hg 0)
      · exfalso
        have h1 : Φ 0 ↔ Φ 3 := hg 0
        have hmul : c4Group.mul 3 ⟨3, hv⟩ = 2 := by apply Fin.ext; dsimp [c4Group]; decide
        have h2 := hg 3
        rw [hmul] at h2
        exact h02 (h1.trans h2)
    · rintro rfl x
      exact Iff.of_eq (congrArg Φ (c4Group.mul_one x).symm)
  refine ⟨hprim, part2 (Fin 4) c4Group (fun g => g = 0) Φ ?_ hΦ hprim⟩
  intro a b; cases a; cases b; apply Fin.ext; dsimp [c4Group]; omega

private lemma part4 (Φ : Bool × Bool → Prop)
    (hΦ : IsCMType (Bool × Bool) v4Group (fun g => g = (false, false)) Φ) :
    ¬ IsPrimitive (Bool × Bool) v4Group (fun g => g = (false, false)) Φ ∧
    ∃ h : Bool × Bool, h ≠ (false, false) ∧ reflexSubgroup (Bool × Bool) v4Group Φ h := by
  have hpart0 := hΦ.2.2.2 (false, false)
  have hpart1 := hΦ.2.2.2 (true, false)
  have hiff0 : Φ (true, true) ↔ ¬ Φ (false, false) := by
    constructor
    · intro h1 h0; exact hpart0.2 ⟨h0, h1⟩
    · intro hn; exact hpart0.1.resolve_left hn
  have hiff1 : Φ (false, true) ↔ ¬ Φ (true, false) := by
    constructor
    · intro h1 h0; exact hpart1.2 ⟨h0, h1⟩
    · intro hn; exact hpart1.1.resolve_left hn
  have hex : ∃ h : Bool × Bool, h ≠ (false, false) ∧ reflexSubgroup (Bool × Bool) v4Group Φ h := by
    by_cases h : Φ (false, false) ↔ Φ (true, false)
    · refine ⟨(true, false), by decide, fun ⟨b1, b2⟩ => ?_⟩
      cases b1 <;> cases b2 <;> simp [v4Group, hiff0, hiff1, h]
    · have h' : Φ (false, false) ↔ Φ (false, true) := by
        rw [hiff1]
        tauto
      refine ⟨(false, true), by decide, fun ⟨b1, b2⟩ => ?_⟩
      cases b1 <;> cases b2 <;> simp [v4Group, hiff0, hiff1, h']
  refine ⟨?_, hex⟩
  intro hprim
  obtain ⟨h, hne, href⟩ := hex
  have hcomm : ∀ a b, v4Group.mul a b = v4Group.mul b a := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  exact hne ((part2 _ v4Group _ Φ hcomm hΦ hprim h).mp href)

private lemma part5 (Φ : D4 → Prop)
    (hΦ : IsCMType D4 d4Group (fun g => g = .e ∨ g = .s) Φ) :
    IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s) Φ ∧
    ((∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .rs)) ∨
     (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .r3s))) ∧
    (∀ x : D4, ¬(∀ g, reflexSubgroup D4 d4Group Φ g ↔
      (d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .e ∨
       d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .s))) ∧
    (∀ g, reflexSubgroup D4 d4Group (reflexType D4 d4Group Φ) g ↔ (g = .e ∨ g = .s)) := by
  have hs : ∀ g, Φ g ↔ Φ (d4Mul g .s) := fun g =>
    ⟨fun hg => hΦ.2.2.1 g .s hg (Or.inr rfl),
     fun hgs => by
       have := hΦ.2.2.1 (d4Mul g .s) .s hgs (Or.inr rfl)
       have hss : d4Mul (d4Mul g .s) .s = g := by cases g <;> rfl
       dsimp [d4Group] at this
       rwa [hss] at this⟩
  have hpart : ∀ g, Φ (d4Mul .r2 g) ↔ ¬ Φ g := fun g =>
    ⟨fun h1 h0 => (hΦ.2.2.2 g).2 ⟨h0, h1⟩, fun hn => (hΦ.2.2.2 g).1.resolve_left hn⟩
  have he_s : Φ .s ↔ Φ .e := (hs .e).symm
  have hr_rs : Φ .rs ↔ Φ .r := (hs .r).symm
  have hr2_e : Φ .r2 ↔ ¬ Φ .e := hpart .e
  have hr2s_e : Φ .r2s ↔ ¬ Φ .e := (hs .r2).symm.trans hr2_e
  have hr3_r : Φ .r3 ↔ ¬ Φ .r := hpart .r
  have hr3s_r : Φ .r3s ↔ ¬ Φ .r := (hs .r3).symm.trans hr3_r
  have hprim : IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s) Φ := by
    intro g
    constructor
    · intro hg
      cases g
      · left; rfl
      · exfalso
        have h1 := hg .e
        have h2 := hg .r
        dsimp [d4Group, d4Mul] at h1 h2
        rw [hr2_e] at h2; tauto
      · exfalso
        have h1 := hg .e
        dsimp [d4Group, d4Mul] at h1
        rw [hr2_e] at h1; tauto
      · exfalso
        have h1 := hg .e
        have h2 := hg .r3
        dsimp [d4Group, d4Mul] at h1 h2
        rw [hr2_e] at h2; tauto
      · right; rfl
      · exfalso
        have h1 := hg .e
        have h2 := hg .r
        dsimp [d4Group, d4Mul] at h1 h2
        rw [hr_rs] at h1; rw [hr2s_e] at h2; tauto
      · exfalso
        have h1 := hg .e
        dsimp [d4Group, d4Mul] at h1
        rw [hr2s_e] at h1; tauto
      · exfalso
        have h1 := hg .e
        have h2 := hg .r
        dsimp [d4Group, d4Mul] at h1 h2
        rw [hr3s_r] at h1; rw [he_s] at h2; tauto
    · rintro (rfl | rfl) x
      · exact Iff.of_eq (congrArg Φ (d4Group.mul_one x).symm)
      · exact hs x
  have hnot_self : ∀ {P : Prop}, ¬ (P ↔ ¬ P) := fun h =>
    (fun hp => h.mp hp hp) (h.mpr (fun hp => h.mp hp hp))
  have href : (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .rs)) ∨
      (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .r3s)) := by
    by_cases h : Φ .e ↔ Φ .r
    · left
      intro g
      constructor
      · intro hg
        cases g
        · left; rfl
        · exfalso; have h1 : Φ .r ↔ Φ .r2 := hg .r; exact hnot_self ((h.trans h1).trans hr2_e)
        · exfalso; have h1 : Φ .e ↔ Φ .r2 := hg .e; exact hnot_self (h1.trans hr2_e)
        · exfalso; have h1 : Φ .e ↔ Φ .r3 := hg .e; exact hnot_self (h.symm.trans (h1.trans hr3_r))
        · exfalso; have h1 : Φ .r ↔ Φ .r3s := hg .r; exact hnot_self (h1.trans hr3s_r)
        · right; rfl
        · exfalso; have h1 : Φ .e ↔ Φ .r2s := hg .e; exact hnot_self (h1.trans hr2s_e)
        · exfalso; have h1 : Φ .e ↔ Φ .r3s := hg .e; exact hnot_self (h.symm.trans (h1.trans hr3s_r))
      · rintro (rfl | rfl) x
        · exact Iff.of_eq (congrArg Φ (d4Group.one_mul x).symm)
        · cases x <;> dsimp [d4Group, d4Mul] <;>
            simp only [he_s, hr_rs, hr2_e, hr2s_e, hr3_r, hr3s_r, h]
    · right
      have h' : Φ .e ↔ ¬ Φ .r := by tauto
      intro g
      constructor
      · intro hg
        cases g
        · left; rfl
        · exfalso; have h1 : Φ .e ↔ Φ .r := hg .e; exact h h1
        · exfalso; have h1 : Φ .e ↔ Φ .r2 := hg .e; exact hnot_self (h1.trans hr2_e)
        · exfalso; have h1 : Φ .r ↔ Φ .e := hg .r; exact h h1.symm
        · exfalso; have h1 : Φ .r ↔ Φ .r3s := hg .r; exact hnot_self (h1.trans hr3s_r)
        · exfalso; have h1 : Φ .e ↔ Φ .rs := hg .e; exact h (h1.trans hr_rs)
        · exfalso; have h1 : Φ .e ↔ Φ .r2s := hg .e; exact hnot_self (h1.trans hr2s_e)
        · right; rfl
      · rintro (rfl | rfl) x
        · exact Iff.of_eq (congrArg Φ (d4Group.one_mul x).symm)
        · cases x <;> dsimp [d4Group, d4Mul] <;>
            simp only [he_s, hr_rs, hr2_e, hr2s_e, hr3_r, hr3s_r, h', not_not]
  have hnonconj : ∀ x : D4, ¬(∀ g, reflexSubgroup D4 d4Group Φ g ↔
      (d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .e ∨
       d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .s)) := by
    intro x hconj
    rcases href with h1 | h2
    · have := (h1 .rs).mpr (Or.inr rfl)
      have := (hconj .rs).mp this
      cases x <;> simp [d4Group, d4Mul, d4Inv] at this
    · have := (h2 .r3s).mpr (Or.inr rfl)
      have := (hconj .r3s).mp this
      cases x <;> simp [d4Group, d4Mul, d4Inv] at this
  exact ⟨hprim, href, hnonconj, ((part1 D4 d4Group _ Φ hΦ).2.2.2.2).mp hprim⟩

end OMA_mo_513730

theorem OMA.solution : type_of% @OMA.S_mo_513730.main := by
  exact ⟨OMA_mo_513730.part1, OMA_mo_513730.part2, OMA_mo_513730.part3,
    OMA_mo_513730.part4, OMA_mo_513730.part5⟩
