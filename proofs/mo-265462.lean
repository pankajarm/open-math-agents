import OMAStatements.S_mo_265462
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_265462

theorem sumFin_eq' : ∀ (n : Nat) (f : Fin n → Rat), sumFin n f = ∑ i, f i
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
    rw [sumFin, sumFin_eq' n, Fin.sum_univ_castSucc]
    rfl

theorem coeq_of_cot {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    (hD : IsCoalg D) (z : Fin m → Fin m → Rat) (hz : InCotensor D f z) :
    applyLin f (pi1 D z) = applyLin f (pi2 D z) := by
  obtain ⟨_, hL, hR⟩ := hD
  simp only [InCotensor, sumFin_eq'] at hz hL hR
  funext a
  simp only [applyLin, pi1, pi2, sumFin_eq']
  have h1 : ∀ i j, D.ε i * D.ε j * (∑ p, ∑ r, z p j * D.Δ p i r * f a r) =
      D.ε i * D.ε j * (∑ q, ∑ s, z i q * D.Δ q s j * f a s) := fun i j => by rw [hz i a j]
  have h2 := congrArg (fun t => t) (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h1 i j)
  have eL : ∑ i, ∑ j, D.ε i * D.ε j * (∑ p, ∑ r, z p j * D.Δ p i r * f a r) =
      ∑ k, f a k * ∑ j, z k j * D.ε j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e1 : ∀ j, ∑ i, ∑ p, ∑ r, D.ε i * D.ε j * (z p j * D.Δ p i r * f a r) =
        ∑ p, z p j * D.ε j * f a p := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      calc ∑ r, ∑ i, D.ε i * D.ε j * (z p j * D.Δ p i r * f a r)
          = ∑ r, (z p j * D.ε j * f a r) * ∑ i, D.ε i * D.Δ p i r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = _ := by simp only [hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have eR : ∑ i, ∑ j, D.ε i * D.ε j * (∑ q, ∑ s, z i q * D.Δ q s j * f a s) =
      ∑ k, f a k * ∑ i, D.ε i * z i k := by
    simp only [Finset.mul_sum]
    have e1 : ∀ i, ∑ j, ∑ q, ∑ s, D.ε i * D.ε j * (z i q * D.Δ q s j * f a s) =
        ∑ q, D.ε i * z i q * f a q := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      calc ∑ s, ∑ j, D.ε i * D.ε j * (z i q * D.Δ q s j * f a s)
          = ∑ s, (D.ε i * z i q * f a s) * ∑ j, D.Δ q s j * D.ε j := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
        _ = _ := by simp only [hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← eL, ← eR, h2]


theorem front3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → Rat) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem back3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → Rat) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
  rw [front3, front3]

theorem front4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → Rat) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d :=
        Finset.sum_congr rfl fun a _ => front3 (F a)
    _ = _ := Finset.sum_comm

theorem pair_pi1 {l m : Nat} (D : FinCoalgData m) (T : FinCoalgData l) (hT : IsCoalg T)
    (g h : Fin m → Fin l → Rat) (hh : IsCoalgHom T D h) (t : Fin l) :
    pi1 D (pairMap T g h t) = fun i => g i t := by
  obtain ⟨_, _, hR⟩ := hT
  obtain ⟨_, he⟩ := hh
  simp only [sumFin_eq'] at hR he
  funext i
  simp only [pi1, pairMap, sumFin_eq']
  calc ∑ j, (∑ u, ∑ v, T.Δ t u v * g i u * h j v) * D.ε j
      = ∑ u, ∑ v, T.Δ t u v * g i u * (∑ j, D.ε j * h j v) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [front3, front3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ u, g i u * ∑ v, T.Δ t u v * T.ε v := by
        simp only [he, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = g i t := by
        simp only [hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem pair_pi2 {l m : Nat} (D : FinCoalgData m) (T : FinCoalgData l) (hT : IsCoalg T)
    (g h : Fin m → Fin l → Rat) (hg : IsCoalgHom T D g) (t : Fin l) :
    pi2 D (pairMap T g h t) = fun j => h j t := by
  obtain ⟨_, hL, _⟩ := hT
  obtain ⟨_, he⟩ := hg
  simp only [sumFin_eq'] at hL he
  funext j
  simp only [pi2, pairMap, sumFin_eq']
  calc ∑ i, D.ε i * (∑ u, ∑ v, T.Δ t u v * g i u * h j v)
      = ∑ u, ∑ v, T.Δ t u v * h j v * (∑ i, D.ε i * g i u) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [front3, front3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ v, h j v * ∑ u, T.ε u * T.Δ t u v := by
        simp only [he, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = h j t := by
        simp only [hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem reorderL {l : Nat} (T : FinCoalgData l)
    (hA : ∀ (k i j l_1 : Fin l), ∑ p, T.Δ k p l_1 * T.Δ p i j = ∑ p, T.Δ k i p * T.Δ p j l_1)
    (G H K : Fin l → Rat) (t : Fin l) :
    ∑ u, ∑ v, T.Δ t u v * K v * ∑ x, ∑ y, T.Δ u x y * G x * H y =
      ∑ x, ∑ y, ∑ v, G x * H y * K v * ∑ p, T.Δ t x p * T.Δ p y v := by
  simp only [← hA]
  simp only [Finset.mul_sum]
  rw [front3]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [front3]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem reorderR {l : Nat} (T : FinCoalgData l)
    (G H K : Fin l → Rat) (t : Fin l) :
    ∑ u, ∑ v, T.Δ t u v * G u * ∑ x, ∑ y, T.Δ v x y * H x * K y =
      ∑ x, ∑ y, ∑ v, G x * H y * K v * ∑ p, T.Δ t x p * T.Δ p y v := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [back3]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem pair_cot {l m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    (T : FinCoalgData l) (hT : IsCoalg T)
    (g h : Fin m → Fin l → Rat) (hg : IsCoalgHom T D g) (hh : IsCoalgHom T D h)
    (hfgh : compMat f g = compMat f h) (t : Fin l) :
    InCotensor D f (pairMap T g h t) := by
  obtain ⟨hA, _, _⟩ := hT
  obtain ⟨hg1, _⟩ := hg
  obtain ⟨hh1, _⟩ := hh
  simp only [sumFin_eq'] at hA hg1 hh1
  have hF : ∀ a y, ∑ r, f a r * g r y = ∑ r, f a r * h r y := fun a y => by
    have := congrFun (congrFun hfgh a) y
    simpa only [compMat, sumFin_eq'] using this
  intro i a j
  simp only [pairMap, sumFin_eq']
  have L1 : ∑ p, ∑ r, (∑ u, ∑ v, T.Δ t u v * g p u * h j v) * D.Δ p i r * f a r =
      ∑ u, ∑ v, T.Δ t u v * h j v * ∑ r, f a r * ∑ p, D.Δ p i r * g p u := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [front3]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [front3]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have L3 : ∀ u, ∑ r, f a r * ∑ p, D.Δ p i r * g p u =
      ∑ x, ∑ y, T.Δ u x y * g i x * ∑ r, f a r * g r y := by
    intro u
    simp only [hg1, Finset.mul_sum]
    rw [back3]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  have R1 : ∑ q, ∑ s, (∑ u, ∑ v, T.Δ t u v * g i u * h q v) * D.Δ q s j * f a s =
      ∑ u, ∑ v, T.Δ t u v * g i u * ∑ s, f a s * ∑ q, D.Δ q s j * h q v := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [front3]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [front3]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have R3 : ∀ v, ∑ s, f a s * ∑ q, D.Δ q s j * h q v =
      ∑ x, ∑ y, T.Δ v x y * (∑ s, f a s * h s x) * h j y := by
    intro v
    simp only [hh1, Finset.mul_sum, Finset.sum_mul]
    rw [back3]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  calc _ = ∑ u, ∑ v, T.Δ t u v * h j v * ∑ r, f a r * ∑ p, D.Δ p i r * g p u := L1
    _ = ∑ u, ∑ v, T.Δ t u v * h j v * ∑ x, ∑ y, T.Δ u x y * g i x * ∑ r, f a r * h r y := by
        simp only [L3, hF]
    _ = ∑ x, ∑ y, ∑ v, g i x * (∑ r, f a r * h r y) * h j v * ∑ p, T.Δ t x p * T.Δ p y v :=
        reorderL T hA (fun x => g i x) (fun y => ∑ r, f a r * h r y) (fun v => h j v) t
    _ = ∑ u, ∑ v, T.Δ t u v * g i u * ∑ x, ∑ y, T.Δ v x y * (∑ s, f a s * h s x) * h j y :=
        (reorderR T (fun x => g i x) (fun y => ∑ r, f a r * h r y) (fun v => h j v) t).symm
    _ = ∑ u, ∑ v, T.Δ t u v * g i u * ∑ s, f a s * ∑ q, D.Δ q s j * h q v := by
        simp only [R3]
    _ = _ := R1.symm


theorem compMat_assoc {k l m n : Nat} (a : Fin n → Fin m → Rat) (b : Fin m → Fin l → Rat)
    (c : Fin l → Fin k → Rat) : compMat (compMat a b) c = compMat a (compMat b c) := by
  funext i j
  simp only [compMat, sumFin_eq', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem compMat_id_left {m n : Nat} (f : Fin n → Fin m → Rat) :
    compMat (fun a b : Fin n => if a = b then (1 : Rat) else 0) f = f := by
  funext i j
  simp [compMat, sumFin_eq']

theorem compMat_id_right {m n : Nat} (f : Fin n → Fin m → Rat) :
    compMat f (fun a b : Fin m => if a = b then (1 : Rat) else 0) = f := by
  funext i j
  simp [compMat, sumFin_eq']

theorem cancel_right {m n p : Nat} (f : Fin n → Fin m → Rat) (s : Fin m → Fin n → Rat)
    (hs : compMat f s = fun a b => if a = b then 1 else 0) (h1 h2 : Fin p → Fin n → Rat)
    (h : compMat h1 f = compMat h2 f) : h1 = h2 := by
  rw [← compMat_id_right h1, ← compMat_id_right h2, ← hs, ← compMat_assoc, ← compMat_assoc, h]

theorem hom_id {n : Nat} (C : FinCoalgData n) :
    IsCoalgHom C C (fun a b : Fin n => if a = b then (1 : Rat) else 0) := by
  constructor
  · intro k a b
    simp only [sumFin_eq', mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · intro k
    simp [sumFin_eq']

theorem hom_comp {m n p : Nat} (D : FinCoalgData m) (C : FinCoalgData n) (E : FinCoalgData p)
    (f : Fin n → Fin m → Rat) (h : Fin p → Fin n → Rat)
    (hf : IsCoalgHom D C f) (hh : IsCoalgHom C E h) : IsCoalgHom D E (compMat h f) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hh1, hh2⟩ := hh
  simp only [sumFin_eq'] at hf1 hf2 hh1 hh2
  constructor
  · intro k a b
    simp only [compMat, sumFin_eq']
    calc ∑ c, E.Δ c a b * ∑ d, h c d * f d k
        = ∑ d, f d k * ∑ c, E.Δ c a b * h c d := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = ∑ i, ∑ j, h a i * h b j * ∑ d, C.Δ d i j * f d k := by
          simp only [hh1, Finset.mul_sum]
          rw [back3]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = ∑ i, ∑ j, h a i * h b j * ∑ x, ∑ y, D.Δ k x y * f i x * f j y := by
          simp only [hf1]
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [front4, front4]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
  · intro k
    simp only [compMat, sumFin_eq']
    calc ∑ c, E.ε c * ∑ d, h c d * f d k = ∑ d, f d k * ∑ c, E.ε c * h c d := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = _ := by
          simp only [hh2]
          rw [← hf2]
          refine Finset.sum_congr rfl fun _ _ => ?_
          ring

theorem hom_transfer {m n p : Nat} (D : FinCoalgData m) (C : FinCoalgData n) (E : FinCoalgData p)
    (f : Fin n → Fin m → Rat) (g : Fin p → Fin m → Rat) (h : Fin p → Fin n → Rat)
    (s : Fin m → Fin n → Rat)
    (hf : IsCoalgHom D C f) (hg : IsCoalgHom D E g)
    (hs : compMat f s = fun a b => if a = b then 1 else 0) (hhf : compMat h f = g) :
    IsCoalgHom C E h := by
  have hgs : h = compMat g s := by
    rw [← hhf, compMat_assoc, hs, compMat_id_right]
  have hs' : ∀ c k, ∑ w, f c w * s w k = if c = k then 1 else 0 := fun c k => by
    have := congrFun (congrFun hs c) k
    simpa only [compMat, sumFin_eq'] using this
  have hg' : ∀ a x, g a x = ∑ i, h a i * f i x := fun a x => by
    rw [← hhf]; simp only [compMat, sumFin_eq']
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  simp only [sumFin_eq'] at hf1 hf2 hg1 hg2
  constructor
  · intro k a b
    simp only [sumFin_eq']
    have hck : ∀ c, h c k = ∑ w, g c w * s w k := fun c => by
      rw [hgs]; simp only [compMat, sumFin_eq']
    calc ∑ c, E.Δ c a b * h c k
        = ∑ w, s w k * ∑ c, E.Δ c a b * g c w := by
          simp only [hck, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = ∑ w, s w k * ∑ x, ∑ y, D.Δ w x y * (∑ i, h a i * f i x) * (∑ j, h b j * f j y) := by
          simp only [hg1, ← hg']
      _ = ∑ w, ∑ i, ∑ j, s w k * (h a i * h b j * ∑ x, ∑ y, D.Δ w x y * f i x * f j y) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have inner : ∑ x, ∑ y, D.Δ w x y * (∑ i, h a i * f i x) * (∑ j, h b j * f j y) =
              ∑ i, ∑ j, h a i * h b j * ∑ x, ∑ y, D.Δ w x y * f i x * f j y := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            conv_lhs => rw [front4, front4, Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            ring
          rw [inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, h a i * h b j * ∑ c, C.Δ c i j * ∑ w, f c w * s w k := by
          rw [back3]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [← hf1, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = _ := by
          simp only [hs', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
  · intro k
    simp only [sumFin_eq']
    have hck : ∀ c, h c k = ∑ w, g c w * s w k := fun c => by
      rw [hgs]; simp only [compMat, sumFin_eq']
    calc ∑ c, E.ε c * h c k = ∑ w, s w k * ∑ c, E.ε c * g c w := by
          simp only [hck, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = ∑ c, C.ε c * ∑ w, f c w * s w k := by
          simp only [hg2, ← hf2, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = _ := by
          simp only [hs', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]


theorem regEpi_of_rinv {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) (s : Fin m → Fin n → Rat) (hD : IsCoalg D)
    (hf : IsCoalgHom D C f) (hs : compMat f s = fun a b => if a = b then 1 else 0)
    (Hfac : ∀ (p : Nat) (g : Fin p → Fin m → Rat),
      (∀ z : Fin m → Fin m → Rat, InCotensor D f z →
        applyLin g (pi1 D z) = applyLin g (pi2 D z)) → compMat (compMat g s) f = g) :
    IsRegEpi D C f := by
  refine ⟨fun z hz => coeq_of_cot D f hD z hz, fun p E _ _ g hg hco => ?_⟩
  have hfac := Hfac p g hco
  refine ⟨compMat g s, hom_transfer D C E f g _ s hf hg hs hfac, hfac, fun h' _ hh' => ?_⟩
  exact cancel_right f s hs _ _ (by rw [hh', hfac])

def zsec {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat) (s : Fin m → Fin n → Rat)
    (w : Fin m) : Fin m → Fin m → Rat :=
  fun p j => ∑ c : Fin n, s p c * ∑ x : Fin m, f c x * D.Δ w x j

theorem zsec_pi1 {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    (s : Fin m → Fin n → Rat) (hD : IsCoalg D) (w : Fin m) :
    pi1 D (zsec D f s w) = fun k => ∑ c, s k c * f c w := by
  obtain ⟨_, _, hR⟩ := hD
  simp only [sumFin_eq'] at hR
  funext k
  simp only [pi1, zsec, sumFin_eq']
  calc ∑ j, (∑ c, s k c * ∑ x, f c x * D.Δ w x j) * D.ε j
      = ∑ c, s k c * ∑ x, f c x * (∑ j, D.Δ w x j * D.ε j) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [back3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = _ := by
        simp only [hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem zsec_pi2 {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n) (f : Fin n → Fin m → Rat)
    (s : Fin m → Fin n → Rat) (hD : IsCoalg D) (hf : IsCoalgHom D C f)
    (hsε : ∀ c : Fin n, sumFin m (fun k => D.ε k * s k c) = C.ε c) (w : Fin m) :
    pi2 D (zsec D f s w) = fun j => if w = j then 1 else 0 := by
  obtain ⟨_, hL, _⟩ := hD
  obtain ⟨_, hf2⟩ := hf
  simp only [sumFin_eq'] at hL hf2 hsε
  funext j
  simp only [pi2, zsec, sumFin_eq']
  calc ∑ i, D.ε i * ∑ c, s i c * ∑ x, f c x * D.Δ w x j
      = ∑ c, (∑ i, D.ε i * s i c) * ∑ x, f c x * D.Δ w x j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ x, (∑ c, C.ε c * f c x) * D.Δ w x j := by
        simp only [hsε, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = _ := by simp only [hf2, hL]

theorem zsec_cot {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n) (f : Fin n → Fin m → Rat)
    (s : Fin m → Fin n → Rat) (hD : IsCoalg D) (hDc : IsCocomm D) (hf : IsCoalgHom D C f)
    (h3 : ∀ (c a : Fin n) (j : Fin m),
      sumFin m (fun k => sumFin m (fun r => s k c * D.Δ k r j * f a r)) =
        sumFin n (fun b => C.Δ c a b * s j b)) (w : Fin m) :
    InCotensor D f (zsec D f s w) := by
  obtain ⟨hA, _, _⟩ := hD
  obtain ⟨hf1, _⟩ := hf
  simp only [sumFin_eq'] at hA hf1 h3
  intro i a j
  simp only [zsec, sumFin_eq']
  have L : ∑ p, ∑ r, (∑ c, s p c * ∑ x, f c x * D.Δ w x j) * D.Δ p i r * f a r =
      ∑ b, ∑ x, s i b * D.Δ w x j * ∑ y, ∑ z, D.Δ x y z * f a y * f b z := by
    calc _ = ∑ c, ∑ x, f c x * D.Δ w x j * ∑ p, ∑ r, s p c * D.Δ p r i * f a r := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [front4, front4]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [hDc _ i]
          ring
      _ = ∑ c, ∑ x, f c x * D.Δ w x j * ∑ b, C.Δ c a b * s i b := by simp only [h3]
      _ = ∑ b, ∑ x, s i b * D.Δ w x j * ∑ c, C.Δ c a b * f c x := by
          simp only [Finset.mul_sum]
          conv_lhs => rw [front3]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = _ := by simp only [hf1]
  have R : ∑ q, ∑ s', (∑ c, s i c * ∑ x, f c x * D.Δ w x q) * D.Δ q s' j * f a s' =
      ∑ b, ∑ x, s i b * D.Δ w x j * ∑ y, ∑ z, D.Δ x y z * f a y * f b z := by
    calc _ = ∑ c, ∑ x, s i c * f c x * ∑ s', f a s' * ∑ q, D.Δ w x q * D.Δ q s' j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [front4, front4]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = ∑ c, ∑ x, s i c * f c x * ∑ s', f a s' * ∑ q, D.Δ w q j * D.Δ q x s' := by
          simp only [hA]
      _ = _ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          conv_lhs => rw [front3]
          refine Finset.sum_congr rfl fun q _ => ?_
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun x _ => ?_
          rw [hDc q x s']
          ring
  rw [L, R]

theorem part2 {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) (s : Fin m → Fin n → Rat) (hD : IsCoalg D)
    (hDc : IsCocomm D) (hf : IsCoalgHom D C f) (hsec : IsComoduleSection D C f s) :
    IsRegEpi D C f := by
  obtain ⟨hs, hsε, h3⟩ := hsec
  refine regEpi_of_rinv D C f s hD hf hs fun p g hco => ?_
  funext e w
  have key := congrFun (hco _ (zsec_cot D C f s hD hDc hf h3 w)) e
  rw [zsec_pi1 D f s hD w, zsec_pi2 D C f s hD hf hsε w] at key
  simp only [applyLin, sumFin_eq', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at key
  rw [← key]
  simp only [compMat, sumFin_eq', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring


theorem dual_key {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat) (hDc : IsCocomm D)
    (z : Fin m → Fin m → Rat) (hz : InCotensor D f z) (a : Fin n → Rat) (x y : Fin m → Rat) :
    ∑ i, ∑ j, z i j * (dualMul D (dualPull f a) x i * y j) =
      ∑ i, ∑ j, z i j * (x i * dualMul D (dualPull f a) y j) := by
  simp only [InCotensor, sumFin_eq'] at hz
  simp only [dualMul, dualPull, sumFin_eq']
  calc _ = ∑ j, ∑ r, ∑ c, y j * x r * a c * (∑ p, ∑ r', z p j * D.Δ p r r' * f c r') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [front3]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => rw [front3]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun u _ => ?_
        rw [hDc i u r]
        ring
    _ = ∑ j, ∑ r, ∑ c, y j * x r * a c * (∑ q, ∑ s, z r q * D.Δ q s j * f c s) := by
        simp only [hz]
    _ = _ := by
        symm
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [front4]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        conv_lhs => rw [front3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring

theorem part3 {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat) (b : Fin m → Rat)
    (hDc : IsCocomm D) (hb : InDualEq D f b) (w : Fin m → Rat) (hw : InCotensorDiff D f w) :
    pairDot b w = 0 := by
  obtain ⟨k, a, x, y, hxy⟩ := hb
  obtain ⟨z, hz, rfl⟩ := hw
  simp only [sumFin_eq'] at hxy
  have e1 : pairDot b (piDiff D z) = ∑ i, ∑ j, z i j * (b i * D.ε j - D.ε i * b j) := by
    simp only [pairDot, piDiff, pi1, pi2, sumFin_eq', mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
  rw [e1]
  calc ∑ i, ∑ j, z i j * (b i * D.ε j - D.ε i * b j)
      = ∑ t, (∑ i, ∑ j, z i j * (dualMul D (dualPull f (a t)) (x t) i * y t j) -
          ∑ i, ∑ j, z i j * (x t i * dualMul D (dualPull f (a t)) (y t) j)) := by
        simp only [hxy, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
        congr 1 <;> rw [front3]
    _ = 0 := by simp only [dual_key D f hDc z hz, sub_self, Finset.sum_const_zero]


theorem applyLin_piDiff {m p : Nat} (D : FinCoalgData m) (g : Fin p → Fin m → Rat)
    (z : Fin m → Fin m → Rat) (e : Fin p) :
    applyLin g (piDiff D z) e = applyLin g (pi1 D z) e - applyLin g (pi2 D z) e := by
  simp only [applyLin, piDiff, sumFin_eq', mul_sub, Finset.sum_sub_distrib]

theorem rinv_of_surj {m n : Nat} (f : Fin n → Fin m → Rat) (hs : IsSurj f) :
    ∃ s : Fin m → Fin n → Rat, compMat f s = fun a b => if a = b then 1 else 0 := by
  choose v hv using fun c : Fin n => hs (fun a => if a = c then 1 else 0)
  refine ⟨fun k c => v c k, ?_⟩
  funext a c
  have := congrFun (hv c) a
  simpa only [compMat, applyLin] using this

theorem part1b_rev {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) (hD : IsCoalg D) (hf : IsCoalgHom D C f)
    (hsurj : IsSurj f) (hker : ∀ v : Fin m → Rat, InKer f v → InCotensorDiff D f v) :
    IsRegEpi D C f := by
  obtain ⟨s, hs⟩ := rinv_of_surj f hsurj
  have hs' : ∀ c k, ∑ w, f c w * s w k = if c = k then 1 else 0 := fun c k => by
    have := congrFun (congrFun hs c) k
    simpa only [compMat, sumFin_eq'] using this
  refine regEpi_of_rinv D C f s hD hf hs fun p g hco => ?_
  funext e w
  let v : Fin m → Rat := fun k => (∑ c, s k c * f c w) - if w = k then 1 else 0
  have hv : InKer f v := by
    funext a
    simp only [applyLin, sumFin_eq', v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ c, ∑ k, f a k * (s k c * f c w) = (if a = c then 1 else 0) * f c w := fun c => by
      rw [← hs' a c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      sub_self]
  obtain ⟨z, hz, hzv⟩ := hker v hv
  have key := applyLin_piDiff D g z e
  rw [hco z hz, sub_self, hzv] at key
  simp only [applyLin, sumFin_eq', v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at key
  rw [sub_eq_zero] at key
  rw [← key]
  simp only [compMat, sumFin_eq', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring


theorem applyLin_comp {l m n : Nat} (g : Fin n → Fin m → Rat) (f : Fin m → Fin l → Rat)
    (v : Fin l → Rat) : applyLin (compMat g f) v = applyLin g (applyLin f v) := by
  funext a
  simp only [applyLin, compMat, sumFin_eq', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem applyLin_id {n : Nat} (v : Fin n → Rat) :
    applyLin (fun a b : Fin n => if a = b then (1 : Rat) else 0) v = v := by
  funext a
  simp [applyLin, sumFin_eq']

theorem coalg_transfer {m p : Nat} (D : FinCoalgData m) (E : FinCoalgData p)
    (P : Fin p → Fin m → Rat) (σ : Fin m → Fin p → Rat) (hD : IsCoalg D)
    (hP : IsCoalgHom D E P) (hσ : compMat P σ = fun a b => if a = b then 1 else 0) :
    IsCoalg E := by
  obtain ⟨hA, hL, hR⟩ := hD
  obtain ⟨hP1, hP2⟩ := hP
  simp only [sumFin_eq'] at hA hL hR hP1 hP2
  have hσ' : ∀ c k, ∑ w, P c w * σ w k = if c = k then 1 else 0 := fun c k => by
    have := congrFun (congrFun hσ c) k
    simpa only [compMat, sumFin_eq'] using this
  have hE : ∀ k i j, E.Δ k i j = ∑ w, σ w k * ∑ x, ∑ y, D.Δ w x y * P i x * P j y := by
    intro k i j
    simp only [← hP1]
    calc E.Δ k i j = ∑ c, E.Δ c i j * ∑ w, P c w * σ w k := by
          simp only [hσ', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
  have hEε : ∀ k, E.ε k = ∑ w, σ w k * D.ε w := by
    intro k
    simp only [← hP2]
    calc E.ε k = ∑ c, E.ε c * ∑ w, P c w * σ w k := by
          simp only [hσ', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
  refine ⟨?_, ?_, ?_⟩
  · intro k i j l
    simp only [sumFin_eq']
    have Psi : ∀ w, ∑ x, ∑ y, D.Δ w x y * P l y * (∑ u, ∑ v, D.Δ x u v * P i u * P j v) =
        ∑ x, ∑ y, D.Δ w x y * P i x * (∑ u, ∑ v, D.Δ y u v * P j u * P l v) := by
      intro w
      have e1 : ∑ x, ∑ y, D.Δ w x y * P l y * (∑ u, ∑ v, D.Δ x u v * P i u * P j v) =
          ∑ u, ∑ v, ∑ y, P i u * P j v * P l y * ∑ x, D.Δ w u x * D.Δ x v y := by
        simp only [← hA, Finset.mul_sum]
        conv_lhs => rw [front4, front4]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
      have e2 : ∑ x, ∑ y, D.Δ w x y * P i x * (∑ u, ∑ v, D.Δ y u v * P j u * P l v) =
          ∑ u, ∑ v, ∑ y, P i u * P j v * P l y * ∑ x, D.Δ w u x * D.Δ x v y := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        conv_lhs => rw [back3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
      rw [e1, e2]
    calc ∑ q, E.Δ k q l * E.Δ q i j
        = ∑ w, σ w k * ∑ x, ∑ y, D.Δ w x y * P l y * (∑ q, E.Δ q i j * P q x) := by
          simp only [hE k, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => rw [front4, front4, front4]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = ∑ w, σ w k * ∑ x, ∑ y, D.Δ w x y * P i x * (∑ q, E.Δ q j l * P q y) := by
          simp only [hP1, Psi]
      _ = _ := by
          simp only [hE k, Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [front4, front4, front4]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
  · intro k j
    simp only [sumFin_eq', hE]
    calc ∑ i, E.ε i * ∑ w, σ w k * ∑ x, ∑ y, D.Δ w x y * P i x * P j y
        = ∑ w, σ w k * ∑ y, (∑ x, (∑ i, E.ε i * P i x) * D.Δ w x y) * P j y := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [front4, front4, front4]
          refine Finset.sum_congr rfl fun _ _ => ?_
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = _ := by
          simp only [hP2, hL, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            if_true]
          simp only [@eq_comm _ k j]
          rw [← hσ' j k]
          refine Finset.sum_congr rfl fun _ _ => ?_
          ring
  · intro k i
    simp only [sumFin_eq', hE]
    calc ∑ j, (∑ w, σ w k * ∑ x, ∑ y, D.Δ w x y * P i x * P j y) * E.ε j
        = ∑ w, σ w k * ∑ x, (∑ y, D.Δ w x y * (∑ j, E.ε j * P j y)) * P i x := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [front4, front4, front4]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = _ := by
          simp only [hP2, hR, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            if_true]
          simp only [@eq_comm _ k i]
          rw [← hσ' i k]
          refine Finset.sum_congr rfl fun _ _ => ?_
          ring


def quotData {m p : Nat} (D : FinCoalgData m) (P : Fin p → Fin m → Rat)
    (σ : Fin m → Fin p → Rat) : FinCoalgData p where
  Δ k i j := ∑ w, σ w k * ∑ x, ∑ y, D.Δ w x y * P i x * P j y
  ε k := ∑ w, D.ε w * σ w k

theorem quot_cocomm {m p : Nat} (D : FinCoalgData m) (P : Fin p → Fin m → Rat)
    (σ : Fin m → Fin p → Rat) (hDc : IsCocomm D) : IsCocomm (quotData D P σ) := by
  intro k i j
  simp only [quotData]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hDc w x y]
  ring

theorem quot_hom {m p : Nat} (D : FinCoalgData m) (P : Fin p → Fin m → Rat)
    (σ : Fin m → Fin p → Rat) (hσ : compMat P σ = fun a b => if a = b then 1 else 0)
    (H : ∀ v : Fin m → Rat, applyLin P v = (fun _ => 0) →
      (∀ a b, ∑ w, v w * ∑ x, ∑ y, D.Δ w x y * P a x * P b y = 0) ∧ ∑ w, D.ε w * v w = 0) :
    IsCoalgHom D (quotData D P σ) P := by
  have hσ' : ∀ c k, ∑ w, P c w * σ w k = if c = k then 1 else 0 := fun c k => by
    have := congrFun (congrFun hσ c) k
    simpa only [compMat, sumFin_eq'] using this
  have hv : ∀ k, applyLin P (fun w => (∑ c, σ w c * P c k) - if k = w then 1 else 0) =
      fun _ => 0 := by
    intro k
    funext i
    simp only [applyLin, sumFin_eq', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ c, ∑ w, P i w * (σ w c * P c k) = (if i = c then 1 else 0) * P c k := fun c => by
      rw [← hσ' i c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      sub_self]
  constructor
  · intro k a b
    have h1 := (H _ (hv k)).1 a b
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_eq_zero] at h1
    simp only [sumFin_eq', quotData]
    rw [← h1]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · intro k
    have h1 := (H _ (hv k)).2
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_eq_zero] at h1
    simp only [sumFin_eq', quotData]
    rw [← h1]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring


theorem applyLin_eq_toLin' {m n : Nat} (f : Fin n → Fin m → Rat) (v : Fin m → Rat) :
    applyLin f v = Matrix.toLin' (Matrix.of f) v := by
  funext a
  simp [applyLin, sumFin_eq', Matrix.mulVec, dotProduct]

theorem compMat_eq_mul {l m n : Nat} (g : Fin n → Fin m → Rat) (f : Fin m → Fin l → Rat) :
    compMat g f = Matrix.of g * Matrix.of f := by
  funext a k
  simp [compMat, sumFin_eq', Matrix.mul_apply]

theorem factor_through {m n p : Nat} (f : Fin n → Fin m → Rat) (P : Fin p → Fin m → Rat)
    (h : ∀ v, applyLin f v = (fun _ => 0) → applyLin P v = (fun _ => 0)) :
    ∃ M : Fin p → Fin n → Rat, compMat M f = P := by
  let FL := Matrix.toLin' (Matrix.of f)
  let PL := Matrix.toLin' (Matrix.of P)
  have hle : LinearMap.ker FL ≤ LinearMap.ker PL := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := h v (by rw [applyLin_eq_toLin']; exact hv)
    rw [applyLin_eq_toLin'] at this
    exact this
  let K := LinearMap.ker FL
  let FLb := K.liftQ FL le_rfl
  have hker : LinearMap.ker FLb = ⊥ := Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨r, hr⟩ := FLb.exists_leftInverse_of_injective hker
  let ML := K.liftQ PL hle ∘ₗ r
  have hML : ML ∘ₗ FL = PL := by
    apply LinearMap.ext
    intro v
    have e1 : FL v = FLb (K.mkQ v) := rfl
    have e2 : r (FLb (K.mkQ v)) = K.mkQ v := by
      rw [← LinearMap.comp_apply, hr, LinearMap.id_apply]
    simp only [ML, LinearMap.comp_apply, e1, e2]
    rfl
  refine ⟨fun i c => LinearMap.toMatrix' ML i c, ?_⟩
  rw [compMat_eq_mul]
  have : Matrix.of f = LinearMap.toMatrix' FL := by
    simp [FL, LinearMap.toMatrix'_toLin']
  have hP : Matrix.of P = LinearMap.toMatrix' PL := by
    simp [PL, LinearMap.toMatrix'_toLin']
  have e3 : Matrix.of (fun i c => LinearMap.toMatrix' ML i c) = LinearMap.toMatrix' ML := rfl
  rw [e3, this, ← LinearMap.toMatrix'_comp, hML, ← hP]
  rfl

theorem quot_basis {m : Nat} (I : Submodule ℚ (Fin m → ℚ)) :
    ∃ (p : Nat) (P : Fin p → Fin m → ℚ) (σ : Fin m → Fin p → ℚ),
      compMat P σ = (fun a b => if a = b then 1 else 0) ∧
      ∀ v, applyLin P v = (fun _ => 0) ↔ v ∈ I := by
  let b := Module.finBasis ℚ ((Fin m → ℚ) ⧸ I)
  let L : (Fin m → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ ((Fin m → ℚ) ⧸ I)) → ℚ) :=
    b.equivFun.toLinearMap ∘ₗ I.mkQ
  let P : Fin (Module.finrank ℚ ((Fin m → ℚ) ⧸ I)) → Fin m → ℚ :=
    fun i a => L (fun j => if a = j then 1 else 0) i
  have hPL : ∀ v, applyLin P v = L v := by
    intro v
    funext i
    rw [LinearMap.pi_apply_eq_sum_univ L v]
    simp only [applyLin, sumFin_eq', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hLs : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective I (b.equivFun.symm y)
    refine ⟨x, ?_⟩
    show b.equivFun (I.mkQ x) = y
    rw [hx, LinearEquiv.apply_symm_apply]
  choose u hu using fun k : Fin (Module.finrank ℚ ((Fin m → ℚ) ⧸ I)) =>
    hLs (fun i => if i = k then 1 else 0)
  refine ⟨_, P, fun w k => u k w, ?_, ?_⟩
  · funext i k
    have := congrFun (hPL (u k)) i
    rw [hu k] at this
    simpa only [applyLin, compMat] using this
  · intro v
    rw [hPL]
    constructor
    · intro hv
      have : b.equivFun (I.mkQ v) = 0 := hv
      rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at this
      exact this
    · intro hv
      show b.equivFun (I.mkQ v) = 0
      rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hv


def cotSub {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat) :
    Submodule ℚ (Fin m → ℚ) where
  carrier := {v | InCotensorDiff D f v}
  zero_mem' := by
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro i a j; simp [sumFin_eq']
    · funext i; simp [piDiff, pi1, pi2, sumFin_eq']
  add_mem' := by
    rintro v1 v2 ⟨z1, hz1, rfl⟩ ⟨z2, hz2, rfl⟩
    refine ⟨fun i j => z1 i j + z2 i j, ?_, ?_⟩
    · intro i a j
      have h1 := hz1 i a j
      have h2 := hz2 i a j
      simp only [sumFin_eq'] at h1 h2 ⊢
      simp only [add_mul, Finset.sum_add_distrib, h1, h2]
    · funext i
      simp only [piDiff, pi1, pi2, sumFin_eq', add_mul, mul_add, Finset.sum_add_distrib, Pi.add_apply]
      ring
  smul_mem' := by
    rintro c v ⟨z, hz, rfl⟩
    refine ⟨fun i j => c * z i j, ?_, ?_⟩
    · intro i a j
      have h1 := hz i a j
      simp only [sumFin_eq'] at h1 ⊢
      have e1 : ∀ (F : Fin m → Fin m → Rat), ∑ p, ∑ r, c * F p r = c * ∑ p, ∑ r, F p r :=
        fun F => by simp only [Finset.mul_sum]
      simp only [mul_assoc] at h1 ⊢
      rw [e1, e1, h1]
    · funext i
      simp only [piDiff, pi1, pi2, sumFin_eq', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

theorem mem_cotSub {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    (v : Fin m → Rat) : v ∈ cotSub D f ↔ InCotensorDiff D f v := Iff.rfl

def zL {m : Nat} (D : FinCoalgData m) (z : Fin m → Fin m → Rat) (x : Fin m) :
    Fin m → Fin m → Rat := fun r j => ∑ p, D.Δ p x r * z p j

def zR {m : Nat} (D : FinCoalgData m) (z : Fin m → Fin m → Rat) (y : Fin m) :
    Fin m → Fin m → Rat := fun x' r => ∑ q, z x' q * D.Δ q r y

theorem zL_cot {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat) (hD : IsCoalg D)
    (z : Fin m → Fin m → Rat) (hz : InCotensor D f z) (x : Fin m) : InCotensor D f (zL D z x) := by
  obtain ⟨hA, _, _⟩ := hD
  simp only [InCotensor, sumFin_eq'] at hA hz ⊢
  intro i' a j
  simp only [zL]
  calc ∑ p, ∑ r, (∑ t, D.Δ t x p * z t j) * D.Δ p i' r * f a r
      = ∑ t, ∑ r, z t j * f a r * ∑ p, D.Δ t x p * D.Δ p i' r := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [front3]
        refine Finset.sum_congr rfl fun _ _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ p, D.Δ p x i' * ∑ t, ∑ r, z t j * D.Δ t p r * f a r := by
        simp only [← hA, Finset.mul_sum]
        conv_lhs => rw [front3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ p, D.Δ p x i' * ∑ q, ∑ s, z p q * D.Δ q s j * f a s := by simp only [hz]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [front3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring

theorem zR_cot {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat) (hD : IsCoalg D)
    (z : Fin m → Fin m → Rat) (hz : InCotensor D f z) (y : Fin m) : InCotensor D f (zR D z y) := by
  obtain ⟨hA, _, _⟩ := hD
  simp only [InCotensor, sumFin_eq'] at hA hz ⊢
  intro i a j
  simp only [zR]
  calc ∑ p, ∑ r, (∑ q, z p q * D.Δ q j y) * D.Δ p i r * f a r
      = ∑ q, D.Δ q j y * ∑ p, ∑ r, z p q * D.Δ p i r * f a r := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [front3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ q, D.Δ q j y * ∑ q', ∑ s, z i q' * D.Δ q' s q * f a s := by simp only [hz]
    _ = ∑ t, ∑ s, z i t * f a s * ∑ q', D.Δ t q' y * D.Δ q' s j := by
        simp only [hA, Finset.mul_sum]
        conv_rhs => rw [front3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [front3]
        refine Finset.sum_congr rfl fun _ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring

theorem zL_diff {m : Nat} (D : FinCoalgData m) (hD : IsCoalg D)
    (z : Fin m → Fin m → Rat) (x y : Fin m) :
    piDiff D (zL D z x) y = (∑ p, pi1 D z p * D.Δ p x y) - z x y := by
  obtain ⟨_, _, hR⟩ := hD
  simp only [sumFin_eq'] at hR
  simp only [piDiff, pi1, pi2, zL, sumFin_eq']
  congr 1
  · simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · calc ∑ r, D.ε r * ∑ p, D.Δ p x r * z p y = ∑ p, z p y * ∑ r, D.Δ p x r * D.ε r := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = _ := by
          simp only [hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem zR_diff {m : Nat} (D : FinCoalgData m) (hD : IsCoalg D)
    (z : Fin m → Fin m → Rat) (x y : Fin m) :
    piDiff D (zR D z y) x = z x y - ∑ q, pi2 D z q * D.Δ q x y := by
  obtain ⟨_, hL, _⟩ := hD
  simp only [sumFin_eq'] at hL
  simp only [piDiff, pi1, pi2, zR, sumFin_eq']
  congr 1
  · calc ∑ r, (∑ q, z x q * D.Δ q r y) * D.ε r = ∑ q, z x q * ∑ r, D.ε r * D.Δ q r y := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = _ := by
          simp only [hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem cot_coideal {m n p : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat) (hD : IsCoalg D)
    (P : Fin p → Fin m → Rat) (hP : ∀ v, InCotensorDiff D f v → applyLin P v = fun _ => 0)
    (z : Fin m → Fin m → Rat) (hz : InCotensor D f z) (a b : Fin p) :
    ∑ w, piDiff D z w * ∑ x, ∑ y, D.Δ w x y * P a x * P b y = 0 := by
  have hdec : ∀ x y, ∑ w, piDiff D z w * D.Δ w x y =
      piDiff D (zL D z x) y + piDiff D (zR D z y) x := by
    intro x y
    rw [zL_diff D hD, zR_diff D hD]
    simp only [piDiff, sub_mul, Finset.sum_sub_distrib]
    ring
  have h0L : ∀ x, ∑ y, P b y * piDiff D (zL D z x) y = 0 := fun x => by
    have := congrFun (hP _ ⟨_, zL_cot D f hD z hz x, rfl⟩) b
    simpa only [applyLin, sumFin_eq'] using this
  have h0R : ∀ y, ∑ x, P a x * piDiff D (zR D z y) x = 0 := fun y => by
    have := congrFun (hP _ ⟨_, zR_cot D f hD z hz y, rfl⟩) a
    simpa only [applyLin, sumFin_eq'] using this
  calc ∑ w, piDiff D z w * ∑ x, ∑ y, D.Δ w x y * P a x * P b y
      = ∑ x, ∑ y, (∑ w, piDiff D z w * D.Δ w x y) * P a x * P b y := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [front3, front3]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ x, P a x * (∑ y, P b y * piDiff D (zL D z x) y) +
          ∑ y, P b y * (∑ x, P a x * piDiff D (zR D z y) x) := by
        simp only [hdec, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
    _ = 0 := by simp only [h0L, h0R, mul_zero, Finset.sum_const_zero, add_zero]


theorem rinv_ker {m p : Nat} (P : Fin p → Fin m → Rat) (σ : Fin m → Fin p → Rat)
    (hσ : compMat P σ = fun a b => if a = b then 1 else 0) (k : Fin m) :
    applyLin P (fun w => (∑ c, σ w c * P c k) - if k = w then 1 else 0) = fun _ => 0 := by
  have hσ' : ∀ c k, ∑ w, P c w * σ w k = if c = k then 1 else 0 := fun c k => by
    have := congrFun (congrFun hσ c) k
    simpa only [compMat, sumFin_eq'] using this
  funext i
  simp only [applyLin, sumFin_eq', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ c, ∑ w, P i w * (σ w c * P c k) = (if i = c then 1 else 0) * P c k := fun c => by
    rw [← hσ' i c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    sub_self]

theorem eps_piDiff {m : Nat} (D : FinCoalgData m) (z : Fin m → Fin m → Rat) :
    ∑ w, D.ε w * piDiff D z w = 0 := by
  simp only [piDiff, pi1, pi2, sumFin_eq', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem applyLin_zero {m n : Nat} (h : Fin n → Fin m → Rat) :
    applyLin h (fun _ => 0) = fun _ => 0 := by
  funext a; simp [applyLin, sumFin_eq']

theorem part1b_ker {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) (hD : IsCoalg D) (hDc : IsCocomm D)
    (hreg : IsRegEpi D C f) : ∀ v : Fin m → Rat, InKer f v → InCotensorDiff D f v := by
  obtain ⟨p, P, σ, hσ, hPI⟩ := quot_basis (cotSub D f)
  have hP0 : ∀ v, InCotensorDiff D f v → applyLin P v = fun _ => 0 := fun v hv => (hPI v).2 hv
  have H : ∀ v : Fin m → Rat, applyLin P v = (fun _ => 0) →
      (∀ a b, ∑ w, v w * ∑ x, ∑ y, D.Δ w x y * P a x * P b y = 0) ∧ ∑ w, D.ε w * v w = 0 := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := (hPI v).1 hv
    exact ⟨cot_coideal D f hD P hP0 z hz, eps_piDiff D z⟩
  have hPhom := quot_hom D P σ hσ H
  have hE := coalg_transfer D _ P σ hD hPhom hσ
  have hEc := quot_cocomm D P σ hDc
  have coeq : ∀ z : Fin m → Fin m → Rat, InCotensor D f z →
      applyLin P (pi1 D z) = applyLin P (pi2 D z) := by
    intro z hz
    funext e
    have := congrFun (hP0 _ ⟨z, hz, rfl⟩) e
    rw [applyLin_piDiff] at this
    linarith
  obtain ⟨h, _, hhf, _⟩ := hreg.2 p _ hE hEc P hPhom coeq
  intro v hv
  apply (hPI v).1
  rw [← hhf, applyLin_comp, hv, applyLin_zero]

theorem part1b_surj {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) (hD : IsCoalg D) (hC : IsCoalg C) (hDc : IsCocomm D)
    (hCc : IsCocomm C) (hf : IsCoalgHom D C f)
    (hreg : IsRegEpi D C f) : IsSurj f := by
  obtain ⟨p, P, σ, hσ, hPI⟩ :=
    quot_basis (LinearMap.ker (Matrix.toLin' (Matrix.of f)))
  have hPI' : ∀ v, applyLin P v = (fun _ => 0) ↔ applyLin f v = fun _ => 0 := by
    intro v
    rw [hPI v, LinearMap.mem_ker, applyLin_eq_toLin']
    rfl
  obtain ⟨M, hM⟩ := factor_through f P fun v hv => (hPI' v).2 hv
  obtain ⟨hf1, hf2⟩ := hf
  simp only [sumFin_eq'] at hf1 hf2
  have H : ∀ v : Fin m → Rat, applyLin P v = (fun _ => 0) →
      (∀ a b, ∑ w, v w * ∑ x, ∑ y, D.Δ w x y * P a x * P b y = 0) ∧ ∑ w, D.ε w * v w = 0 := by
    intro v hv
    have hfv := (hPI' v).1 hv
    have hfv' : ∀ e, ∑ w, f e w * v w = 0 := fun e => by
      have := congrFun hfv e
      simpa only [applyLin, sumFin_eq'] using this
    have hPM : ∀ a x, P a x = ∑ c, M a c * f c x := fun a x => by
      rw [← hM]; simp only [compMat, sumFin_eq']
    constructor
    · intro a b
      have inner : ∀ w, ∑ x, ∑ y, D.Δ w x y * P a x * P b y =
          ∑ c, ∑ d, M a c * M b d * ∑ e, C.Δ e c d * f e w := by
        intro w
        simp only [hf1, hPM, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [front4, front4, Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
      simp only [inner]
      calc ∑ w, v w * ∑ c, ∑ d, M a c * M b d * ∑ e, C.Δ e c d * f e w
          = ∑ c, ∑ d, M a c * M b d * ∑ e, C.Δ e c d * ∑ w, f e w * v w := by
            simp only [Finset.mul_sum]
            conv_lhs => rw [back3]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            ring
        _ = 0 := by simp only [hfv', mul_zero, Finset.sum_const_zero]
    · calc ∑ w, D.ε w * v w = ∑ c, C.ε c * ∑ w, f c w * v w := by
            simp only [← hf2, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            ring
        _ = 0 := by simp only [hfv', mul_zero, Finset.sum_const_zero]
  have hf : IsCoalgHom D C f := ⟨fun k a b => by simpa only [sumFin_eq'] using hf1 k a b,
    fun k => by simpa only [sumFin_eq'] using hf2 k⟩
  have hPhom := quot_hom D P σ hσ H
  have hE := coalg_transfer D _ P σ hD hPhom hσ
  have hEc := quot_cocomm D P σ hDc
  have coeq : ∀ z : Fin m → Fin m → Rat, InCotensor D f z →
      applyLin P (pi1 D z) = applyLin P (pi2 D z) := by
    intro z hz
    rw [← hM, applyLin_comp, applyLin_comp, coeq_of_cot D f hD z hz]
  obtain ⟨h, hh, hhf, _⟩ := hreg.2 p _ hE hEc P hPhom coeq
  have hιP : compMat (compMat f σ) P = f := by
    funext c w
    have h1 := congrFun ((hPI' _).1 (rinv_ker P σ hσ w)) c
    simp only [applyLin, compMat, sumFin_eq', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_eq_zero] at h1
    rw [← h1]
    simp only [compMat, sumFin_eq', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hι := hom_transfer D _ C P f (compMat f σ) σ hPhom hf hσ hιP
  have hcomp := hom_comp C _ C h (compMat f σ) hh hι
  have hcf : compMat (compMat (compMat f σ) h) f = f := by
    rw [compMat_assoc, hhf, hιP]
  obtain ⟨h0, _, _, huniq⟩ := hreg.2 n C hC hCc f hf (coeq_of_cot D f hD)
  have e1 := huniq _ hcomp hcf
  have e2 := huniq _ (hom_id C) (compMat_id_left f)
  intro w
  refine ⟨applyLin σ (applyLin h w), ?_⟩
  rw [← applyLin_comp, ← applyLin_comp, e1, ← e2, applyLin_id]

def sumN : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_cast : ∀ (n : Nat) (F : Fin n → Nat),
    sumFin n (fun i => ((F i : Nat) : Rat)) = ((sumN n F : Nat) : Rat)
  | 0, _ => by simp [sumFin, sumN]
  | n + 1, F => by
    rw [sumFin, sumN, sumFin_cast n, Nat.cast_add]

theorem isCoalg_of_nat {n : Nat} (D : FinCoalgData n) (dN : Fin n → Fin n → Fin n → Nat)
    (eN : Fin n → Nat) (hΔ : ∀ k i j, D.Δ k i j = (dN k i j : Rat)) (hε : ∀ k, D.ε k = (eN k : Rat))
    (h1 : ∀ k i j l : Fin n, sumN n (fun p => dN k p l * dN p i j) = sumN n (fun p => dN k i p * dN p j l))
    (h2 : ∀ k j : Fin n, sumN n (fun i => eN i * dN k i j) = if k = j then 1 else 0)
    (h3 : ∀ k i : Fin n, sumN n (fun j => dN k i j * eN j) = if k = i then 1 else 0) :
    IsCoalg D := by
  refine ⟨fun k i j l => ?_, fun k j => ?_, fun k i => ?_⟩
  · simp only [hΔ, ← Nat.cast_mul, sumFin_cast, h1]
  · simp only [hΔ, hε, ← Nat.cast_mul, sumFin_cast, h2]
    split_ifs <;> simp
  · simp only [hΔ, hε, ← Nat.cast_mul, sumFin_cast, h3]
    split_ifs <;> simp

theorem isHom_of_nat {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat)
    (dN : Fin m → Fin m → Fin m → Nat) (deN : Fin m → Nat)
    (cN : Fin n → Fin n → Fin n → Nat) (ceN : Fin n → Nat) (fN : Fin n → Fin m → Nat)
    (hΔ : ∀ k i j, D.Δ k i j = (dN k i j : Rat)) (hε : ∀ k, D.ε k = (deN k : Rat))
    (hΔC : ∀ k i j, C.Δ k i j = (cN k i j : Rat)) (hεC : ∀ k, C.ε k = (ceN k : Rat))
    (hf : ∀ a k, f a k = (fN a k : Rat))
    (h1 : ∀ (k : Fin m) (a b : Fin n), sumN n (fun c => cN c a b * fN c k) =
      sumN m (fun i => sumN m (fun j => dN k i j * fN a i * fN b j)))
    (h2 : ∀ k : Fin m, sumN n (fun c => ceN c * fN c k) = deN k) :
    IsCoalgHom D C f := by
  refine ⟨fun k a b => ?_, fun k => ?_⟩
  · simp only [hΔ, hΔC, hf, ← Nat.cast_mul, sumFin_cast, h1]
  · simp only [hε, hεC, hf, ← Nat.cast_mul, sumFin_cast, h2]

def dD (k i j : Fin 6) : Nat :=
    match k.val, i.val, j.val with
    | 0, 0, 0 => 1
    | 1, 0, 1 => 1 | 1, 1, 0 => 1
    | 2, 0, 2 => 1 | 2, 2, 0 => 1
    | 3, 0, 3 => 1 | 3, 2, 2 => 1 | 3, 3, 0 => 1
    | 4, 0, 4 => 1 | 4, 1, 2 => 1 | 4, 2, 1 => 1 | 4, 4, 0 => 1
    | 5, 0, 5 => 1 | 5, 1, 3 => 1 | 5, 2, 4 => 1 | 5, 3, 1 => 1 | 5, 4, 2 => 1 | 5, 5, 0 => 1
    | _, _, _ => 0

def dC (k i j : Fin 3) : Nat :=
    match k.val, i.val, j.val with
    | 0, 0, 0 => 1
    | 1, 0, 1 => 1 | 1, 1, 0 => 1
    | 2, 0, 2 => 1 | 2, 2, 0 => 1
    | _, _, _ => 0

def dQ (k i j : Fin 4) : Nat :=
    match k.val, i.val, j.val with
    | 0, 0, 0 => 1
    | 1, 0, 1 => 1 | 1, 1, 0 => 1
    | 2, 0, 2 => 1 | 2, 2, 0 => 1
    | 3, 0, 3 => 1 | 3, 3, 0 => 1
    | _, _, _ => 0

def eN {n : Nat} (k : Fin n) : Nat := if k.val = 0 then 1 else 0

def fF (a : Fin 3) (k : Fin 6) : Nat :=
  match a.val, k.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 4 => 1
  | _, _ => 0

def fQ (a : Fin 4) (k : Fin 6) : Nat :=
  match a.val, k.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 4 => 1
  | 3, 5 => 1
  | _, _ => 0

theorem exD_Δ : ∀ k i j, exD.Δ k i j = (dD k i j : Rat) := by
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

theorem exC_Δ : ∀ k i j, exC.Δ k i j = (dC k i j : Rat) := by
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

theorem exQ_Δ : ∀ k i j, exQ.Δ k i j = (dQ k i j : Rat) := by
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

theorem exD_ε : ∀ k, exD.ε k = (eN k : Rat) := by
  intro k; fin_cases k <;> rfl

theorem exC_ε : ∀ k, exC.ε k = (eN k : Rat) := by
  intro k; fin_cases k <;> rfl

theorem exQ_ε : ∀ k, exQ.ε k = (eN k : Rat) := by
  intro k; fin_cases k <;> rfl

theorem exF_eq : ∀ a k, exF a k = (fF a k : Rat) := by
  intro a k; fin_cases a <;> fin_cases k <;> rfl

theorem exQMap_eq : ∀ a k, exQMap a k = (fQ a k : Rat) := by
  intro a k; fin_cases a <;> fin_cases k <;> rfl

theorem coalg_exD : IsCoalg exD := isCoalg_of_nat exD dD eN exD_Δ exD_ε (by decide) (by decide) (by decide)
theorem coalg_exC : IsCoalg exC := isCoalg_of_nat exC dC eN exC_Δ exC_ε (by decide) (by decide) (by decide)
theorem coalg_exQ : IsCoalg exQ := isCoalg_of_nat exQ dQ eN exQ_Δ exQ_ε (by decide) (by decide) (by decide)

theorem hom_exF : IsCoalgHom exD exC exF :=
  isHom_of_nat exD exC exF dD eN dC eN fF exD_Δ exD_ε exC_Δ exC_ε exF_eq (by decide) (by decide)

theorem hom_exQ : IsCoalgHom exD exQ exQMap :=
  isHom_of_nat exD exQ exQMap dD eN dQ eN fQ exD_Δ exD_ε exQ_Δ exQ_ε exQMap_eq (by decide) (by decide)

theorem cocomm_exD : IsCocomm exD := by unfold IsCocomm; decide
theorem cocomm_exC : IsCocomm exC := by unfold IsCocomm; decide
theorem cocomm_exQ : IsCocomm exQ := by unfold IsCocomm; decide

def exS (k : Fin 6) (a : Fin 3) : Rat :=
  match k.val, a.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 4, 2 => 1
  | _, _ => 0

theorem exS_rinv : compMat exF exS = fun a b => if a = b then 1 else 0 := by
  funext a b
  fin_cases a <;> fin_cases b <;> simp [compMat, sumFin_eq', Fin.sum_univ_succ, exF, exS]

theorem surj_exF : IsSurj exF := by
  intro w
  refine ⟨applyLin exS w, ?_⟩
  rw [← applyLin_comp, exS_rinv, applyLin_id]

theorem epi_exF : IsEpi exC exF := by
  intro p E _ _ g1 g2 _ _ h
  exact cancel_right exF exS exS_rinv g1 g2 h

theorem ker_exF : InKer exF exBasis5 := by
  funext a
  fin_cases a <;> simp [applyLin, sumFin_eq', Fin.sum_univ_succ, exF, exBasis5]

theorem cot_coord5 (z : Fin 6 → Fin 6 → Rat) (hz : InCotensor exD exF z) : piDiff exD z 5 = 0 := by
  have e1 := hz 2 2 0
  have e2 := hz 0 2 2
  have e3 := hz 2 1 2
  simp [sumFin_eq', Fin.sum_univ_succ, exD, exF] at e1 e2 e3
  simp [piDiff, pi1, pi2, sumFin_eq', exD]
  linarith

theorem not_cotdiff : ¬ InCotensorDiff exD exF exBasis5 := by
  rintro ⟨z, hz, hzv⟩
  have h1 := congrFun hzv 5
  rw [cot_coord5 z hz] at h1
  simp [exBasis5] at h1

theorem coeq_exQ : ∀ z : Fin 6 → Fin 6 → Rat, InCotensor exD exF z →
    applyLin exQMap (pi1 exD z) = applyLin exQMap (pi2 exD z) := by
  intro z hz
  have h5 := cot_coord5 z hz
  have e1 := hz 0 1 0
  have e2 := hz 0 2 0
  simp [sumFin_eq', Fin.sum_univ_succ, exD, exF] at e1 e2
  simp [piDiff, pi1, pi2, sumFin_eq', exD] at h5
  funext a
  fin_cases a <;> simp [applyLin, pi1, pi2, sumFin_eq', Fin.sum_univ_succ, exQMap, exD] <;> linarith

theorem no_factor : ¬ ∃ h : Fin 4 → Fin 3 → Rat, IsCoalgHom exC exQ h ∧ compMat h exF = exQMap := by
  rintro ⟨h, _, hh⟩
  have := congrFun (congrFun hh 3) 5
  simp [compMat, sumFin_eq', Fin.sum_univ_succ, exF, exQMap] at this

theorem not_regEpi : ¬ IsRegEpi exD exC exF := by
  intro hreg
  obtain ⟨h, hh, hhf, _⟩ := hreg.2 4 exQ coalg_exQ cocomm_exQ exQMap hom_exQ coeq_exQ
  exact no_factor ⟨h, hh, hhf⟩

theorem part4 : IsCoalg exD ∧ IsCoalg exC ∧ IsCoalg exQ ∧
      IsCocomm exD ∧ IsCocomm exC ∧ IsCocomm exQ ∧
      IsCoalgHom exD exC exF ∧ IsCoalgHom exD exQ exQMap ∧
      IsSurj exF ∧ IsEpi exC exF ∧
      InKer exF exBasis5 ∧ ¬ InCotensorDiff exD exF exBasis5 ∧
      ¬ IsRegEpi exD exC exF ∧
      (∀ z : Fin 6 → Fin 6 → Rat, InCotensor exD exF z →
        applyLin exQMap (pi1 exD z) = applyLin exQMap (pi2 exD z)) ∧
      ¬ ∃ h : Fin 4 → Fin 3 → Rat, IsCoalgHom exC exQ h ∧ compMat h exF = exQMap :=
  ⟨coalg_exD, coalg_exC, coalg_exQ, cocomm_exD, cocomm_exC, cocomm_exQ, hom_exF, hom_exQ,
    surj_exF, epi_exF, ker_exF, not_cotdiff, not_regEpi, coeq_exQ, no_factor⟩


theorem solution_aux : type_of% @OMA.S_mo_265462.main := by
  refine ⟨?_, ?_, ?_, ?_, part4⟩
  · intro m n D C f hD _ _ _ _
    refine ⟨fun l T g h hT hg hh hfgh t =>
      ⟨pair_cot D f T hT g h hg hh hfgh t, pair_pi1 D T hT g h hh t, pair_pi2 D T hT g h hg t⟩, ?_⟩
    rintro v ⟨z, hz, rfl⟩
    funext a
    rw [applyLin_piDiff, coeq_of_cot D f hD z hz, sub_self]
  · intro m n D C f hD hC hDc hCc hf
    exact ⟨fun hreg => ⟨part1b_surj D C f hD hC hDc hCc hf hreg, part1b_ker D C f hD hDc hreg⟩,
      fun h => part1b_rev D C f hD hf h.1 h.2⟩
  · intro m n D C f s hD _ hDc _ hf hsec
    exact part2 D C f s hD hDc hf hsec
  · intro m n D C f b _ _ hDc _ _ hb w hw
    exact part3 D f b hDc hb w hw

end OMA.S_mo_265462

theorem OMA.solution : type_of% @OMA.S_mo_265462.main := OMA.S_mo_265462.solution_aux
