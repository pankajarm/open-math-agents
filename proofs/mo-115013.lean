import OMAStatements.S_mo_115013
import Mathlib
-- Credit: @pankajarm

namespace OMA.X256w3B
open OMA.S_mo_115013

theorem sumFin_eq : ∀ {n : Nat} (f : Fin n → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← sumFin_eq]; rfl

theorem dotInt_eq {r : Nat} (m u : Fin r → Int) : dotInt m u = ∑ k, m k * u k :=
  sumFin_eq _

section cone
variable {r : Nat} (F : SmoothFan r) (c : Fin F.numCones)

theorem uni (i j : Fin r) :
    ∑ k, F.dualBasis c i k * F.ray (F.coneRays c j) k = if i = j then 1 else 0 := by
  have := F.unimodular c i j; rwa [dotInt_eq] at this

theorem udual (k l : Fin r) :
    ∑ i, F.dualBasis c i k * F.ray (F.coneRays c i) l = if k = l then 1 else 0 := by
  have := F.unimodular_dual c k l; rwa [sumFin_eq] at this

theorem recon_U (y : Fin r → Int) (j : Fin r) :
    ∑ k, (∑ i, F.dualBasis c i k * y i) * F.ray (F.coneRays c j) k = y j := by
  have h : ∀ i, ∑ k, F.dualBasis c i k * y i * F.ray (F.coneRays c j) k
      = (if i = j then 1 else 0) * y i := by
    intro i; rw [← uni F c i j, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [h]; simp

theorem recon_B (m : Fin r → Int) (k : Fin r) :
    ∑ i, F.dualBasis c i k * (∑ l, m l * F.ray (F.coneRays c i) l) = m k := by
  have h : ∀ l, ∑ i, F.dualBasis c i k * (m l * F.ray (F.coneRays c i) l)
      = (if k = l then 1 else 0) * m l := by
    intro l; rw [← udual F c k l, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [h]; simp

theorem recon_v (v : Fin r → Int) (l : Fin r) :
    ∑ j, (∑ k, F.dualBasis c j k * v k) * F.ray (F.coneRays c j) l = v l := by
  have h : ∀ k, ∑ j, F.dualBasis c j k * v k * F.ray (F.coneRays c j) l
      = (if k = l then 1 else 0) * v k := by
    intro k; rw [← udual F c k l, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [h]; simp

theorem pair_reg (ω : RegForms r) (j : Fin r) (α : MultiIdx r) :
    pairLog (regToLog F c ω) (F.ray (F.coneRays c j)) α = mulZ j (ω j) α := by
  unfold pairLog regToLog
  rw [dotInt_eq]; simp_rw [sumFin_eq]
  exact recon_U F c (fun i => mulZ i (ω i) α) j

end cone

theorem decAt_update {r : Nat} (i : Fin r) (β : MultiIdx r) :
    decAt i (Function.update β i (β i + 1)) = β := by
  funext j; by_cases h : j = i
  · subst h; simp [decAt]
  · simp [decAt, h]

theorem update_decAt {r : Nat} (i : Fin r) (α : MultiIdx r) (h : α i ≠ 0) :
    Function.update (decAt i α) i (decAt i α i + 1) = α := by
  funext j; by_cases hj : j = i
  · subst hj; simp [decAt]; omega
  · simp [decAt, hj]

theorem mulZ_update {r : Nat} (i : Fin r) (f : ChartRing r) (β : MultiIdx r) :
    mulZ i f (Function.update β i (β i + 1)) = f β := by
  unfold mulZ; rw [if_neg (by simp), decAt_update]

theorem mulZ_inj {r : Nat} (i : Fin r) (f g : ChartRing r) (h : mulZ i f = mulZ i g) :
    f = g := by
  funext β
  have := congrFun h (Function.update β i (β i + 1))
  rwa [mulZ_update, mulZ_update] at this

theorem mulZ_lift {r : Nat} (i : Fin r) (y : ChartRing r) (hy : ∀ α : MultiIdx r, α i = 0 → y α = 0) :
    mulZ i (fun β => y (Function.update β i (β i + 1))) = y := by
  funext α; unfold mulZ
  split_ifs with h
  · exact (hy α h).symm
  · simp only; rw [update_decAt i α h]

section part1
variable {r : Nat} (F : SmoothFan r) (c : Fin F.numCones)

theorem p1a (ω1 ω2 : RegForms r) (h : regToLog F c ω1 = regToLog F c ω2) : ω1 = ω2 := by
  funext i
  apply mulZ_inj i
  funext α
  rw [← pair_reg F c ω1 i α, ← pair_reg F c ω2 i α, h]

theorem p1b (ω : RegForms r) (i : Fin r) : (resMap F c (regToLog F c ω) i).1 = fun _ => 0 := by
  funext α
  show modZ i (pairLog (regToLog F c ω) (F.ray (F.coneRays c i))) α = 0
  unfold modZ; rw [pair_reg]; unfold mulZ
  split_ifs <;> rfl

theorem p1c (η : LogForms r) :
    (∀ i, (resMap F c η i).1 = fun _ => 0) ↔ ∃ ω, regToLog F c ω = η := by
  constructor
  · intro h
    have hi : ∀ i (α : MultiIdx r), α i = 0 → pairLog η (F.ray (F.coneRays c i)) α = 0 := by
      intro i α h0
      have := congrFun (h i) α
      change modZ i (pairLog η (F.ray (F.coneRays c i))) α = 0 at this
      unfold modZ at this; rwa [if_pos h0] at this
    refine ⟨fun i β => pairLog η (F.ray (F.coneRays c i)) (Function.update β i (β i + 1)), ?_⟩
    funext k α
    unfold regToLog
    rw [sumFin_eq]
    simp_rw [mulZ_lift _ _ (hi _)]
    unfold pairLog; simp_rw [dotInt_eq]
    exact recon_B F c (fun l => η l α) k
  · rintro ⟨ω, rfl⟩; exact p1b F c ω

theorem p1d (g : (i : Fin r) → BoundaryRing r i) : ∃ η, resMap F c η = g := by
  refine ⟨fun k α => ∑ i, F.dualBasis c i k * (g i).1 α, ?_⟩
  funext i
  apply Subtype.ext
  funext α
  show modZ i (pairLog _ (F.ray (F.coneRays c i))) α = (g i).1 α
  unfold modZ pairLog
  rw [dotInt_eq, recon_U F c (fun i => (g i).1 α) i]
  split_ifs with h
  · rfl
  · exact ((g i).2 α h).symm

end part1

theorem dot_sub {r : Nat} (m1 m2 u : Fin r → Int) :
    dotInt (fun k => m1 k - m2 k) u = dotInt m1 u - dotInt m2 u := by
  simp only [dotInt_eq, sub_mul, Finset.sum_sub_distrib]

theorem dot_neg {r : Nat} (m u : Fin r → Int) :
    dotInt (fun k => - m k) u = - dotInt m u := by
  simp only [dotInt_eq, neg_mul, Finset.sum_neg_distrib]

theorem dot_add {r : Nat} (m1 m2 u : Fin r → Int) :
    dotInt (fun k => m1 k + m2 k) u = dotInt m1 u + dotInt m2 u := by
  simp only [dotInt_eq, add_mul, Finset.sum_add_distrib]

theorem dot_zero {r : Nat} (u : Fin r → Int) : dotInt (fun _ => 0) u = 0 := by
  simp [dotInt_eq]

theorem dot_single {r : Nat} (m : Fin r → Int) (k : Fin r) :
    dotInt m (fun l => if l = k then 1 else 0) = m k := by
  simp [dotInt_eq]

theorem dot_rneg {r : Nat} (m u : Fin r → Int) :
    dotInt m (fun k => - u k) = - dotInt m u := by
  simp only [dotInt_eq, mul_neg, Finset.sum_neg_distrib]

theorem dot_smul {r : Nat} (m u : Fin r → Int) (t : Int) :
    dotInt m (fun k => t * u k) = t * dotInt m u := by
  simp only [dotInt_eq, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)

section part2
variable {r : Nat} (F : SmoothFan r)

theorem compl0 (m : Fin r → Int) (h : ∀ ρ, dotInt m (F.ray ρ) = 0) : m = fun _ => 0 :=
  F.complete m (fun ρ => le_of_eq (h ρ))

theorem p2a (m1 m2 : Fin r → Int) (h : divMap F m1 = divMap F m2) : m1 = m2 := by
  have := compl0 F (fun k => m1 k - m2 k) (fun ρ => by
    rw [dot_sub]; have := congrFun h ρ; unfold divMap at this; rw [this, sub_self])
  funext k; have := congrFun this k; linarith

theorem linEquiv_equiv : Equivalence (LinEquiv F) where
  refl D := ⟨fun _ => 0, fun ρ => by unfold divMap; rw [dot_zero, sub_self]⟩
  symm := by
    rintro D1 D2 ⟨m, hm⟩
    refine ⟨fun k => - m k, fun ρ => ?_⟩
    unfold divMap; rw [dot_neg]; have := hm ρ; unfold divMap at this; linarith
  trans := by
    rintro D1 D2 D3 ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨fun k => m k + m' k, fun ρ => ?_⟩
    unfold divMap; rw [dot_add]; have := hm ρ; have := hm' ρ; unfold divMap at *; linarith

theorem picProj_eq_iff (D1 D2 : Fin F.numRays → Int) :
    picProj F D1 = picProj F D2 ↔ LinEquiv F D1 D2 :=
  ⟨fun h => (linEquiv_equiv F).eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem p2b (D : Fin F.numRays → Int) : picProj F D = picZero F ↔ ∃ m, D = divMap F m := by
  unfold picZero; rw [picProj_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun k => - m k, funext fun ρ => ?_⟩
    unfold divMap; rw [dot_neg]; have := hm ρ; unfold divMap at this; linarith
  · rintro ⟨m, rfl⟩
    refine ⟨fun k => - m k, fun ρ => ?_⟩
    unfold divMap; rw [dot_neg]; ring

variable (c : Fin F.numCones)

theorem p2c1 (ω1 ω2 : RegForms r) (h : eulerIncl F c ω1 = eulerIncl F c ω2) : ω1 = ω2 := by
  have h1 := congrArg Subtype.val h
  funext i
  apply mulZ_inj i
  funext α
  have := congrFun (congrFun h1 (F.coneRays c i)) α
  change pairLog (regToLog F c ω1) (F.ray (F.coneRays c i)) α =
    pairLog (regToLog F c ω2) (F.ray (F.coneRays c i)) α at this
  rwa [pair_reg, pair_reg] at this

theorem p2c2 (ω : RegForms r) (α : MultiIdx r) : eulerProj F c (eulerIncl F c ω) α = picZero F :=
  (p2b F _).mpr ⟨fun k => regToLog F c ω k α, rfl⟩

theorem p2c3 (s : EulerMiddle F c) :
    (∀ α, eulerProj F c s α = picZero F) ↔ ∃ ω, eulerIncl F c ω = s := by
  constructor
  · intro h
    have hm : ∀ α, ∃ m, (fun ρ => s.1 ρ α) = divMap F m := fun α => (p2b F _).mp (h α)
    choose m hm using hm
    have hres : ∀ i, (resMap F c (fun k α => m α k) i).1 = fun _ => 0 := by
      intro i; funext α
      show modZ i (pairLog _ (F.ray (F.coneRays c i))) α = 0
      unfold modZ
      split_ifs with h0
      · have := congrFun (hm α) (F.coneRays c i)
        rw [s.2 i α h0] at this
        exact this.symm
      · rfl
    obtain ⟨ω, hω⟩ := (p1c F c _).mp hres
    refine ⟨ω, Subtype.ext ?_⟩
    funext ρ α
    show pairLog (regToLog F c ω) (F.ray ρ) α = s.1 ρ α
    rw [hω]
    exact (congrFun (hm α) ρ).symm
  · rintro ⟨ω, rfl⟩; exact p2c2 F c ω

theorem p2c4 (P : MultiIdx r → PicGroup F) : ∃ s, eulerProj F c s = P := by
  let D : MultiIdx r → Fin F.numRays → Int := fun α => (P α).out
  let m : MultiIdx r → Fin r → Int := fun α k =>
    ∑ i, F.dualBasis c i k * D α (F.coneRays c i)
  have hm : ∀ α i, divMap F (m α) (F.coneRays c i) = D α (F.coneRays c i) := by
    intro α i; unfold divMap; rw [dotInt_eq]
    exact recon_U F c (fun i => D α (F.coneRays c i)) i
  refine ⟨⟨fun ρ α => D α ρ - divMap F (m α) ρ, fun i α _ => by simp only; rw [hm, sub_self]⟩, ?_⟩
  funext α
  show picProj F (fun ρ => D α ρ - divMap F (m α) ρ) = P α
  have : P α = picProj F (D α) := (Quot.out_eq (P α)).symm
  rw [this, picProj_eq_iff]
  exact ⟨m α, fun ρ => by ring⟩

theorem p2d (hs : IsCentrallySymmetric F) (D : Fin F.numRays → Int)
    (h : LinEquiv F (canonicalDiv F) D) : totalDivDeg F D = -(F.numRays : Int) := by
  obtain ⟨opp, hopp, hray⟩ := hs
  obtain ⟨m, hm⟩ := h
  have hS : ∑ ρ, divMap F m ρ = 0 := by
    have e : ∑ ρ, divMap F m ρ = ∑ ρ, divMap F m (opp ρ) :=
      (Equiv.sum_comp (Function.Involutive.toPerm opp hopp) (fun ρ => divMap F m ρ)).symm
    have e2 : ∀ ρ, divMap F m (opp ρ) = - divMap F m ρ := by
      intro ρ; unfold divMap
      rw [show F.ray (opp ρ) = fun k => - F.ray ρ k from funext (hray ρ), dot_rneg]
    rw [Finset.sum_congr rfl (fun ρ _ => e2 ρ), Finset.sum_neg_distrib] at e
    linarith
  unfold totalDivDeg
  rw [sumFin_eq]
  have : ∀ ρ, D ρ = divMap F m ρ - 1 := by
    intro ρ; have := hm ρ; unfold canonicalDiv at this; linarith
  simp_rw [this]
  rw [Finset.sum_sub_distrib, hS]; simp

end part2

section part3
variable {r : Nat} (F : SmoothFan r)

theorem p3a (ρ : Fin F.numRays) (j1 j2 : Int) (m : Fin r → Int) (hj : j1 ≤ j2)
    (h : klyachkoCotang F ρ j2 m) : klyachkoCotang F ρ j1 m := by
  unfold klyachkoCotang at *
  by_cases h1 : j1 ≤ -1
  · rw [if_pos h1]; trivial
  rw [if_neg h1]
  rw [if_neg (by omega)] at h
  by_cases h2 : j1 = 0
  · rw [if_pos h2]
    by_cases h3 : j2 = 0
    · rwa [if_pos h3] at h
    · rw [if_neg h3] at h; subst h; exact dot_zero _
  · rw [if_neg h2]
    rwa [if_neg (by omega)] at h

theorem basis_zero (c : Fin F.numCones) (m : Fin r → Int)
    (h : ∀ i, dotInt m (F.ray (F.coneRays c i)) = 0) : m = fun _ => 0 := by
  funext k
  rw [← recon_B F c m k]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [← dotInt_eq, h i, mul_zero]

theorem p3b (c : Fin F.numCones) (i : Fin r) (j : Int) (m : Fin r → Int) :
    klyachkoCotang F (F.coneRays c i) j m ↔
        (∀ i' : Fin r,
          (j ≥ 1 → dotInt m (F.ray (F.coneRays c i')) = 0) ∧
          (j = 0 → i' = i → dotInt m (F.ray (F.coneRays c i')) = 0)) := by
  unfold klyachkoCotang
  by_cases h1 : j ≤ -1
  · rw [if_pos h1]; simp only [true_iff]; intro i'; exact ⟨fun h => by omega, fun h => by omega⟩
  rw [if_neg h1]
  by_cases h2 : j = 0
  · rw [if_pos h2]; subst h2
    constructor
    · intro h i'; exact ⟨fun h => by omega, fun _ hi => hi ▸ h⟩
    · intro h; exact (h i).2 rfl rfl
  · rw [if_neg h2]
    constructor
    · rintro rfl i'; exact ⟨fun _ => dot_zero _, fun h => absurd h h2⟩
    · intro h; exact basis_zero F c m (fun i' => (h i').1 (by omega))

theorem p3c (ρ : Fin F.numRays) (j : Int) (m : Fin r → Int) :
    klyachkoCotang F ρ j m ↔ ∀ v, klyachkoTang F ρ (1 - j) v → dotInt m v = 0 := by
  unfold klyachkoCotang klyachkoTang
  by_cases h1 : j ≤ -1
  · rw [if_pos h1]
    simp only [if_neg (show ¬ (1 - j ≤ 0) by omega), if_neg (show ¬ (1 - j = 1) by omega)]
    simp only [true_iff]; rintro v rfl
    simp [dotInt_eq]
  rw [if_neg h1]
  by_cases h2 : j = 0
  · rw [if_pos h2]
    simp only [if_neg (show ¬ (1 - j ≤ 0) by omega), if_pos (show (1 - j = 1) by omega)]
    constructor
    · rintro h v ⟨t, rfl⟩; rw [dot_smul, h, mul_zero]
    · intro h; have := h (F.ray ρ) ⟨1, by simp⟩; exact this
  · rw [if_neg h2]
    simp only [if_pos (show (1 - j ≤ 0) by omega)]
    constructor
    · rintro rfl v _; exact dot_zero _
    · intro h; funext k; rw [← dot_single m k]; exact h _ trivial

theorem p3d (ρ : Fin F.numRays) (j : Int) (v : Fin r → Int) :
    klyachkoTang F ρ j v ↔ ∀ m, klyachkoCotang F ρ (1 - j) m → dotInt m v = 0 := by
  unfold klyachkoCotang klyachkoTang
  by_cases h1 : j ≤ 0
  · rw [if_pos h1]
    simp only [if_neg (show ¬ (1 - j ≤ -1) by omega), if_neg (show ¬ (1 - j = 0) by omega)]
    simp only [true_iff]; rintro m rfl; exact dot_zero _
  rw [if_neg h1]
  by_cases h2 : j = 1
  · rw [if_pos h2]
    simp only [if_neg (show ¬ (1 - j ≤ -1) by omega), if_pos (show (1 - j = 0) by omega)]
    constructor
    · rintro ⟨t, rfl⟩ m hm; rw [dot_smul, hm, mul_zero]
    · intro h
      obtain ⟨c, i, rfl⟩ := F.ray_in_cone ρ
      refine ⟨dotInt (F.dualBasis c i) v, funext fun l => ?_⟩
      rw [← recon_v F c v l, Finset.sum_eq_single i]
      · rw [dotInt_eq]
      · intro j _ hji
        have := h (F.dualBasis c j) (by rw [dotInt_eq, uni, if_neg hji])
        rw [dotInt_eq] at this; rw [this, zero_mul]
      · simp
  · rw [if_neg h2]
    simp only [if_pos (show (1 - j ≤ -1) by omega)]
    constructor
    · rintro rfl m _; simp [dotInt_eq]
    · intro h; funext k
      have := h (fun l => if l = k then 1 else 0) trivial
      rw [dotInt_eq] at this; simpa using this

theorem p3e (m v : Fin r → Int) (h : klyachkoGlobalCotang F m v) : v = fun _ => 0 := by
  unfold klyachkoGlobalCotang klyachkoCotang at h
  by_cases hp : ∃ ρ, 1 ≤ -dotInt m (F.ray ρ)
  · obtain ⟨ρ, hρ⟩ := hp
    have := h ρ
    rwa [if_neg (by omega), if_neg (by omega)] at this
  · push Not at hp
    have hm : (fun k => - m k) = fun _ => 0 :=
      F.complete _ (fun ρ => by rw [dot_neg]; have := hp ρ; omega)
    have hm0 : ∀ ρ, dotInt m (F.ray ρ) = 0 := by
      intro ρ
      have : m = fun _ => 0 := funext fun k => by have := congrFun hm k; simp at this; exact this
      rw [this]; exact dot_zero _
    apply compl0 F v
    intro ρ
    have := h ρ
    rw [hm0 ρ, neg_zero, if_neg (by omega), if_pos rfl] at this
    rw [dotInt_eq] at this ⊢
    rw [← this]

theorem p3w (W : WeylFan r) (w : Fin W.weylOrder) (ρ : Fin W.fan.numRays) (j : Int)
    (m : Fin r → Int) :
    klyachkoCotang W.fan (W.actRay w ρ) j (W.actM w m) ↔ klyachkoCotang W.fan ρ j m := by
  unfold klyachkoCotang
  rw [← W.ray_equiv, W.pairing_inv]
  split_ifs
  · rfl
  · rfl
  · constructor
    · intro h; apply W.actM_inj w; rw [h, W.actM_zero]
    · rintro rfl; exact W.actM_zero w

end part3

/-- opposite ray for A1 -/
def oppA1 (ρ : Fin 2) : Fin 2 := ⟨1 - ρ.1, by omega⟩

theorem a1_sym : IsCentrallySymmetric weylFanA1.fan :=
  ⟨oppA1, (by decide : ∀ ρ : Fin 2, oppA1 (oppA1 ρ) = ρ),
    (by decide : ∀ (ρ : Fin 2) (k : Fin 1), weylFanA1.fan.ray (oppA1 ρ) k = - weylFanA1.fan.ray ρ k)⟩

theorem a1_deg : totalDivDeg weylFanA1.fan (canonicalDiv weylFanA1.fan) = -2 := by decide

theorem a1_wd (D1 D2 : Fin 2 → Int) (h : LinEquiv weylFanA1.fan D1 D2) :
    D1 0 + D1 1 = D2 0 + D2 1 := by
  obtain ⟨m, hm⟩ := h
  have h0 := hm (0 : Fin 2)
  have h1 := hm (1 : Fin 2)
  simp [divMap, dotInt, sumFin, weylFanA1] at h0 h1
  linarith

theorem a1_pic : ∃ (deg : PicGroup weylFanA1.fan → Int) (inv : Int → PicGroup weylFanA1.fan),
    (∀ p, inv (deg p) = p) ∧ (∀ d, deg (inv d) = d) := by
  refine ⟨Quot.lift (fun D : Fin 2 → Int => D 0 + D 1) a1_wd,
    fun d => picProj weylFanA1.fan (fun ρ : Fin 2 => if ρ.1 = 0 then d else 0), ?_, ?_⟩
  · intro p
    induction p using Quot.ind with
    | mk D =>
      apply Quot.sound
      refine ⟨fun _ => - D (1 : Fin 2), fun ρ => ?_⟩
      fin_cases ρ <;> simp [divMap, dotInt, sumFin, weylFanA1]
  · intro d; show (if (0 : Fin 2).1 = 0 then d else 0) + (if (1 : Fin 2).1 = 0 then d else 0) = d
    simp

/-- The A2 Weyl fan. -/
def wA2 : WeylFan 2 where
  fan := {
    numRays := 6
    ray := rayA2
    numCones := 6
    hasCone := by decide
    coneRays := coneRaysA2
    dualBasis := dualBasisA2
    unimodular := by decide
    unimodular_dual := by decide
    coneRays_inj := by decide
    ray_in_cone := fun ρ => ⟨ρ, 0, rfl⟩
    complete := fun m hm => by
      have h0 := hm 0
      have h1 := hm 1
      have h3 := hm 3
      have h4 := hm 4
      simp [dotInt, sumFin, rayA2] at h0 h1 h3 h4
      funext k; fin_cases k <;> simp <;> omega }
  weylOrder := 6
  actN := actNA2
  actM := actMA2
  actRay := actRayA2
  actM_zero := by decide
  actM_inj := fun w m1 m2 h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    funext k
    fin_cases w <;> fin_cases k <;> simp [actMA2] at h0 h1 ⊢ <;> omega
  pairing_inv := fun w m u => by
    fin_cases w <;> simp [dotInt, sumFin, actMA2, actNA2] <;> ring
  ray_equiv := fun w ρ => by
    funext k; revert w ρ k; decide

/-- opposite ray for A2 -/
def oppA2 (ρ : Fin 6) : Fin 6 := ⟨(ρ.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩

theorem a2_sym : IsCentrallySymmetric wA2.fan :=
  ⟨oppA2, (by decide : ∀ ρ : Fin 6, oppA2 (oppA2 ρ) = ρ),
    (by decide : ∀ (ρ : Fin 6) (k : Fin 2), wA2.fan.ray (oppA2 ρ) k = - wA2.fan.ray ρ k)⟩

theorem a2_deg : totalDivDeg wA2.fan (canonicalDiv wA2.fan) = -6 := by decide

/-- normal form -/
def nfA2 (D : Fin 6 → Int) : Fin 4 → Int :=
  ![D 2 + D 0 - D 1, D 3 + D 0, D 4 + D 1, D 5 - D 0 + D 1]

theorem a2_wd (D1 D2 : Fin 6 → Int) (h : LinEquiv wA2.fan D1 D2) : nfA2 D1 = nfA2 D2 := by
  obtain ⟨m, hm⟩ := h
  have h0 := hm (0 : Fin 6)
  have h1 := hm (1 : Fin 6)
  have h2 := hm (2 : Fin 6)
  have h3 := hm (3 : Fin 6)
  have h4 := hm (4 : Fin 6)
  have h5 := hm (5 : Fin 6)
  simp [divMap, dotInt, sumFin, wA2, rayA2] at h0 h1 h2 h3 h4 h5
  funext k; fin_cases k <;> simp [nfA2] <;> linarith

theorem a2_pic : ∃ (toZ4 : PicGroup wA2.fan → (Fin 4 → Int)) (ofZ4 : (Fin 4 → Int) → PicGroup wA2.fan),
    (∀ p, ofZ4 (toZ4 p) = p) ∧ (∀ v, toZ4 (ofZ4 v) = v) := by
  refine ⟨Quot.lift nfA2 a2_wd,
    fun v => picProj wA2.fan (![0, 0, v 0, v 1, v 2, v 3] : Fin 6 → Int), ?_, ?_⟩
  · intro p
    induction p using Quot.ind with
    | mk D =>
      apply Quot.sound
      refine ⟨![D (0 : Fin 6), D (1 : Fin 6)], fun ρ => ?_⟩
      fin_cases ρ <;> simp [divMap, dotInt, sumFin, wA2, rayA2, nfA2] <;> ring
  · intro v
    show nfA2 ![0, 0, v 0, v 1, v 2, v 3] = v
    funext k; fin_cases k <;> simp [nfA2]

theorem a2_all : ∃ W : WeylFan 2,
      ∃ (hr : W.fan.numRays = 6) (hc : W.fan.numCones = 6) (hw : W.weylOrder = 6),
        (∀ ρ : Fin 6, W.fan.ray ⟨ρ.1, hr.symm ▸ ρ.2⟩ = rayA2 ρ) ∧
        (∀ c : Fin 6, ∀ i : Fin 2, (W.fan.coneRays ⟨c.1, hc.symm ▸ c.2⟩ i).1 = (coneRaysA2 c i).1) ∧
        (∀ c : Fin 6, ∀ i : Fin 2, W.fan.dualBasis ⟨c.1, hc.symm ▸ c.2⟩ i = dualBasisA2 c i) ∧
        (∀ w : Fin 6, ∀ u, W.actN ⟨w.1, hw.symm ▸ w.2⟩ u = actNA2 w u) ∧
        (∀ w : Fin 6, ∀ m, W.actM ⟨w.1, hw.symm ▸ w.2⟩ m = actMA2 w m) ∧
        (∀ w ρ : Fin 6, (W.actRay ⟨w.1, hw.symm ▸ w.2⟩ ⟨ρ.1, hr.symm ▸ ρ.2⟩).1 = (actRayA2 w ρ).1) ∧
        IsCentrallySymmetric W.fan ∧
        totalDivDeg W.fan (canonicalDiv W.fan) = -6 ∧
        ∃ (toZ4 : PicGroup W.fan → (Fin 4 → Int)) (ofZ4 : (Fin 4 → Int) → PicGroup W.fan),
          (∀ p, ofZ4 (toZ4 p) = p) ∧ (∀ v, toZ4 (ofZ4 v) = v) :=
  ⟨wA2, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, a2_sym, a2_deg, a2_pic⟩

end OMA.X256w3B

theorem OMA.solution : type_of% @OMA.S_mo_115013.main :=
  ⟨fun F c => ⟨OMA.X256w3B.p1a F c, OMA.X256w3B.p1b F c, OMA.X256w3B.p1c F c,
      OMA.X256w3B.p1d F c⟩,
    fun F => ⟨OMA.X256w3B.p2a F, OMA.X256w3B.p2b F,
      fun c => ⟨OMA.X256w3B.p2c1 F c, OMA.X256w3B.p2c2 F c, OMA.X256w3B.p2c3 F c,
        OMA.X256w3B.p2c4 F c⟩, OMA.X256w3B.p2d F⟩,
    fun F => ⟨OMA.X256w3B.p3a F, OMA.X256w3B.p3b F, OMA.X256w3B.p3c F, OMA.X256w3B.p3d F,
      OMA.X256w3B.p3e F⟩,
    fun W w ρ j m => OMA.X256w3B.p3w W w ρ j m,
    ⟨OMA.X256w3B.a1_sym, OMA.X256w3B.a1_deg, OMA.X256w3B.a1_pic⟩,
    OMA.X256w3B.a2_all⟩
