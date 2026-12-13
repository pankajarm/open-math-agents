import OMAStatements.S_mo_296423
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_296423

section
variable {S : Type*} [CommRing S] {r : ℕ} (G : StdGradedRing S r)

theorem G_homog_cast {d d' : ℤ} {a : S} (h : d = d') (ha : G.homog d a) : G.homog d' a :=
  h ▸ ha

theorem G_homog_sum {ι : Type*} (s : Finset ι) (d : ℤ) (f : ι → S)
    (h : ∀ i ∈ s, G.homog d (f i)) : G.homog d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.homog_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact G.homog_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem G_homog_pow (x : S) (hx : G.homog 1 x) (e : ℕ) : G.homog (e : ℤ) (x ^ e) := by
  induction e with
  | zero => simpa using G.homog_one
  | succ e ih => rw [pow_succ]; exact G_homog_cast G (by push_cast; ring) (G.homog_mul ih hx)

def mono (b : ℕ) (w : Fin b → Fin (r + 1)) : S := ∏ t, G.gen (w t)

theorem mono_succ (b : ℕ) (w : Fin (b + 1) → Fin (r + 1)) :
    mono G (b + 1) w = G.gen (w 0) * mono G b (Fin.tail w) := by
  rw [mono, Fin.prod_univ_succ]; rfl

theorem mono_homog (b : ℕ) (w : Fin b → Fin (r + 1)) : G.homog (b : ℤ) (mono G b w) := by
  induction b with
  | zero => simpa [mono] using G.homog_one
  | succ b ih =>
    rw [mono_succ]
    exact G_homog_cast G (by push_cast; ring) (G.homog_mul (G.gen_deg (w 0)) (ih (Fin.tail w)))

theorem rep (a : ℕ) : ∀ (b : ℕ) (s : S), G.homog ((a + b : ℕ) : ℤ) s →
    ∃ c : (Fin b → Fin (r + 1)) → S, (∀ w, G.homog (a : ℤ) (c w)) ∧
      s = ∑ w, c w * mono G b w := by
  intro b
  induction b with
  | zero =>
    intro s hs
    refine ⟨fun _ => s, fun _ => by simpa using hs, ?_⟩
    simp [mono]
  | succ b ih =>
    intro s hs
    obtain ⟨c, hc, rfl⟩ := G.gen_deg1 (a + b) s (G_homog_cast G (by push_cast; ring) hs)
    choose c' hc' hc'eq using fun j => ih (c j) (hc j)
    refine ⟨fun w => c' (w 0) (Fin.tail w), fun w => hc' _ _, ?_⟩
    rw [← (Fin.consEquiv fun _ => Fin (r + 1)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc'eq j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, mono_succ, Fin.cons_zero, Fin.tail_cons]
    ring

def GHcomp {P Q M : GradedModule G} (f : GradedHom Q M) (g : GradedHom P Q) :
    GradedHom P M where
  toFun := f.toFun ∘ g.toFun
  map_add x y := by simp only [Function.comp, g.map_add, f.map_add]
  map_smul a x := by simp only [Function.comp, g.map_smul, f.map_smul]
  map_homog hx := f.map_homog (g.map_homog hx)

theorem tds_lin {k k' : ℕ} {n : Fin k → ℤ} {n' : Fin k' → ℤ}
    (f : GradedHom (twistDirectSum G n) (twistDirectSum G n')) (p : Fin k → S) (i : Fin k') :
    f.toFun p i = ∑ t, p t * f.toFun (Pi.single t 1) i := by
  classical
  let F : (Fin k → S) →+ (Fin k' → S) := AddMonoidHom.mk' (fun x => f.toFun x)
    (fun x y => f.map_add x y)
  have hp : p = ∑ t, p t • (Pi.single t (1 : S) : Fin k → S) := by
    funext s
    simp [Finset.sum_apply, Pi.single_apply]
  calc f.toFun p i = F p i := rfl
    _ = F (∑ t, p t • (Pi.single t (1 : S) : Fin k → S)) i := by rw [← hp]
    _ = ∑ t, F (p t • (Pi.single t (1 : S) : Fin k → S)) i := by
      rw [map_sum, Finset.sum_apply]
    _ = ∑ t, p t * f.toFun (Pi.single t 1) i := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact congrFun (f.map_smul (p t) (Pi.single t 1)) i

theorem part1 (M : GradedModule G) (hM : IsFinGen M) :
    ∃ (k : ℕ) (n : Fin k → ℤ) (f : GradedHom (twistDirectSum G n) M), IsGradedSurj f := by
  let _ := M.addCommGroup
  obtain ⟨k, deg, gen, hgen, hspan⟩ := hM
  have hsz : ∀ a, M.smul a 0 = 0 := by
    intro a
    have h : M.smul a (0 + 0) = M.smul a 0 + M.smul a 0 := M.smul_add a 0 0
    rw [add_zero] at h
    simpa using h
  have hss : ∀ a (s : Finset (Fin k)) (x : Fin k → M.carrier),
      M.smul a (∑ i ∈ s, x i) = ∑ i ∈ s, M.smul a (x i) := by
    intro a s x
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hsz a
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
      exact M.smul_add _ _ _
  have hhs : ∀ d (s : Finset (Fin k)) (x : Fin k → M.carrier),
      (∀ i ∈ s, M.homog d (x i)) → M.homog d (∑ i ∈ s, x i) := by
    intro d s x hx
    classical
    induction s using Finset.induction_on with
    | empty => exact M.homog_zero d
    | insert b s hb ih =>
      rw [Finset.sum_insert hb]
      exact M.homog_add (hx b (Finset.mem_insert_self b s))
        (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))
  refine ⟨k, fun i => -deg i, ⟨fun c => ∑ i, M.smul (c i) (gen i), ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    show ∑ i, M.smul (x i + y i) (gen i) =
      (∑ i, M.smul (x i) (gen i)) + ∑ i, M.smul (y i) (gen i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => M.add_smul _ _ _
  · intro a x
    show ∑ i, M.smul (a * x i) (gen i) = M.smul a (∑ i, M.smul (x i) (gen i))
    rw [hss]
    exact Finset.sum_congr rfl fun i _ => M.mul_smul _ _ _
  · intro d x hx
    apply hhs
    intro i _
    have := M.homog_smul (hx i) (hgen i)
    simpa using this
  · intro d m hm
    obtain ⟨c, hc, rfl⟩ := hspan d m hm
    refine ⟨c, fun i => ?_, rfl⟩
    simpa [sub_eq_add_neg] using hc i

theorem part2 {k : ℕ} (n : Fin k → ℤ) (N : ℤ) (hN : ∀ i, N ≤ n i) :
    ∃ (K : ℕ) (g : GradedHom (twistDirectSum G (fun _ : Fin K => N)) (twistDirectSum G n)),
      IsEventuallySurj g ∧ IsProjSurj g := by
  classical
  let I := Σ i : Fin k, (Fin (n i - N).toNat → Fin (r + 1))
  obtain ⟨e⟩ : Nonempty (I ≃ Fin (Fintype.card I)) := ⟨Fintype.equivFin I⟩
  have hcast : ∀ i, (((n i - N).toNat : ℕ) : ℤ) = n i - N := fun i =>
    Int.toNat_of_nonneg (by linarith [hN i])
  let g : GradedHom (twistDirectSum G (fun _ : Fin (Fintype.card I) => N))
      (twistDirectSum G n) :=
    { toFun := fun p i => ∑ w, p (e ⟨i, w⟩) * mono G (n i - N).toNat w
      map_add := by
        intro p q
        funext i
        show ∑ w, (p (e ⟨i, w⟩) + q (e ⟨i, w⟩)) * mono G (n i - N).toNat w =
          (∑ w, p (e ⟨i, w⟩) * mono G (n i - N).toNat w) +
            ∑ w, q (e ⟨i, w⟩) * mono G (n i - N).toNat w
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => add_mul _ _ _
      map_smul := by
        intro a p
        funext i
        show ∑ w, (a * p (e ⟨i, w⟩)) * mono G (n i - N).toNat w =
          a * ∑ w, p (e ⟨i, w⟩) * mono G (n i - N).toNat w
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => mul_assoc _ _ _
      map_homog := by
        intro d p hp i
        apply G_homog_sum
        intro w _
        exact G_homog_cast G (by rw [hcast]; ring)
          (G.homog_mul (hp (e ⟨i, w⟩)) (mono_homog G _ w)) }
  have es : ∀ d, -N ≤ d → ∀ m : Fin k → S, (∀ i, G.homog (d + n i) (m i)) →
      ∃ p : Fin (Fintype.card I) → S, (∀ q, G.homog (d + N) (p q)) ∧ g.toFun p = m := by
    intro d hd m hm
    have hc2 : ∀ i, (((d + N).toNat + (n i - N).toNat : ℕ) : ℤ) = d + n i := by
      intro i
      push_cast
      rw [Int.toNat_of_nonneg (by omega), hcast]
      ring
    choose c hc heq using fun i =>
      rep G (d + N).toNat (n i - N).toNat (m i) (G_homog_cast G (hc2 i).symm (hm i))
    refine ⟨fun q => c (e.symm q).1 (e.symm q).2,
      fun q => G_homog_cast G (Int.toNat_of_nonneg (by omega)) (hc _ _), ?_⟩
    funext i
    show ∑ w, c (e.symm (e ⟨i, w⟩)).1 (e.symm (e ⟨i, w⟩)).2 * mono G (n i - N).toNat w = m i
    rw [heq i]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : e.symm (e ⟨i, w⟩) = ⟨i, w⟩ := e.symm_apply_apply _
    rw [hw]
  refine ⟨Fintype.card I, g, ⟨-N, fun d hd m hm => es d hd m hm⟩, ?_⟩
  intro j d m hm
  have hm' : ∀ i, G.homog ((d + ((-N - d).toNat : ℕ)) + n i) (G.gen j ^ (-N - d).toNat * m i) :=
    fun i => G_homog_cast G (by ring)
      (G.homog_mul (G_homog_pow G _ (G.gen_deg j) (-N - d).toNat) (hm i))
  obtain ⟨p, hp, hpe⟩ := es (d + ((-N - d).toNat : ℕ)) (by omega) _ hm'
  exact ⟨(-N - d).toNat, p, hp, hpe⟩

theorem part3 (M : GradedModule G) (hM : IsFinGen M) :
    ∃ (N : ℤ) (K : ℕ) (h : GradedHom (twistDirectSum G (fun _ : Fin K => N)) M),
      IsEventuallySurj h ∧ IsProjSurj h := by
  obtain ⟨k, n, f, hf⟩ := part1 G M hM
  obtain ⟨K, g, ⟨d₀, hg⟩, hgp⟩ := part2 G n (-∑ i, |n i|) (fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |n i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := neg_abs_le (n i)
    linarith)
  refine ⟨_, K, GHcomp G f g, ⟨d₀, fun d hd m hm => ?_⟩, fun j d m hm => ?_⟩
  · obtain ⟨p', hp', rfl⟩ := hf d m hm
    obtain ⟨p, hp, rfl⟩ := hg d hd p' hp'
    exact ⟨p, hp, rfl⟩
  · obtain ⟨p', hp', rfl⟩ := hf d m hm
    obtain ⟨e, p, hp, hpe⟩ := hgp j d p' hp'
    refine ⟨e, p, hp, ?_⟩
    show f.toFun (g.toFun p) = _
    rw [hpe, f.map_smul]

theorem part4 (h1 : (1 : S) ≠ 0) (N : ℤ) (K : ℕ)
    (f : GradedHom (twistDirectSum G (fun _ : Fin K => N))
      (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1))) :
    ¬ IsGradedSurj f := by
  intro hs
  have m1h : (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1)).homog 0
      (fun i : Fin 2 => if i.1 = 0 then (1 : S) else 0) := by
    intro i
    fin_cases i
    · simpa using G.homog_one
    · simpa using G.homog_zero _
  have m2h : (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1)).homog (-1)
      (fun i : Fin 2 => if i.1 = 0 then (0 : S) else 1) := by
    intro i
    fin_cases i
    · simpa using G.homog_zero _
    · simpa using G.homog_one
  rcases lt_trichotomy N 0 with hN | hN | hN
  · obtain ⟨p, hp, hpe⟩ := hs 0 _ m1h
    have hz : ∀ t, p t = 0 := fun t => G.homog_neg_eq_zero (by simpa using hN) (hp t)
    have key := tds_lin G f p 0
    rw [hpe] at key
    simp [hz] at key
    exact h1 key
  · subst hN
    obtain ⟨p, hp, hpe⟩ := hs (-1) _ m2h
    have hz : ∀ t, p t = 0 := fun t => G.homog_neg_eq_zero (by norm_num) (hp t)
    have key := tds_lin G f p 1
    rw [hpe] at key
    simp [hz] at key
    exact h1 key
  · obtain ⟨p, hp, hpe⟩ := hs 0 _ m1h
    have hbasis : ∀ t, f.toFun (Pi.single t 1) 0 = 0 := by
      intro t
      have hh : (twistDirectSum G (fun _ : Fin K => N)).homog (-N) (Pi.single t (1 : S)) := by
        intro s
        by_cases hst : s = t
        · subst hst; simpa using G.homog_one
        · simpa [hst] using G.homog_zero _
      exact G.homog_neg_eq_zero (by simp; omega) (f.map_homog hh 0)
    have key := tds_lin G f p 0
    rw [hpe] at key
    simp [hbasis] at key
    exact h1 key

end

end OMA.S_mo_296423

theorem OMA.solution : type_of% @OMA.S_mo_296423.main := by
  intro S _ r G
  exact ⟨OMA.S_mo_296423.part1 G, fun k n N hN => OMA.S_mo_296423.part2 G n N hN,
    OMA.S_mo_296423.part3 G, fun h1 N K f => OMA.S_mo_296423.part4 G h1 N K f⟩
