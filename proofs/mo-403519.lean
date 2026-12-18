import OMAStatements.S_mo_403519

open OMA.S_mo_403519

private def dualMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x :=
    { toFun := fun y => (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
      map_add' := fun y z => by ext <;> dsimp <;> ring
      map_smul' := fun r y => by ext <;> dsimp <;> ring }
  map_add' x y := by
    ext <;> dsimp <;> ring
  map_smul' r x := by
    ext <;> dsimp <;> ring

private def dualProj (k : ℤ) (i : ℤ) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (if i = 0 then x.1 else 0, if i = k then x.2 else 0)
  map_add' x y := by
    ext <;> dsimp <;> split_ifs <;> ring
  map_smul' r x := by
    ext <;> dsimp <;> split_ifs <;> ring

private def dualKoszul (k : ℤ) (hk : k ≠ 0) :
    KoszulAlgebra (ModuleCat.of ℚ (ℚ × ℚ)) where
  mul := dualMul
  unit := (1, 0)
  assoc a b c := by
    ext <;> simp [dualMul] <;> ring
  unit_mul a := by
    ext <;> simp [dualMul]
  mul_unit a := by
    ext <;> simp [dualMul]
  proj := dualProj k
  proj_proj i j a := by
    ext <;> simp [dualProj] <;> split_ifs <;> simp_all
  finite_sum a := by
    refine ⟨{0, k}, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      ext <;> simp [dualProj, hi.1, hi.2]
    · rw [Finset.sum_pair hk.symm]
      ext <;> simp [dualProj, hk, hk.symm]
  unit_degree := by
    ext <;> simp [dualProj]
  mul_degree i j a b ha hb := by
    have ha1 : (if i = 0 then a.1 else 0) = a.1 := congrArg Prod.fst ha
    have ha2 : (if i = k then a.2 else 0) = a.2 := congrArg Prod.snd ha
    have hb1 : (if j = 0 then b.1 else 0) = b.1 := congrArg Prod.fst hb
    have hb2 : (if j = k then b.2 else 0) = b.2 := congrArg Prod.snd hb
    ext
    · simp only [dualProj, dualMul, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi0 : i = 0
      · by_cases hj0 : j = 0
        · simp [hi0, hj0]
        · simp [hj0] at hb1; simp [← hb1]
      · simp [hi0] at ha1; simp [← ha1]
    · simp only [dualProj, dualMul, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : a.1 * b.2 = 0
      · by_cases h2 : a.2 * b.1 = 0
        · simp [h1, h2]
        · have ha2' : a.2 ≠ 0 := fun h => h2 (by simp [h])
          have hb1' : b.1 ≠ 0 := fun h => h2 (by simp [h])
          have hik : i = k := by by_contra h; simp [h] at ha2; exact ha2' ha2.symm
          have hj0 : j = 0 := by by_contra h; simp [h] at hb1; exact hb1' hb1.symm
          simp [hik, hj0]
      · have ha1' : a.1 ≠ 0 := fun h => h1 (by simp [h])
        have hb2' : b.2 ≠ 0 := fun h => h1 (by simp [h])
        have hi0 : i = 0 := by by_contra h; simp [h] at ha1; exact ha1' ha1.symm
        have hjk : j = k := by by_contra h; simp [h] at hb2; exact hb2' hb2.symm
        simp [hi0, hjk]
  koszul i j a b ha hb := by
    have ha1 : (if i = 0 then a.1 else 0) = a.1 := congrArg Prod.fst ha
    have ha2 : (if i = k then a.2 else 0) = a.2 := congrArg Prod.snd ha
    have hb1 : (if j = 0 then b.1 else 0) = b.1 := congrArg Prod.fst hb
    have hb2 : (if j = k then b.2 else 0) = b.2 := congrArg Prod.snd hb
    by_cases hij : Even (i * j)
    · simp only [hij, ↓reduceIte]
      ext <;> simp [dualMul] <;> ring
    · simp only [hij, ↓reduceIte]
      have hi0 : i ≠ 0 := fun h => hij (by simp [h])
      have hj0 : j ≠ 0 := fun h => hij (by simp [h])
      simp [hi0] at ha1
      simp [hj0] at hb1
      ext <;> simp [dualMul, ← ha1, ← hb1]

private def prodAction {P : Presentation ℚ} {ι : Type}
    (M : ι → ModuleCat.{0} ℚ) (A : ∀ i, Model P (M i)) (k : ℕ) (g : P.Gen k) :
    MultilinearMap ℚ (fun _ : Fin k => (ModuleCat.of ℚ (∀ j, M j))) (ModuleCat.of ℚ (∀ j, M j)) where
  toFun v j := (A j).action k g (fun l => v l j)
  map_update_add' v l a b := by
    funext j
    simp only [Pi.add_apply]
    have h1 : (fun m => Function.update v l (a + b) m j) =
        Function.update (fun m => v m j) l (a j + b j) := by
      funext m; by_cases hm : m = l <;> simp [hm]
    have h2 : (fun m => Function.update v l a m j) =
        Function.update (fun m => v m j) l (a j) := by
      funext m; by_cases hm : m = l <;> simp [hm]
    have h3 : (fun m => Function.update v l b m j) =
        Function.update (fun m => v m j) l (b j) := by
      funext m; by_cases hm : m = l <;> simp [hm]
    rw [h1, h2, h3, MultilinearMap.map_update_add]
  map_update_smul' v l r a := by
    funext j
    simp only [Pi.smul_apply]
    have h1 : (fun m => Function.update v l (r • a) m j) =
        Function.update (fun m => v m j) l (r • a j) := by
      funext m; by_cases hm : m = l <;> simp [hm]
    have h2 : (fun m => Function.update v l a m j) =
        Function.update (fun m => v m j) l (a j) := by
      funext m; by_cases hm : m = l <;> simp [hm]
    rw [h1, h2, MultilinearMap.map_update_smul]

private lemma eval_pi {P : Presentation ℚ} {ι : Type}
    (M : ι → ModuleCat.{0} ℚ) (A : ∀ i, Model P (M i))
    {n : ℕ} (t : Tree P.Gen n) (x : Fin n → (∀ i, M i)) (i : ι) :
    t.eval (M := ModuleCat.of ℚ (∀ j, M j)) (prodAction M A) x i =
    t.eval (A i).action (fun l => x l i) := by
  induction t with
  | input l => rfl
  | node g children ih =>
    dsimp [Tree.eval, prodAction]
    congr 1
    funext l
    exact ih l

private def prodModel {P : Presentation ℚ} {ι : Type}
    (M : ι → ModuleCat.{0} ℚ) (A : ∀ i, Model P (M i)) :
    Model P (ModuleCat.of ℚ (∀ i, M i)) where
  action := prodAction M A
  respects n r x := by
    funext i
    have hsum : ∀ (f : OperadicTree P.Gen n →₀ ℚ),
        (f.sum (fun t a => a • t.1.eval (M := ModuleCat.of ℚ (∀ j, M j)) (prodAction M A) x)) i =
        f.sum (fun t a => a • t.1.eval (A i).action (fun l => x l i)) := by
      intro f
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [eval_pi]
    rw [hsum, hsum]
    exact (A i).respects n r (fun l => x l i)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403519.main) := by
  intro h
  obtain ⟨D⟩ := h ℚ
  let ι := {k : ℤ // k ≠ 0}
  let M : ι → ModuleCat.{0} ℚ := fun _ => ModuleCat.of ℚ (ℚ × ℚ)
  let K : ∀ i : ι, KoszulAlgebra (M i) := fun i => dualKoszul i.1 i.2
  let A : ∀ i : ι, Model D.presentation (M i) := fun i => (D.identify (M i)).symm (K i)
  let Aprod : Model D.presentation (ModuleCat.of ℚ (∀ i : ι, M i)) := prodModel M A
  let Kprod : KoszulAlgebra (ModuleCat.of ℚ (∀ i : ι, M i)) := D.identify _ Aprod
  let a : ∀ i : ι, M i := fun _ => (0, 1)
  obtain ⟨s, hs, _⟩ := Kprod.finite_sum a
  have hex : ∃ k : ℤ, k ≠ 0 ∧ k ∉ s := by
    by_cases hne : s.Nonempty
    · refine ⟨max 1 (s.max' hne + 1), by omega, ?_⟩
      intro hmem
      have hle := Finset.le_max' s _ hmem
      omega
    · refine ⟨1, by omega, ?_⟩
      simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  obtain ⟨k, hk0, hks⟩ := hex
  let i : ι := ⟨k, hk0⟩
  let ev : (ModuleCat.of ℚ (∀ j : ι, M j)) →ₗ[ℚ] (M i) := LinearMap.proj i
  have hpresM : Aprod.Preserves (A i) ev := by
    intro n g x
    rfl
  have hpresK : Kprod.Preserves (K i) ev := by
    have h1 := (D.preserves Aprod (A i) ev).mp hpresM
    simpa [Kprod, A] using h1
  have hzero : Kprod.proj k a = 0 := hs k hks
  have heq : ev (Kprod.proj k a) = (K i).proj k (ev a) := hpresK.2.2 k a
  rw [hzero, map_zero] at heq
  have hval : (K i).proj k (ev a) = ((0 : ℚ), (1 : ℚ)) := by
    ext <;> simp [K, dualKoszul, dualProj, ev, a, i]
  rw [hval] at heq
  have h01 : (0 : ℚ) = 1 := congrArg Prod.snd heq
  norm_num at h01
