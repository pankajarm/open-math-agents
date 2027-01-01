import OMAStatements.S_mo_410561_c2
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

open OMA.S_mo_410561_c2 CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_410561_c2.main := by
  intro C _ _ X A i n base step top
  obtain ⟨p, hp⟩ := top
  constructor
  · intro d hd
    have vanish (k : ℕ) : i k ≫ (d ^ k : End X) = 0 := by
      induction k with
      | zero => rw [base, zero_comp]
      | succ k ih =>
        obtain ⟨g, hg⟩ := hd k
        rw [pow_succ, End.mul_def, ← Category.assoc, hg, Category.assoc, ih, comp_zero]
    have nil : d ^ n = 0 := by
      have h := congrArg (fun a : A n ⟶ X => p ≫ a) (vanish n)
      simpa only [← Category.assoc, hp, Category.id_comp, comp_zero] using h
    exact ⟨nil, (show IsNilpotent d from ⟨n, nil⟩).isUnit_one_add⟩
  let good (u : (End X)ˣ) := Drops i ((u : End X) - 1)
  have up (u : (End X)ˣ) (h : good u) (k : ℕ) :
      ∃ g : A (k+1) ⟶ A k, i (k+1) ≫ (u : End X) = g ≫ i k + i (k+1) := by
    obtain ⟨g,hg⟩ := h k
    change i (k+1) ≫ (End.asHom (u : End X) - 𝟙 X) = _ at hg
    rw [Preadditive.comp_sub, Category.comp_id] at hg
    exact ⟨g, sub_eq_iff_eq_add.mp hg⟩
  have preserve (u : (End X)ˣ) (h : good u) (k : ℕ) :
      ∃ b : A k ⟶ A k, i k ≫ (u : End X) = b ≫ i k := by
    cases k with
    | zero => exact ⟨0, by simp [base]⟩
    | succ k =>
      obtain ⟨g,hg⟩ := up u h k
      obtain ⟨e,he⟩ := step k
      exact ⟨g ≫ e + 𝟙 _, by rw [hg, he, Preadditive.add_comp,
        Category.assoc, Category.id_comp]⟩
  have mult (u v : (End X)ˣ) (hu : good u) (hv : good v) : good (u*v) := by
    intro k
    obtain ⟨g,hg⟩ := up v hv k
    obtain ⟨b,hb⟩ := preserve u hu k
    obtain ⟨a,ha⟩ := up u hu k
    refine ⟨g ≫ b + a, ?_⟩
    change i (k+1) ≫ (((v : End X) ≫ (u : End X)) - 𝟙 X) = _
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hg,
      Preadditive.add_comp, Category.assoc, hb, ha, ← add_assoc, add_sub_cancel_right,
      Preadditive.add_comp, Category.assoc]
  have inverse (u : (End X)ˣ) (h : good u) : good u⁻¹ := by
    have recStep (k : ℕ) : ∃ g : A (k+1) ⟶ A k,
        i (k+1) ≫ (↑u⁻¹ : End X) = i (k+1) - g ≫ i k ≫ (↑u⁻¹ : End X) := by
      obtain ⟨g,hg⟩ := up u h k
      have inv : (u : End X) ≫ (↑u⁻¹ : End X) = 𝟙 X := u.inv_mul
      have eq := congrArg (fun f : A (k+1) ⟶ X => f ≫ (↑u⁻¹ : End X)) hg
      simp only [Preadditive.add_comp, Category.assoc, inv, Category.comp_id] at eq
      exact ⟨g, eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq.symm)⟩
    have prev (k : ℕ) : ∃ b : A k ⟶ A k, i k ≫ (↑u⁻¹ : End X) = b ≫ i k := by
      induction k with
      | zero => exact ⟨0, by simp [base]⟩
      | succ k ih =>
        obtain ⟨b,hb⟩ := ih
        obtain ⟨g,hg⟩ := recStep k
        obtain ⟨e,he⟩ := step k
        exact ⟨𝟙 _ - g ≫ b ≫ e, by rw [hg, hb, he, Preadditive.sub_comp,
          Category.id_comp, Category.assoc, Category.assoc]⟩
    intro k
    obtain ⟨b,hb⟩ := prev k
    obtain ⟨g,hg⟩ := recStep k
    refine ⟨-(g ≫ b), ?_⟩
    change i (k+1) ≫ (End.asHom (↑u⁻¹ : End X) - 𝟙 X) = _
    rw [Preadditive.comp_sub, Category.comp_id, hg, hb, Preadditive.neg_comp, Category.assoc,
      sub_right_comm, sub_self, zero_sub]
  have one : good 1 := by
    intro k
    exact ⟨0, by simp⟩
  let T : Subgroup (End X)ˣ := {
    carrier := {u | good u}
    one_mem' := one
    mul_mem' := fun a b => mult _ _ a b
    inv_mem' := fun a => inverse _ a }
  exact ⟨T, fun _ => Iff.rfl⟩
