import OMAStatements.S_mo_77614_c2
import Mathlib.Tactic.Group

open OMA.S_mo_77614_c2

namespace IntegralDescent

variable {S Γ : Type} [CommRing S] [Group Γ] {n : ℕ}
  (a : Γ →* RingAut S) (Q : BoxM n S) (u v : Frame n S)

private lemma gram_mul : gram Q (u*v) = gram (gram Q u) v := by
  simp only [gram, Units.val_mul, Matrix.transpose_mul, mul_assoc]

private lemma gram_one : gram Q 1 = Q := by
  simp [gram]

private lemma gram_eq : gram Q (u * v⁻¹) = Q ↔ gram Q u = gram Q v := by
  constructor
  · intro h
    have h' := congrArg (fun X => gram X v) h
    change gram (gram Q (u * v⁻¹)) v = gram Q v at h'
    simpa only [← gram_mul, mul_assoc, inv_mul_cancel, mul_one] using h'
  · intro h
    rw [gram_mul, h, ← gram_mul, mul_inv_cancel, gram_one]

private lemma twists (g h : Γ) :
    act a (g*h) u = act a g (act a h u) := by
  apply Units.ext
  ext i j
  change (a (g*h)) (u.val i j) = (a g) ((a h) (u.val i j))
  rw [map_mul]
  rfl

private lemma conjAct (g : Γ) (hQ : fixedM a Q) :
    (a g).mapMatrix (gram Q u) = gram Q (act a g u) := by
  unfold gram
  rw [map_mul, map_mul, hQ g]
  rfl

private lemma twist_mul (g : Γ) :
    descent a (u*v) g = u * descent a v g * (act a g u)⁻¹ := by
  unfold descent
  rw [map_mul]
  group

private lemma fixed_ratio (g : Γ) :
    descent a v g = descent a u g ↔ act a g (u⁻¹*v) = u⁻¹*v := by
  unfold descent
  rw [map_mul, map_inv]
  constructor
  · intro h
    calc
      _ = u⁻¹ * (u * (act a g u)⁻¹) * act a g v := by group
      _ = _ := by rw [← h]; group
  · intro h
    calc
      _ = u * (u⁻¹*v) * (act a g v)⁻¹ := by group
      _ = _ := by rw [← h]; group

end IntegralDescent

open IntegralDescent

theorem OMA.solution : type_of% @OMA.S_mo_77614_c2.main := by
  intro S Γ _ _ a n Q hsym hQ
  constructor
  · intro u
    refine ⟨?_, ?_⟩
    · simp only [gram, Matrix.transpose_mul, Matrix.transpose_transpose, hsym, mul_assoc]
    · constructor
      · intro hf
        constructor
        · intro g
          apply (gram_eq _ _ _).mpr
          rw [← conjAct a Q u g hQ, hf g]
        · intro g h
          unfold descent
          rw [twists, map_mul, map_inv]
          group
      · intro hc g
        rw [conjAct a Q u g hQ]
        exact ((gram_eq _ _ _).mp (hc.1 g)).symm
  · intro u v
    constructor
    · rintro ⟨d, hd, he⟩
      rw [← gram_mul] at he
      refine ⟨v * (u*d)⁻¹, (gram_eq Q v _).mpr he.symm, ?_⟩
      intro g
      have H : descent a (u*d) g = descent a u g := by
        unfold descent
        rw [map_mul, hd g]
        group
      have hh := twist_mul a (v * (u*d)⁻¹) (u*d) g
      rw [inv_mul_cancel_right, H] at hh
      exact hh
    · rintro ⟨b, hb, he⟩
      refine ⟨(b*u)⁻¹*v, ?_, ?_⟩
      · intro g
        apply (fixed_ratio a (b*u) v g).mp
        rw [twist_mul, he]
      · have h : gram Q (b*u) = gram Q u := by rw [gram_mul, hb]
        rw [← h, ← gram_mul, mul_inv_cancel_left]
