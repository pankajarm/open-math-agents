import OMAStatements.S_mo_283645
import Mathlib

-- Credit: @pankajarm

namespace OMA.X97w8D
open OMA.S_mo_283645

def fanAdj (N : ℕ) (u v : Fin (N + 1)) : Prop :=
  u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val)

def fanGraph (N : ℕ) : SimpleGraph (Fin (N + 1)) where
  Adj := fanAdj N
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rcases h.2 with h | h | h | h <;> omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def IsFace (N : ℕ) (t : Finset (Fin (N + 1))) : Prop :=
  ∃ i j : Fin (N + 1), 1 ≤ i.val ∧ j.val = i.val + 1 ∧ t = {0, i, j}

theorem mem3 {N : ℕ} (x i j : Fin (N + 1)) :
    x ∈ ({0, i, j} : Finset (Fin (N + 1))) ↔ x.val = 0 ∨ x.val = i.val ∨ x.val = j.val := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]

noncomputable instance instDecFace (N : ℕ) : DecidablePred (IsFace N) := Classical.decPred _

noncomputable def fan (N : ℕ) : Simplicial2Complex (Fin (N + 1)) where
  skeleton := fanGraph N
  faces := Finset.univ.filter (IsFace N)
  faces_card := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨i, j, hi, hj, rfl⟩ := ht.2
    apply Finset.card_eq_three.mpr
    refine ⟨0, i, j, ?_, ?_, ?_, rfl⟩ <;> simp [Fin.ext_iff] <;> omega
  faces_edges := by
    intro t ht u hu v hv huv
    rw [Finset.mem_filter] at ht
    obtain ⟨i, j, hi, hj, rfl⟩ := ht.2
    rw [mem3] at hu hv
    refine ⟨huv, ?_⟩
    have : u.val ≠ v.val := fun h => huv (Fin.ext h)
    omega

theorem mem_faces {N : ℕ} (t : Finset (Fin (N + 1))) : t ∈ (fan N).faces ↔ IsFace N t := by
  simp only [fan, Finset.mem_filter, Finset.mem_univ, true_and]

theorem face_ext {N : ℕ} (i j i' j' : Fin (N + 1)) (h1 : i.val = i'.val) (h2 : j.val = j'.val) :
    ({0, i, j} : Finset (Fin (N + 1))) = {0, i', j'} := by
  rw [Fin.ext h1, Fin.ext h2]

theorem mem_inc {N : ℕ} (u v : Fin (N + 1)) (t : Finset (Fin (N + 1))) :
    t ∈ incidentFaces (fan N) u v ↔ t ∈ (fan N).faces ∧ u ∈ t ∧ v ∈ t := by
  simp only [incidentFaces, Finset.mem_filter]

def fv {N : ℕ} (k : ℕ) (h : k < N + 1) : Fin (N + 1) := ⟨k, h⟩

theorem face_mem {N : ℕ} (k : ℕ) (h1 : 1 ≤ k) (h2 : k + 1 < N + 1) :
    ({0, fv k (by omega), fv (k + 1) h2} : Finset (Fin (N + 1))) ∈ (fan N).faces := by
  rw [mem_faces]
  exact ⟨fv k (by omega), fv (k + 1) h2, h1, rfl, rfl⟩

/-- rim edge: exactly one face -/
theorem rim_card {N : ℕ} (u v : Fin (N + 1)) (hu : u.val ≠ 0) (hv : v.val ≠ 0)
    (huv : u.val + 1 = v.val) : (incidentFaces (fan N) u v).card = 1 := by
  apply le_antisymm
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [mem_inc, mem_faces] at ha hb
    obtain ⟨⟨i, j, hi, hj, rfl⟩, hau, hav⟩ := ha
    obtain ⟨⟨i', j', hi', hj', rfl⟩, hbu, hbv⟩ := hb
    rw [mem3] at hau hav hbu hbv
    apply face_ext <;> omega
  · apply Finset.card_pos.mpr
    refine ⟨{0, fv u.val u.2, fv (u.val + 1) (by omega)}, ?_⟩
    rw [mem_inc]
    refine ⟨face_mem u.val (by omega) (by omega), ?_, ?_⟩ <;> rw [mem3] <;> simp [fv] <;> omega

theorem spoke_card {N : ℕ} (hN : 2 ≤ N) (v : Fin (N + 1)) (hv : v.val ≠ 0) :
    1 ≤ (incidentFaces (fan N) 0 v).card ∧ (incidentFaces (fan N) 0 v).card ≤ 2 := by
  constructor
  · apply Finset.card_pos.mpr
    by_cases hl : v.val + 1 < N + 1
    · refine ⟨{0, fv v.val v.2, fv (v.val + 1) hl}, ?_⟩
      rw [mem_inc]
      refine ⟨face_mem v.val (by omega) hl, ?_, ?_⟩ <;> rw [mem3] <;> simp [fv] <;> omega
    · refine ⟨{0, fv (v.val - 1) (by omega), fv (v.val - 1 + 1) (by omega)}, ?_⟩
      rw [mem_inc]
      refine ⟨face_mem (v.val - 1) (by omega) (by omega), ?_, ?_⟩ <;> rw [mem3] <;>
        simp [fv] <;> omega
  · by_contra hc
    push Not at hc
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hc
    rw [mem_inc, mem_faces] at ha hb hc
    obtain ⟨⟨i, j, hi, hj, rfl⟩, -, hav⟩ := ha
    obtain ⟨⟨i', j', hi', hj', rfl⟩, -, hbv⟩ := hb
    obtain ⟨⟨i'', j'', hi'', hj'', rfl⟩, -, hcv⟩ := hc
    rw [mem3] at hav hbv hcv
    have : i.val = i'.val ∨ i.val = i''.val ∨ i'.val = i''.val := by omega
    rcases this with h | h | h
    · exact hab (face_ext _ _ _ _ h (by omega))
    · exact hac (face_ext _ _ _ _ h (by omega))
    · exact hbc (face_ext _ _ _ _ h (by omega))

theorem adj_iff {N : ℕ} (u v : Fin (N + 1)) : (fan N).skeleton.Adj u v ↔ fanAdj N u v := Iff.rfl

theorem surface {N : ℕ} (hN : 2 ≤ N) : IsSurfaceWithBoundary (fan N) := by
  constructor
  · intro u v h
    obtain ⟨hne, h⟩ := h
    have hne' : u.val ≠ v.val := fun e => hne (Fin.ext e)
    rcases h with h | h | h | h
    · have hu : u = 0 := Fin.ext h
      subst hu
      exact spoke_card hN v (by rw [Fin.val_zero] at hne'; omega)
    · have hv : v = 0 := Fin.ext h
      subst hv
      have e : incidentFaces (fan N) u 0 = incidentFaces (fan N) 0 u := by
        ext t; rw [mem_inc, mem_inc]; tauto
      rw [e]
      exact spoke_card hN u (by rw [Fin.val_zero] at hne'; omega)
    · by_cases hu : u.val = 0
      · have hu' : u = 0 := Fin.ext hu
        subst hu'
        exact spoke_card hN v (by rw [Fin.val_zero] at h; omega)
      · rw [rim_card u v hu (by omega) h]; omega
    · by_cases hv : v.val = 0
      · have hv' : v = 0 := Fin.ext hv
        subst hv'
        have e : incidentFaces (fan N) u 0 = incidentFaces (fan N) 0 u := by
          ext t; rw [mem_inc, mem_inc]; tauto
        rw [e]
        exact spoke_card hN u (by rw [Fin.val_zero] at h; omega)
      · have e : incidentFaces (fan N) u v = incidentFaces (fan N) v u := by
          ext t; rw [mem_inc, mem_inc]; tauto
        rw [e, rim_card v u hv (by omega) h]; omega
  · intro v
    rw [SimpleGraph.connected_iff]
    by_cases hv : v.val = 0
    · have hv' : v = 0 := Fin.ext hv
      subst hv'
      have a1 : (fan N).skeleton.Adj 0 (fv 1 (by omega)) :=
        ⟨fun e => by have := congrArg Fin.val e; simp [fv] at this, Or.inl rfl⟩
      refine ⟨?_, ⟨⟨fv 1 (by omega), a1⟩⟩⟩
      have key : ∀ k (a : {u // (fan N).skeleton.Adj 0 u}), a.1.val = k + 1 →
          (linkGraph (fan N) 0).Reachable a ⟨fv 1 (by omega), a1⟩ := by
        intro k
        induction k with
        | zero =>
          intro a ha
          have : a = ⟨fv 1 (by omega), a1⟩ := Subtype.ext (Fin.ext ha)
          rw [this]
        | succ k ih =>
          intro a ha
          have ak : k + 1 < N + 1 := by have := a.1.2; omega
          have bk : (fan N).skeleton.Adj 0 (fv (k + 1) ak) :=
            ⟨fun e => by have := congrArg Fin.val e; simp [fv] at this, Or.inl rfl⟩
          refine SimpleGraph.Reachable.trans ?_ (ih ⟨fv (k + 1) ak, bk⟩ rfl)
          apply SimpleGraph.Adj.reachable
          refine ⟨fun e => by have := congrArg Fin.val e; simp [fv] at this; omega, ?_⟩
          rw [mem_faces]
          refine ⟨fv (k + 1) ak, a.1, by simp [fv], by simp [fv]; omega, ?_⟩
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, fv]
          omega
      intro a b
      have ha : a.1.val ≠ 0 := by
        intro e; exact a.2.1 (Fin.ext (by rw [e]; rfl))
      have hb : b.1.val ≠ 0 := by
        intro e; exact b.2.1 (Fin.ext (by rw [e]; rfl))
      exact (key (a.1.val - 1) a (by omega)).trans (key (b.1.val - 1) b (by omega)).symm
    · have a0 : (fan N).skeleton.Adj v 0 :=
        ⟨fun e => hv (by rw [e]; rfl), Or.inr (Or.inl rfl)⟩
      refine ⟨?_, ⟨⟨0, a0⟩⟩⟩
      have key : ∀ a : {u // (fan N).skeleton.Adj v u},
          (linkGraph (fan N) v).Reachable ⟨0, a0⟩ a := by
        intro a
        by_cases h0 : a.1.val = 0
        · have : a = ⟨0, a0⟩ := Subtype.ext (Fin.ext h0)
          rw [this]
        · apply SimpleGraph.Adj.reachable
          have hadj := a.2
          obtain ⟨hne, hh⟩ := hadj
          have hne' : v.val ≠ a.1.val := fun e => hne (Fin.ext e)
          refine ⟨fun e => h0 (by rw [← e]; rfl), ?_⟩
          rw [mem_faces]
          have hlt := a.1.2
          have hvt := v.2
          rcases Nat.lt_or_gt_of_ne hne' with hlt2 | hlt2
          · refine ⟨v, a.1, by omega, by omega, ?_⟩
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
            omega
          · refine ⟨a.1, v, by omega, by omega, ?_⟩
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
            omega
      intro a b
      exact (key a).symm.trans (key b)

theorem card01 {N : ℕ} (hN : 2 ≤ N) :
    (incidentFaces (fan N) 0 (fv 1 (by omega))).card = 1 := by
  apply le_antisymm
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [mem_inc, mem_faces] at ha hb
    obtain ⟨⟨i, j, hi, hj, rfl⟩, -, hav⟩ := ha
    obtain ⟨⟨i', j', hi', hj', rfl⟩, -, hbv⟩ := hb
    rw [mem3] at hav hbv
    simp only [fv] at hav hbv
    apply face_ext <;> omega
  · apply Finset.card_pos.mpr
    refine ⟨{0, fv 1 (by omega), fv (1 + 1) (by omega)}, ?_⟩
    rw [mem_inc]
    refine ⟨face_mem 1 (by omega) (by omega), ?_, ?_⟩ <;> rw [mem3] <;> simp [fv]

theorem boundary {N : ℕ} (hN : 2 ≤ N) (v : Fin (N + 1)) : IsBoundaryVertex (fan N) v := by
  by_cases hv : v.val = 0
  · have hv' : v = 0 := Fin.ext hv
    subst hv'
    refine ⟨fv 1 (by omega), ⟨fun e => by have := congrArg Fin.val e; simp [fv] at this,
      Or.inl rfl⟩, card01 hN⟩
  · by_cases hl : v.val + 1 < N + 1
    · refine ⟨fv (v.val + 1) hl, ⟨fun e => by have := congrArg Fin.val e; simp [fv] at this,
        Or.inr (Or.inr (Or.inl rfl))⟩, rim_card _ _ hv (by simp [fv]) rfl⟩
    · refine ⟨fv (v.val - 1) (by omega), ⟨fun e => by
        have := congrArg Fin.val e; simp [fv] at this; omega,
        Or.inr (Or.inr (Or.inr (by simp [fv]; omega)))⟩, ?_⟩
      have e : incidentFaces (fan N) v (fv (v.val - 1) (by omega)) =
          incidentFaces (fan N) (fv (v.val - 1) (by omega)) v := by
        ext t; rw [mem_inc, mem_inc]; tauto
      rw [e]
      exact rim_card _ _ (by simp [fv]; omega) hv (by simp [fv]; omega)

theorem bv_bound (C : ℕ) (j m : ℕ) (hj : j < C + 1) (hm : m < C + 1) :
    m + j * (C + 1) + 1 < (C + 1) * (C + 1) + 1 + 1 := by
  have h1 : j * (C + 1) ≤ C * (C + 1) := Nat.mul_le_mul_right (C + 1) (Nat.le_of_lt_succ hj)
  have h2 : (C + 1) * (C + 1) = C * (C + 1) + (C + 1) := by ring
  omega

def bv (C : ℕ) (j m : Fin (C + 1)) : Fin ((C + 1) * (C + 1) + 1 + 1) :=
  ⟨m.val + j.val * (C + 1) + 1, bv_bound C j.val m.val j.2 m.2⟩

theorem notQ (C : ℕ) : ¬ IsQuasiOneDim (fan ((C + 1) * (C + 1) + 1)) C := by
  rintro ⟨W, hW, G, f, -, hT, hF⟩
  have tri : ∀ a b : Fin ((C + 1) * (C + 1) + 1 + 1), 1 ≤ a.val → b.val = a.val + 1 →
      f 0 = f a ∨ f 0 = f b ∨ f a = f b := by
    intro a b h1 h2
    have hm : ({0, a, b} : Finset _) ∈ (fan ((C + 1) * (C + 1) + 1)).faces := by
      rw [mem_faces]; exact ⟨a, b, h1, h2, rfl⟩
    exact hT _ hm 0 (by rw [mem3]; simp) _ (by rw [mem3]; simp) _ (by rw [mem3]; simp)
  have big : ∀ (w : W) (g : Fin (C + 1) → Fin ((C + 1) * (C + 1) + 1 + 1)),
      Function.Injective g → (∀ i, f (g i) = w) → False := by
    intro w g hg hw
    have h := hF w
    have hsub : Finset.univ.image g ⊆ @Finset.filter _ (fun v => f v = w) (fun v => hW (f v) w)
        Finset.univ := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, -, rfl⟩ := hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hw i⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at this
    omega
  by_cases hall : ∀ j : Fin (C + 1), ∃ m : Fin (C + 1), f (bv C j m) = f 0
  · choose m hm using hall
    apply big (f 0) (fun j => bv C j (m j)) _ hm
    intro j1 j2 e
    have e2 := congrArg Fin.val e
    simp only [bv] at e2
    have h1 : (m j1 : ℕ) + j1 * (C + 1) = (m j2 : ℕ) + j2 * (C + 1) := by omega
    have d1 := congrArg (fun x => x / (C + 1)) h1
    rw [Nat.add_mul_div_right _ _ (Nat.succ_pos C), Nat.add_mul_div_right _ _ (Nat.succ_pos C),
      Nat.div_eq_of_lt (m j1).2, Nat.div_eq_of_lt (m j2).2] at d1
    exact Fin.ext (by omega)
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have step : ∀ m : ℕ, ∀ hm : m < C + 1, f (bv C j ⟨m, hm⟩) = f (bv C j ⟨0, Nat.succ_pos C⟩) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [← ih (by omega)]
        have t := tri (bv C j ⟨m, by omega⟩) (bv C j ⟨m + 1, hm⟩) (by simp [bv])
          (by simp [bv]; omega)
        rcases t with t | t | t
        · exact absurd t.symm (hj _)
        · exact absurd t.symm (hj _)
        · exact t.symm
    apply big (f (bv C j ⟨0, Nat.succ_pos C⟩)) (bv C j) _ (fun i => step i.1 i.2)
    intro a b e
    have e2 := congrArg Fin.val e
    simp only [bv] at e2
    exact Fin.ext (by omega)

end OMA.X97w8D

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283645.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 0
  have hN : 2 ≤ (C + 1) * (C + 1) + 1 := by
    have : 1 ≤ (C + 1) * (C + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  apply OMA.X97w8D.notQ C
  apply hC _ _ (OMA.X97w8D.surface hN)
  intro v
  exact ⟨v, OMA.X97w8D.boundary hN v, SimpleGraph.Reachable.refl v, by simp⟩
