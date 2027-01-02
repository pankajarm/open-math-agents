import OMAStatements.S_e_free_set_exponent_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

open OMA.S_e_free_set_exponent_c2

variable {n : ℕ}

private lemma compareRay {o : Point} {x y : ℝ} (h : x < y) :
    before o (x,0) (y,0) ↔ 0 < o.2 := by
  unfold before upper
  dsimp only
  have hdet : (x-o.1)*(0-o.2)-(0-o.2)*(y-o.1) = o.2*(y-x) := by ring
  rw [hdet]
  constructor
  · rintro (⟨hp,hq⟩ | ⟨_,hd⟩)
    · exfalso
      apply hq
      rcases hp with ht|⟨ht,hx⟩
      · exact Or.inl ht
      · exact Or.inr ⟨ht,hx.trans h⟩
    · exact pos_of_mul_pos_left hd (sub_pos.mpr h).le
  · intro ht
    right
    simp [ht.ne',not_lt_of_ge ht.le,mul_pos ht (sub_pos.mpr h)]

private lemma arc (r : Equiv.Perm (Fin n))
    (step : ∀ i j, (r i).val + 1 = (r j).val → rimEdge i j)
    {x y b d : Fin n} (hxy : r x < r y)
    (avoid : ∀ z, r x ≤ r z → r z ≤ r y → z ≠ b ∧ z ≠ d) :
    (b < x ∧ x < d) ↔ (b < y ∧ y < d) := by
  have walk (m : ℕ) (lo : (r x).val ≤ m) (hi : m ≤ (r y).val) :
      ∀ h : m < n, (b < x ∧ x < d) ↔
        (b < r.symm ⟨m,h⟩ ∧ r.symm ⟨m,h⟩ < d) := by
    induction m,lo using Nat.le_induction with
    | base =>
      intro _
      simp
    | succ m lo ih =>
      intro h
      let i := r.symm ⟨m,by omega⟩
      let j := r.symm ⟨m+1,h⟩
      have ri : (r i).val = m := by simp [i]
      have rj : (r j).val = m+1 := by simp [j]
      have ia := avoid i (by omega) (by omega)
      have ja := avoid j (by omega) (by omega)
      have e := step i j (by omega)
      unfold rimEdge at e
      refine (ih (by omega) (by omega)).trans ?_
      change (b < i ∧ i < d) ↔ (b < j ∧ j < d)
      omega
  simpa using walk _ (Fin.le_def.mp hxy.le) le_rfl (r y).isLt

private noncomputable def coords (b c : Fin n) : Vertex n → ℝ
  | .inl i => ((Equiv.swap b c i).val : ℝ)
  | .inr false => -1
  | .inr true => -2

private lemma coordsInjective (b c : Fin n) : Function.Injective (coords b c) := by
  rintro (i|u) (j|v) h
  · have hval : (Equiv.swap b c i).val = (Equiv.swap b c j).val := by
      apply Nat.cast_injective (R:=ℝ)
      exact h
    rw [(Equiv.swap b c).injective (Fin.ext hval)]
  · have hn := Nat.cast_nonneg (α:=ℝ) (Equiv.swap b c i).val
    cases v <;> simp only [coords] at h <;> linarith
  · have hn := Nat.cast_nonneg (α:=ℝ) (Equiv.swap b c j).val
    cases u <;> simp only [coords] at h <;> linarith
  · cases u <;> cases v <;> simp only [coords] at h <;> first | rfl | exfalso; linarith

private lemma impossible (a b c d : Fin n) (ab : a < b) (bc : b < c) (cd : c < d)
    (P : Vertex n → Point) (ht : triangularAtHub P)
    (ha : P (.inl a) = (coords b c (.inl a),0))
    (hb : P (.inl b) = (coords b c (.inl b),0))
    (hc : P (.inl c) = (coords b c (.inl c),0))
    (hd : P (.inl d) = (coords b c (.inl d),0)) : False := by
  obtain ⟨r,ord,step⟩ := ht
  have ha' : P (.inl a) = ((a.val:ℝ),0) := by
    simpa only [coords,Equiv.swap_apply_of_ne_of_ne ab.ne (ab.trans bc).ne] using ha
  have hb' : P (.inl b) = ((c.val:ℝ),0) := by simpa [coords] using hb
  have hc' : P (.inl c) = ((b.val:ℝ),0) := by simpa [coords] using hc
  have hd' : P (.inl d) = ((d.val:ℝ),0) := by
    simpa only [coords,Equiv.swap_apply_of_ne_of_ne (bc.trans cd).ne' cd.ne'] using hd
  have h₁ := ord a c
  have h₂ := ord c b
  have h₃ := ord b d
  rw [ha',hc',compareRay (by exact_mod_cast (Fin.lt_def.mp ab))] at h₁
  rw [hc',hb',compareRay (by exact_mod_cast (Fin.lt_def.mp bc))] at h₂
  rw [hb',hd',compareRay (by exact_mod_cast (Fin.lt_def.mp cd))] at h₃
  by_cases h : 0 < (P (.inr false)).2
  · have hcb := h₂.mpr h
    have hbd := h₃.mpr h
    have hpath := arc (b:=b) (d:=d) r step (h₁.mpr h) (by
      intro z _ hz
      exact ⟨fun e => by subst z; omega,fun e => by subst z; omega⟩)
    exact (not_lt_of_ge ab.le) (hpath.mpr ⟨bc,cd⟩).1
  · have rev {i j : Fin n} (ij : i ≠ j) (hh : r i < r j ↔ 0 < (P (.inr false)).2) :
        r j < r i :=
      lt_of_le_of_ne (le_of_not_gt (mt hh.mp h)) (Ne.symm (r.injective.ne ij))
    have hca := rev (ab.trans bc).ne h₁
    have hbc := rev bc.ne' h₂
    have hdb := rev (bc.trans cd).ne h₃
    have hpath := arc (b:=b) (d:=d) r step hca (by
      intro z hz _
      exact ⟨fun e => by subst z; omega,fun e => by subst z; omega⟩)
    exact (not_lt_of_ge ab.le) (hpath.mp ⟨bc,cd⟩).1

theorem OMA.solution : type_of% @OMA.S_e_free_set_exponent_c2.main := by
  intro n S _ free
  let R := Finset.univ.filter fun i : Fin n => (Sum.inl i : Vertex n) ∈ S
  have small : R.card ≤ 3 := by
    by_contra hn
    let e := R.orderEmbOfFin rfl
    let i : Fin R.card := ⟨0,by omega⟩
    let j : Fin R.card := ⟨1,by omega⟩
    let k : Fin R.card := ⟨2,by omega⟩
    let m : Fin R.card := ⟨3,by omega⟩
    have mem (u : Fin R.card) : Sum.inl (e u) ∈ S :=
      (Finset.mem_filter.mp (R.orderEmbOfFin_mem rfl u)).2
    obtain ⟨P,ht,hp⟩ := free _ (coordsInjective (e j) (e k))
    exact impossible (e i) (e j) (e k) (e m)
      (e.strictMono (show i < j by exact Nat.zero_lt_succ _))
      (e.strictMono (show j < k by exact Nat.lt_succ_self _))
      (e.strictMono (show k < m by exact Nat.lt_succ_self _))
      P ht (hp _ (mem i)) (hp _ (mem j)) (hp _ (mem k)) (hp _ (mem m))
  let hubs : Finset (Vertex n) := {.inr false,.inr true}
  have cover : S ⊆ R.image Sum.inl ∪ hubs := by
    rintro (i|b) hi
    · apply Finset.mem_union_left
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    · cases b <;> simp [hubs]
  have hh : hubs.card = 2 := by simp [hubs]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (by have : (R.image (Sum.inl (β:=Bool))).card ≤ R.card := Finset.card_image_le; omega))
