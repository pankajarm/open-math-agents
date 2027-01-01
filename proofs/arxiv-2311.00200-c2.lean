import OMAStatements.S_arxiv_2311_00200_c2
import Mathlib

open CategoryTheory MonoidalCategory Simplicial OMA.S_arxiv_2311_00200_c2

namespace GraphNerve

variable {P : Type} [PartialOrder P]

/-- The last edge of the path from `a` to `b`, and the length of the path. -/
lemma exists_len (h : IsFree P) : ∃ len : P → P → ℕ, ∀ a b : P, a < b →
    ∃ c, a ≤ c ∧ c ⋖ b ∧ (∀ c', a ≤ c' → c' ⋖ b → c' = c) ∧ len a c < len a b := by
  let _ := coverQuiver P
  have U := fun a b hab => h a b hab
  have hle : ∀ {a b : P}, Quiver.Path a b → a ≤ b := by
    intro a b p
    induction p with
    | nil => exact le_rfl
    | cons _ e ih => exact ih.trans e.down.le
  classical
  refine ⟨fun a b => if h : a ≤ b then (U a b h).some.default.length else 0, fun a b hab => ?_⟩
  have key : ∀ c (hc : a ≤ c) (e : c ⋖ b),
      (U a b hab.le).some.default = ((U a c hc).some.default).cons ⟨e⟩ :=
    fun c hc e => ((U a b hab.le).some.uniq _).symm
  cases hp : (U a b hab.le).some.default with
  | nil => exact absurd hab (lt_irrefl _)
  | @cons c _ q e =>
    refine ⟨c, hle q, e.down, fun c' h1 h2 => ?_, ?_⟩
    · have := key c' h1 h2
      rw [hp] at this
      exact (Quiver.Path.obj_eq_of_cons_eq_cons this).symm
    · simp only [hab.le, hle q, dif_pos]
      rw [key c (hle q) e.down, Quiver.Path.length_cons]
      omega

lemma nerve_ext {n : ℕ} {s t : (nerve P) _⦋n⦌} (h : ∀ i, s.obj i = t.obj i) : s = t := by
  ext j
  exact h j


lemma mem_graph_iff {n : ℕ} {s : (nerve P) _⦋n⦌} : s ∈ (graph P).obj _ ↔
    ∃ a b : P, (a = b ∨ a ⋖ b) ∧ ∀ i, s.obj i = a ∨ s.obj i = b := Iff.rfl

/-- The simplices whose last step is not a covering pair. -/
structure Idx (P : Type) [PartialOrder P] where
  d : ℕ
  f : (nerve P) _⦋d + 1⦌
  mono : StrictMono f.obj
  nc : ¬ f.obj (Fin.last d).castSucc ⋖ f.obj (Fin.last (d + 1))

section
variable (len : P → P → ℕ) (hl : ∀ a b : P, a < b →
    ∃ c, a ≤ c ∧ c ⋖ b ∧ (∀ c', a ≤ c' → c' ⋖ b → c' = c) ∧ len a c < len a b)

include hl in
lemma exists_mid (s : Idx P) : ∃ c, s.f.obj (Fin.last s.d).castSucc < c ∧
    c ⋖ s.f.obj (Fin.last (s.d + 1)) := by
  obtain ⟨c, h1, h2, -⟩ := hl _ _ (s.mono (Fin.castSucc_lt_last (Fin.last s.d)))
  refine ⟨c, lt_of_le_of_ne h1 fun h => s.nc (h ▸ h2), h2⟩

/-- Insert `c` before the last vertex. -/
def ins (s : Idx P) (c : P) (i : Fin (s.d + 3)) : P :=
  if h : i.val ≤ s.d then s.f.obj (⟨i.val, by omega⟩ : Fin (s.d + 2)) else
    if i.val = s.d + 1 then c else s.f.obj (Fin.last (s.d + 1))

lemma ins_mono (s : Idx P) (c : P) (h1 : s.f.obj (Fin.last s.d).castSucc < c)
    (h2 : c < s.f.obj (Fin.last (s.d + 1))) : StrictMono (ins s c) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have hi := i.isLt
  rcases lt_trichotomy i.val s.d with h | h | h
  · have a1 : i.val ≤ s.d := h.le
    have a2 : i.val + 1 ≤ s.d := h
    simp only [ins, Fin.val_castSucc, Fin.val_succ, a1, a2, dif_pos]
    exact s.mono (by simp [Fin.lt_def])
  · have a1 : i.val ≤ s.d := h.le
    have a2 : ¬ i.val + 1 ≤ s.d := by omega
    have a3 : i.val + 1 = s.d + 1 := by omega
    simp only [ins, Fin.val_castSucc, Fin.val_succ, a1, a2, a3, dif_pos, dif_neg, if_true,
      not_false_eq_true]
    convert h1 using 2
    · exact Fin.ext h
    · simp
  · have a1 : ¬ i.val ≤ s.d := by omega
    have a2 : ¬ i.val + 1 ≤ s.d := by omega
    have a3 : ¬ i.val + 1 = s.d + 1 := by omega
    have a4 : i.val = s.d + 1 := by omega
    simp only [ins, Fin.val_castSucc, Fin.val_succ, a1, a2, a3, dif_neg, if_false,
      not_false_eq_true, a4, if_true]
    simpa using h2

lemma ins_succAbove (s : Idx P) (c : P) (j : Fin (s.d + 2)) :
    ins s c ((Fin.last (s.d + 1)).castSucc.succAbove j) = s.f.obj j := by
  rcases Nat.lt_or_ge j.val (s.d + 1) with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    have a1 : j.val ≤ s.d := by omega
    simp only [ins, Fin.val_castSucc, a1, dif_pos]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    have := j.isLt
    have a1 : ¬ j.val + 1 ≤ s.d := by omega
    have a2 : ¬ j.val + 1 = s.d + 1 := by omega
    simp only [ins, Fin.val_succ, a1, a2, dif_neg, if_false, not_false_eq_true]
    congr 1
    exact Fin.ext (by simp; omega)

lemma ins_last (s : Idx P) (c : P) : ins s c (Fin.last _) = s.f.obj (Fin.last _) := by
  simp [ins]

lemma ins_mid (s : Idx P) (c : P) : ins s c (Fin.last (s.d + 1)).castSucc = c := by
  simp [ins]

lemma notMem_graph {n : ℕ} {s : (nerve P) _⦋n + 2⦌} (hs : StrictMono s.obj) :
    s ∉ (graph P).obj _ := by
  rintro ⟨a, b, -, h⟩
  have h01 := hs (show (⟨0, by omega⟩ : Fin (n + 3)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
  have h12 := hs (show (⟨1, by omega⟩ : Fin (n + 3)) < ⟨2, by omega⟩ by simp [Fin.lt_def])
  rcases h (⟨0, by omega⟩ : Fin (n + 3)) with h0 | h0 <;>
    rcases h (⟨1, by omega⟩ : Fin (n + 3)) with h1 | h1 <;>
    rcases h (⟨2, by omega⟩ : Fin (n + 3)) with h2 | h2 <;>
    rw [h0, h1] at h01 <;> rw [h1, h2] at h12 <;>
    first
      | exact absurd h01 (lt_irrefl _)
      | exact absurd h12 (lt_irrefl _)
      | exact absurd h01 h12.not_gt

lemma notMem_graph' (s : Idx P) : s.f ∉ (graph P).obj _ := by
  obtain ⟨d, f, mono, nc⟩ := s
  rcases d with _ | d
  · rintro ⟨a, b, hab, h⟩
    have h01 := mono (Fin.castSucc_lt_last (Fin.last 0))
    have key : ∀ u v : P, u < v → ¬ u ⋖ v → (u = a ∨ u = b) → (v = a ∨ v = b) → False := by
      rintro u v h1 h2 (rfl | rfl) (rfl | rfl)
      · exact lt_irrefl _ h1
      · rcases hab with rfl | hab
        · exact lt_irrefl _ h1
        · exact h2 hab
      · rcases hab with rfl | hab
        · exact lt_irrefl _ h1
        · exact lt_asymm h1 hab.lt
      · exact lt_irrefl _ h1
    exact key _ _ h01 nc (h _) (h _)
  · exact notMem_graph mono

/-- The simplex of a strictly monotone sequence. -/
def mkN {n : ℕ} (g : Fin (n + 1) → P) (hg : StrictMono g) : (nerve P) _⦋n⦌ :=
  hg.monotone.functor

lemma mkN_obj {n : ℕ} (g : Fin (n + 1) → P) (hg : StrictMono g) (i : Fin (n + 1)) :
    (mkN g hg).obj i = g i := rfl

lemma Idx.ext' {s t : Idx P} (h : SSet.S.mk s.f = SSet.S.mk t.f) : s = t := by
  obtain ⟨d, f, m, n⟩ := s
  obtain ⟨d', f', m', n'⟩ := t
  obtain rfl : d = d' := by
    have := congrArg SSet.S.dim h
    simpa using this
  obtain rfl := (SSet.S.ext_iff _ _).1 h
  rfl

/-- The vertex to insert. -/
noncomputable def mid (s : Idx P) : P := (exists_mid len hl s).choose

lemma mid_gt (s : Idx P) : s.f.obj (Fin.last s.d).castSucc < mid len hl s :=
  (exists_mid len hl s).choose_spec.1

lemma mid_cov (s : Idx P) : mid len hl s ⋖ s.f.obj (Fin.last (s.d + 1)) :=
  (exists_mid len hl s).choose_spec.2

/-- The simplex paired with `s`. -/
noncomputable def big (s : Idx P) : (nerve P) _⦋s.d + 1 + 1⦌ :=
  mkN (ins s (mid len hl s)) (ins_mono s _ (mid_gt len hl s) (mid_cov len hl s).lt)

lemma big_δ (s : Idx P) :
    (nerve P).δ (Fin.last (s.d + 1)).castSucc (big len hl s) = s.f :=
  nerve_ext fun j => ins_succAbove s _ j

lemma big_mono (s : Idx P) : StrictMono (big len hl s).obj :=
  ins_mono s _ (mid_gt len hl s) (mid_cov len hl s).lt

lemma big_cov (s : Idx P) : (big len hl s).obj (Fin.last (s.d + 1)).castSucc ⋖
    (big len hl s).obj (Fin.last (s.d + 2)) := by
  change ins _ _ _ ⋖ ins _ _ _
  rw [ins_mid, ins_last]
  exact mid_cov len hl s

/-- The pairing that inserts or removes the vertex before the last one. -/
noncomputable def core : (graph P).PairingCore where
  ι := Idx P
  dim s := s.d + 1
  simplex s := big len hl s
  index s := (Fin.last (s.d + 1)).castSucc
  nonDegenerate₁ s := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 (big_mono len hl s)
  nonDegenerate₂ s := by
    rw [big_δ]
    exact (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 s.mono
  notMem₁ s := notMem_graph (big_mono len hl s)
  notMem₂ s := by
    rw [big_δ]
    exact notMem_graph' s
  injective_type₁' {s t} h := by
    apply Idx.ext'
    obtain ⟨d, f, m, n⟩ := s
    obtain ⟨d', f', m', n'⟩ := t
    obtain rfl : d = d' := by
      have := congrArg SSet.S.dim h
      simpa using this
    have := (SSet.S.ext_iff _ _).1 h
    rw [← big_δ len hl ⟨d, f, m, n⟩, ← big_δ len hl ⟨d, f', m', n'⟩, this]
  injective_type₂' {s t} h := by
    rw [big_δ, big_δ] at h
    exact Idx.ext' h
  type₁_ne_type₂' s t h := by
    rw [big_δ] at h
    obtain ⟨d', f', m', n'⟩ := t
    obtain rfl : d' = s.d + 1 := by
      have := congrArg SSet.S.dim h
      simpa using this.symm
    have := (SSet.S.ext_iff _ _).1 h
    subst this
    exact n' (big_cov len hl s)
  surjective' x := by
    obtain ⟨n, x, hx, hx', rfl⟩ := x.mk_surjective
    have hm := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 hx
    rcases n with _ | n
    · refine absurd ⟨x.obj 0, x.obj 0, Or.inl rfl, fun i => Or.inl ?_⟩ hx'
      rw [Subsingleton.elim (α := Fin 1) i 0]
    by_cases hc : x.obj (Fin.last n).castSucc ⋖ x.obj (Fin.last (n + 1))
    · rcases n with _ | n
      · refine absurd ⟨x.obj 0, x.obj 1, Or.inr hc, fun i => ?_⟩ hx'
        have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        rcases hi i with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have hδ : StrictMono ((nerve P).δ (Fin.last (n + 1)).castSucc x).obj := fun i j hij =>
          hm (Fin.strictMono_succAbove _ hij)
        have e1 : ((nerve P).δ (Fin.last (n + 1)).castSucc x).obj (Fin.last n).castSucc
            = x.obj (Fin.last n).castSucc.castSucc := by
          change x.obj (Fin.succAbove _ _) = _
          congr 1
          exact Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
        have e2 : ((nerve P).δ (Fin.last (n + 1)).castSucc x).obj (Fin.last (n + 1))
            = x.obj (Fin.last (n + 2)) := by
          change x.obj (Fin.succAbove _ _) = _
          congr 1
          exact Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])
        have h12 : x.obj (Fin.last n).castSucc.castSucc < x.obj (Fin.last (n + 1)).castSucc :=
          hm (by simp [Fin.lt_def])
        let s : Idx P := ⟨n, (nerve P).δ (Fin.last (n + 1)).castSucc x, hδ, by
          rw [e1, e2]
          exact fun h => h.2 h12 hc.lt⟩
        refine ⟨s, Or.inl ?_⟩
        have hmid : mid len hl s = x.obj (Fin.last (n + 1)).castSucc := by
          obtain ⟨c, -, -, hu, -⟩ := hl _ _ (s.mono (Fin.castSucc_lt_last (Fin.last s.d)))
          rw [hu _ (mid_gt len hl s).le (mid_cov len hl s)]
          refine (hu _ ?_ ?_).symm
          · change ((nerve P).δ (Fin.last (n + 1)).castSucc x).obj (Fin.last n).castSucc ≤ _
            rw [e1]; exact h12.le
          · change _ ⋖ ((nerve P).δ (Fin.last (n + 1)).castSucc x).obj (Fin.last (n + 1))
            rw [e2]; exact hc
        refine (SSet.S.ext_iff _ _).2 (nerve_ext fun i => ?_)
        change _ = ins s (mid len hl s) i
        rcases Fin.eq_self_or_eq_succAbove (Fin.last (n + 1)).castSucc i with rfl | ⟨j, rfl⟩
        · rw [hmid]
          exact (ins_mid s _).symm
        · exact (ins_succAbove s _ j).symm
    · refine ⟨⟨n, x, hm, hc⟩, Or.inr ?_⟩
      rw [big_δ]
      rfl

instance : (core len hl).IsInner where
  ne_zero s := by
    change (Fin.last (s.d + 1)).castSucc ≠ 0
    simp [Fin.ext_iff]
  ne_last s := (Fin.castSucc_lt_last _).ne

lemma core_regular : (core len hl).IsRegular := by
  refine SSet.Subcomplex.PairingCore.WeakRankFunction.isRegular (α := ℕ)
    ⟨fun s : Idx P => len (s.f.obj 0) (s.f.obj (Fin.last (s.d + 1))), ?_⟩
  intro (s : Idx P) (t : Idx P) hst hd
  obtain ⟨hne, hlt⟩ := hst
  have hle : SSet.S.mk s.f ≤ SSet.S.mk (big len hl t) := by
    rw [← big_δ len hl s]
    exact hlt.le
  rw [SSet.S.le_iff] at hle
  obtain ⟨φ, hφ⟩ := hle
  have hd' : s.d + 1 = t.d + 1 := hd
  obtain ⟨d, f, m, n⟩ := s
  obtain ⟨d', f', m', n'⟩ := t
  obtain rfl : d = d' := by simpa using hd'
  change ⦋d + 1⦌ ⟶ ⦋d + 1 + 1⦌ at φ
  change (nerve P).map φ.op (big len hl ⟨d, f', m', n'⟩) = f at hφ
  have hmono : Mono φ := by
    rw [SimplexCategory.mono_iff_injective]
    intro i j hij
    apply m.injective
    rw [← hφ]
    change (big len hl ⟨d, f', m', n'⟩).obj (φ i) = (big len hl ⟨d, f', m', n'⟩).obj (φ j)
    exact congrArg (big len hl ⟨d, f', m', n'⟩).obj hij
  obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono φ
  have hval : ∀ j : Fin (d + 2), f.obj j =
      ins ⟨d, f', m', n'⟩ (mid len hl ⟨d, f', m', n'⟩) (i.succAbove j) := by
    intro j
    rw [← hφ]
    rfl
  have gt := mid_gt len hl ⟨d, f', m', n'⟩
  have cv := mid_cov len hl ⟨d, f', m', n'⟩
  change len (f.obj 0) (f.obj (Fin.last (d + 1))) < len (f'.obj 0) (f'.obj (Fin.last (d + 1)))
  induction i using Fin.lastCases with
  | last =>
    have h0 : f.obj 0 = f'.obj 0 := by
      rw [hval]
      simp [ins]
    have h1 : f.obj (Fin.last (d + 1)) = mid len hl ⟨d, f', m', n'⟩ := by
      rw [hval, Fin.succAbove_last]
      exact ins_mid ⟨d, f', m', n'⟩ _
    rw [h0, h1]
    obtain ⟨c, -, -, hu, hlen⟩ := hl _ _ (m' (Fin.lt_def.2 (by simp) : (0 : Fin (d + 2)) < Fin.last (d + 1)))
    rw [hu _ ?_ cv]
    · exact hlen
    · exact (m'.monotone (Fin.zero_le _)).trans gt.le
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      refine absurd ?_ hne
      apply Idx.ext'
      refine (SSet.S.ext_iff _ _).2 (nerve_ext fun j => ?_)
      rw [hval]
      exact ins_succAbove ⟨d, f', m', n'⟩ _ j
    | cast i =>
      refine absurd ?_ n
      have e1 : f.obj (Fin.last d).castSucc = mid len hl ⟨d, f', m', n'⟩ := by
        rw [hval, Fin.succAbove_of_le_castSucc _ _ (by
          have := i.isLt
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]
          omega)]
        exact ins_mid ⟨d, f', m', n'⟩ _
      have e2 : f.obj (Fin.last (d + 1)) = f'.obj (Fin.last (d + 1)) := by
        rw [hval, Fin.succAbove_of_le_castSucc _ _ (by
          have := i.isLt
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]
          omega)]
        exact ins_last ⟨d, f', m', n'⟩ _
      rw [e1, e2]
      exact cv

end

/-- The inclusion of the generating cells is inner anodyne. -/
lemma anodyne (h : IsFree P) : SSet.innerAnodyneExtensions (graph P).ι := by
  obtain ⟨len, hl⟩ := exists_len h
  have := core_regular len hl
  exact (core len hl).pairing.innerAnodyneExtensions

/-- Inner anodyne maps have the extension property for quasi-categories. -/
lemma extend {A B C : SSet.{0}} {i : A ⟶ B} (hi : SSet.innerAnodyneExtensions i)
    [SSet.Quasicategory C] (f : A ⟶ C) : ∃ g : B ⟶ C, i ≫ g = f := by
  have hp : SSet.InnerFibration (Limits.terminal.from C) := inferInstance
  have := hi _ hp.mem
  have sq : CommSq f i (Limits.terminal.from C) (Limits.terminal.from B) :=
    ⟨Limits.terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

lemma fin_path_unique {n : ℕ} : ∀ {a b : Fin (n + 1)},
    ∀ p q : @Quiver.Path _ (coverQuiver (Fin (n + 1))) a b, p = q := by
  let _ := coverQuiver (Fin (n + 1))
  have hle : ∀ {a b : Fin (n + 1)}, Quiver.Path a b → a ≤ b := by
    intro a b p
    induction p with
    | nil => exact le_rfl
    | cons _ e ih => exact ih.trans e.down.le
  intro a b p
  induction p with
  | nil =>
    intro q
    cases q with
    | nil => rfl
    | cons q e => exact absurd ((hle q).trans_lt e.down.lt) (lt_irrefl _)
  | @cons c b p e ih =>
    intro q
    cases q with
    | nil => exact absurd ((hle p).trans_lt e.down.lt) (lt_irrefl _)
    | @cons c' _ q e' =>
      obtain rfl : c = c' := by
        have h1 := e.down
        have h2 := e'.down
        rcases lt_trichotomy c c' with h | h | h
        · exact absurd h2.lt (h1.2 h)
        · exact h
        · exact absurd h1.lt (h2.2 h)
      obtain ⟨e⟩ := e
      obtain ⟨e'⟩ := e'
      rw [ih q]

lemma fin_path_exists {n : ℕ} (a : Fin (n + 1)) : ∀ b, a ≤ b →
    Nonempty (@Quiver.Path _ (coverQuiver (Fin (n + 1))) a b) := by
  let _ := coverQuiver (Fin (n + 1))
  intro b
  induction b using Fin.induction with
  | zero =>
    intro h
    obtain rfl : a = 0 := le_antisymm h (Fin.zero_le _)
    exact ⟨.nil⟩
  | succ i ih =>
    intro h
    rcases h.eq_or_lt with rfl | h
    · exact ⟨.nil⟩
    · obtain ⟨p⟩ := ih (Fin.le_castSucc_iff.2 h)
      exact ⟨p.cons ⟨⟨Fin.castSucc_lt_succ, fun c h1 h2 => by
        rw [Fin.lt_def] at h1 h2
        simp at h1 h2
        omega⟩⟩⟩

end GraphNerve

open GraphNerve in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_00200_c2.main := by
  refine ⟨fun P _ h => ⟨anodyne h, fun C _ => ⟨fun f => extend (anodyne h) f, fun L K f => ?_⟩⟩,
    fun n a b hab => ?_⟩
  · exact extend (SSet.innerAnodyneExtensions_unionProd_ι' _ K (anodyne h)) f
  · obtain ⟨p⟩ := fin_path_exists a b hab
    exact ⟨⟨⟨p⟩, fun q => fin_path_unique q p⟩⟩
