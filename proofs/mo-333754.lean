import OMAStatements.S_mo_333754
import Mathlib

open CategoryTheory Opposite OMA.S_mo_333754

def W45lo {X : SSet.{0}} : {a b : Option (Vertex X)} → Path X a b → Set (Option (Vertex X))
  | _, _, .id a => {a}
  | _, _, .cell s _ _ F _ _ _ => label s '' F.low
  | _, _, .comp p q => W45lo p ∪ W45lo q

def W45hi {X : SSet.{0}} : {a b : Option (Vertex X)} → Path X a b → Set (Option (Vertex X))
  | _, _, .id a => {a}
  | _, _, .cell s _ _ F _ _ _ => label s '' F.high
  | _, _, .comp p q => W45hi p ∪ W45hi q

lemma W45_ends {X : SSet.{0}} {a b : Option (Vertex X)} (p : Path X a b) :
    a ∈ W45lo p ∧ b ∈ W45lo p ∧ W45lo p ⊆ W45hi p := by
  induction p with
  | id a => simp [W45lo, W45hi]
  | cell s i j F h ha hb =>
    subst ha hb
    exact ⟨⟨i, h.1, rfl⟩, ⟨j, h.2.1, rfl⟩, Set.image_mono h.2.2.1⟩
  | comp p q ihp ihq =>
    exact ⟨Or.inl ihp.1, Or.inr ihq.2.1, Set.union_subset_union ihp.2.2 ihq.2.2⟩

lemma W45_vertex_map {X : SSet.{0}} {m n : ℕ} (s : Simplex X n)
    (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (k : Fin (m + 1)) :
    vertex (X.map θ.op s) k = vertex s (θ.toOrderHom k) := by
  unfold vertex
  rw [← FunctorToTypes.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

lemma W45_label_map {X : SSet.{0}} {m n : ℕ} (s : Simplex X n)
    (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    label (X.map θ.op s) = label s ∘ extend θ := by
  funext i
  cases i with
  | none => rfl
  | some k =>
    show some (vertex (X.map θ.op s) k) = some (vertex s (θ.toOrderHom k))
    rw [W45_vertex_map]

lemma W45_resp {X : SSet.{0}} {a b : Option (Vertex X)} {p p' : Path X a b}
    (h : PathRel X p p') : W45lo p = W45lo p' ∧ W45hi p = W45hi p' := by
  induction h with
  | refl p => exact ⟨rfl, rfl⟩
  | comp _ _ ih1 ih2 =>
    simp only [W45lo, W45hi, ih1.1, ih1.2, ih2.1, ih2.2, and_self]
  | id_comp p =>
    have := W45_ends p
    simp only [W45lo, W45hi]
    exact ⟨Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr this.1),
      Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (this.2.2 this.1))⟩
  | comp_id p =>
    have := W45_ends p
    simp only [W45lo, W45hi]
    exact ⟨Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr this.2.1),
      Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (this.2.2 this.2.1))⟩
  | assoc p q r =>
    simp only [W45lo, W45hi, Set.union_assoc, and_self]
  | cell_id s i h =>
    simp [W45lo, W45hi, Flag.single]
  | cell_comp s i j k F G hF hG h =>
    simp only [W45lo, W45hi, Flag.union, Set.image_union, and_self]
  | restrict s θ i j F h h' ha hb ha' hb' =>
    simp only [W45lo, W45hi, W45_label_map, Set.image_comp]
    exact ⟨rfl, rfl⟩

abbrev W45X : SSet.{0} := nerve (Fin 3)

def W45ht : Option (Vertex W45X) → ℕ
  | none => 3
  | some v => ((v.obj 0 : Fin 3) : ℕ)

lemma W45_ht_label_mono {n : ℕ} (s : Simplex W45X n) {c c' : ConeIndex n} (h : c ≤ c') :
    W45ht (label s c) ≤ W45ht (label s c') := by
  cases c' with
  | none =>
    cases c with
    | none => exact le_rfl
    | some k =>
      show ((s.obj k : Fin 3) : ℕ) ≤ 3
      have := (s.obj k).isLt
      omega
  | some k' =>
    cases c with
    | none => exact absurd h (WithTop.not_top_le_coe k')
    | some k =>
      have hk : k ≤ k' := WithTop.coe_le_coe.mp h
      show ((s.obj k : Fin 3) : ℕ) ≤ ((s.obj k' : Fin 3) : ℕ)
      exact (s.map (homOfLE hk)).le

lemma W45_height {a b : Option (Vertex W45X)} (p : Path W45X a b) :
    ∀ c ∈ W45hi p, W45ht a ≤ W45ht c ∧ W45ht c ≤ W45ht b := by
  induction p with
  | id a =>
    intro c hc
    simp only [W45hi, Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨le_rfl, le_rfl⟩
  | cell s i j F h ha hb =>
    subst ha hb
    rintro _ ⟨c, hc, rfl⟩
    have := h.2.2.2 hc
    exact ⟨W45_ht_label_mono s this.1, W45_ht_label_mono s this.2⟩
  | comp p q ihp ihq =>
    intro c hc
    rcases hc with hc | hc
    · have h1 := ihp c hc
      have h2 := ihq _ ((W45_ends q).2.2 (W45_ends q).1)
      exact ⟨h1.1, h1.2.trans h2.2⟩
    · have h1 := ihq c hc
      have h2 := ihp _ ((W45_ends p).2.2 (W45_ends p).1)
      exact ⟨h2.2.trans h1.1, h1.2⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333754.main) := by
  intro hmain
  let s : Simplex W45X 2 := (𝟭 (Fin 3) : Fin 3 ⥤ Fin 3)
  let F : OMA.S_mo_333754.Flag (ConeIndex 2) :=
    ⟨{↑(0 : Fin 3), ⊤}, {↑(0 : Fin 3), ↑(1 : Fin 3), ↑(2 : Fin 3), ⊤}⟩
  have hF : F.Between ↑(0 : Fin 3) ⊤ := by
    refine ⟨by simp [F], by simp [F], ?_, ?_⟩
    · intro c hc
      simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
      tauto
    · intro c _
      refine ⟨?_, le_top⟩
      cases c with
      | none => exact le_top
      | some k => exact WithTop.coe_le_coe.mpr (Fin.zero_le k)
  let p : Path W45X (some (vertex s 0)) none := .cell s ↑(0 : Fin 3) ⊤ F hF rfl rfl
  obtain ⟨f, g, hfg⟩ := hmain W45X inferInstance (vertex s 0) (Quot.mk _ p)
  have key : (W45lo p, W45hi p) = (W45lo (Path.comp g (coneEdge f)),
      W45hi (Path.comp g (coneEdge f))) :=
    congrArg (Quot.lift (fun q => (W45lo q, W45hi q))
      (fun _ _ h => Prod.ext (W45_resp h).1 (W45_resp h).2)) hfg
  obtain ⟨hlo, hhi⟩ := Prod.ext_iff.mp key
  simp only at hlo hhi
  -- the source vertex of f has height 0
  have hf0 : some (vertex f 0) ∈ W45lo p := by
    rw [hlo]
    right
    exact ⟨↑(0 : Fin 2), by simp [coneEdgeFlag], rfl⟩
  have hf0' : W45ht (some (vertex f 0)) = 0 := by
    obtain ⟨c, hc, hce⟩ := hf0
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · rw [← hce]
      rfl
    · cases hce
  have hg := W45_height g
  have hs0 : W45ht (some (vertex s 0)) = 0 := rfl
  have hmem : ∀ x ∈ W45hi p, W45ht x = 0 ∨ x = label f ↑(1 : Fin 2) ∨ x = none := by
    intro x hx
    rw [hhi] at hx
    rcases hx with hx | ⟨c, hc, rfl⟩
    · left
      have := hg x hx
      omega
    · simp only [coneEdgeFlag, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl
      · left
        exact hf0'
      · right; left; rfl
      · right; right; rfl
  have h1 := hmem (some (vertex s 1)) ⟨↑(1 : Fin 3), by simp [F], rfl⟩
  have h2 := hmem (some (vertex s 2)) ⟨↑(2 : Fin 3), by simp [F], rfl⟩
  have e1 : W45ht (some (vertex s 1)) = 1 := rfl
  have e2 : W45ht (some (vertex s 2)) = 2 := rfl
  rcases h1 with h1 | h1 | h1
  · omega
  · rcases h2 with h2 | h2 | h2
    · omega
    · rw [← h1] at h2
      rw [h2] at e2
      omega
    · exact absurd h2 (by simp)
  · exact absurd h1 (by simp)
