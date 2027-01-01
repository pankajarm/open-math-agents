import OMAStatements.S_arxiv_2112_09888_c2
import Mathlib

namespace OMAProof.S_arxiv_2112_09888_c2

open OMA.S_arxiv_2112_09888_c2

theorem splitTo_cons (u v m a x : Pt) (t : List Pt) : ∃ r, splitTo u v m a (x :: t) = x :: r := by
  cases t with
  | nil => unfold splitTo; split_ifs <;> exact ⟨_, rfl⟩
  | cons y t => unfold splitTo; split_ifs <;> exact ⟨_, rfl⟩

theorem mem_edges_splitTo (u v m a : Pt) (e : Sym2 Pt) : ∀ l : List Pt,
    e ∈ edgesTo a (splitTo u v m a l) ↔
      (e ∈ edgesTo a l ∧ e ≠ s(u, v)) ∨ (s(u, v) ∈ edgesTo a l ∧ (e = s(u, m) ∨ e = s(m, v)))
  | [] => by simp [splitTo, edgesTo]
  | [x] => by
    by_cases h : s(x, a) = s(u, v)
    · simp only [splitTo, if_pos h, edgesTo, List.mem_cons, List.not_mem_nil, or_false]
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp only [Sym2.eq_swap (a := x) (b := a), Sym2.eq_swap (a := x) (b := m), Sym2.eq_swap (a := m) (b := a)]
        tauto
    · simp only [splitTo, if_neg h, edgesTo, List.mem_cons, List.not_mem_nil, or_false]
      have h' : s(u, v) ≠ s(x, a) := fun q => h q.symm
      constructor
      · rintro rfl; exact Or.inl ⟨rfl, h⟩
      · rintro (q | q)
        · exact q.1
        · exact absurd q.1 h'
  | x :: y :: t => by
    have ih := mem_edges_splitTo u v m a e (y :: t)
    obtain ⟨r, hr⟩ := splitTo_cons u v m a y t
    by_cases h : s(x, y) = s(u, v)
    · simp only [splitTo, if_pos h]
      rw [hr] at ih ⊢
      simp only [edgesTo, List.mem_cons, ih]
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · tauto
      · simp only [Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := x) (b := m), Sym2.eq_swap (a := m) (b := y)]
        tauto
    · simp only [splitTo, if_neg h]
      rw [hr] at ih ⊢
      simp only [edgesTo, List.mem_cons, ih]
      have h' : s(u, v) ≠ s(x, y) := fun q => h q.symm
      constructor
      · rintro (rfl | q | q)
        · exact Or.inl ⟨Or.inl rfl, h⟩
        · exact Or.inl ⟨Or.inr q.1, q.2⟩
        · exact Or.inr ⟨Or.inr q.1, q.2⟩
      · rintro (⟨q | q, q'⟩ | ⟨q | q, q'⟩)
        · exact Or.inl q
        · exact Or.inr (Or.inl ⟨q, q'⟩)
        · exact absurd q h'
        · exact Or.inr (Or.inr ⟨q, q'⟩)

theorem mem_splitTo (u v m a p : Pt) : ∀ l : List Pt,
    p ∈ splitTo u v m a l ↔ p ∈ l ∨ (s(u, v) ∈ edgesTo a l ∧ p = m)
  | [] => by simp [splitTo, edgesTo]
  | [x] => by
    by_cases h : s(x, a) = s(u, v)
    · simp [splitTo, edgesTo, h]
    · have h' : s(u, v) ≠ s(x, a) := fun q => h q.symm
      simp only [splitTo, if_neg h, edgesTo, List.mem_cons, List.not_mem_nil, or_false]
      tauto
  | x :: y :: t => by
    have ih := mem_splitTo u v m a p (y :: t)
    by_cases h : s(x, y) = s(u, v)
    · simp only [splitTo, if_pos h, edgesTo, List.mem_cons (a := p), ih]
      have : s(u, v) ∈ s(x, y) :: edgesTo a (y :: t) := by simp [h]
      tauto
    · have h' : s(u, v) ≠ s(x, y) := fun q => h q.symm
      simp only [splitTo, if_neg h, edgesTo, List.mem_cons (a := p), List.mem_cons (a := s(u, v)), ih]
      tauto

theorem splitTo_eq (u v m a : Pt) : ∀ l : List Pt, s(u, v) ∉ edgesTo a l → splitTo u v m a l = l
  | [], _ => rfl
  | [x], h => by
    have h' : s(x, a) ≠ s(u, v) := fun q => h (by simp [edgesTo, q])
    rw [splitTo, if_neg h']
  | x :: y :: t, h => by
    simp only [edgesTo, List.mem_cons, not_or] at h
    rw [splitTo, if_neg (fun q => h.1 q.symm), splitTo_eq u v m a (y :: t) h.2]

theorem mem_edges_splitCell (u v m : Pt) (e : Sym2 Pt) (c : Cell) : e ∈ cellEdges (splitCell u v m c) ↔
    (e ∈ cellEdges c ∧ e ≠ s(u, v)) ∨ (s(u, v) ∈ cellEdges c ∧ (e = s(u, m) ∨ e = s(m, v))) := by
  cases c with
  | nil => simp [splitCell, cellEdges]
  | cons a t =>
    have := mem_edges_splitTo u v m a e (a :: t)
    obtain ⟨r, hr⟩ := splitTo_cons u v m a a t
    simp only [splitCell, cellEdges]
    rw [hr] at this ⊢
    exact this

theorem mem_splitCell (u v m p : Pt) (c : Cell) :
    p ∈ splitCell u v m c ↔ p ∈ c ∨ (s(u, v) ∈ cellEdges c ∧ p = m) := by
  cases c with
  | nil => simp [splitCell, cellEdges]
  | cons a t => exact mem_splitTo u v m a p (a :: t)

theorem splitCell_eq (u v m : Pt) (c : Cell) (h : s(u, v) ∉ cellEdges c) : splitCell u v m c = c := by
  cases c with
  | nil => rfl
  | cons a t => exact splitTo_eq u v m a (a :: t) h

theorem mem_verts (M : Mesh) (p : Pt) : p ∈ verts M ↔ ∃ c ∈ M, p ∈ c := by simp [verts]

theorem mem_edges (M : Mesh) (e : Sym2 Pt) : e ∈ edges M ↔ ∃ c ∈ M, e ∈ cellEdges c := by simp [edges]

theorem edgesTo_length (a : Pt) : ∀ l : List Pt, (edgesTo a l).length = l.length
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by simp [edgesTo, edgesTo_length a (y :: t)]

theorem cellEdges_length (c : Cell) : (cellEdges c).length = c.length := by
  cases c with
  | nil => rfl
  | cons a t => exact edgesTo_length a _

theorem edgesTo_mem (a : Pt) (e : Sym2 Pt) (p : Pt) (hp : p ∈ e) : ∀ l : List Pt, e ∈ edgesTo a l → p = a ∨ p ∈ l
  | [], h => by simp [edgesTo] at h
  | [x], h => by
    simp only [edgesTo, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    simp only [Sym2.mem_iff] at hp
    simp; tauto
  | x :: y :: t, h => by
    simp only [edgesTo, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [Sym2.mem_iff] at hp
      simp only [List.mem_cons]; tauto
    · have := edgesTo_mem a e p hp (y :: t) h
      rw [List.mem_cons]; tauto

theorem cellEdges_mem (c : Cell) (e : Sym2 Pt) (p : Pt) (hp : p ∈ e) (h : e ∈ cellEdges c) : p ∈ c := by
  cases c with
  | nil => simp [cellEdges] at h
  | cons a t =>
    rcases edgesTo_mem a e p hp _ h with rfl | h
    · simp
    · exact h

theorem edgesTo_append (z x : Pt) (T : List Pt) : ∀ L : List Pt,
    edgesTo z (L ++ x :: T) = edgesTo x L ++ edgesTo z (x :: T)
  | [] => rfl
  | [y] => rfl
  | y :: w :: t => by
    have := edgesTo_append z x T (w :: t)
    simp only [List.cons_append] at this ⊢
    simp [edgesTo, this]

theorem cellEdges_two (a b : Pt) (L₁ L₂ : List Pt) :
    cellEdges (a :: L₁ ++ b :: L₂) = edgesTo b (a :: L₁) ++ edgesTo a (b :: L₂) := edgesTo_append a b L₂ (a :: L₁)

theorem mem_cellEdges_rot {c d : Cell} (h : c.IsRotated d) (e : Sym2 Pt) : e ∈ cellEdges c ↔ e ∈ cellEdges d := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  set k := n % c.length
  conv_lhs => rw [← List.take_append_drop k c]
  generalize c.take k = A
  generalize c.drop k = B
  cases A with
  | nil => simp
  | cons a A =>
    cases B with
    | nil => simp
    | cons b B => rw [cellEdges_two, cellEdges_two]; simp [or_comm]

/-- Effect of the cut on vertices and edges. -/
theorem cut_verts {c₂ : Cell} {R : Mesh} {a b : Pt} {L₁ L₂ : List Pt} (h : c₂.IsRotated (a :: L₁ ++ b :: L₂)) :
    verts ((a :: L₁ ++ [b]) :: (b :: L₂ ++ [a]) :: R) = verts (c₂ :: R) := by
  ext p
  simp only [mem_verts, List.mem_cons, exists_eq_or_imp, h.mem_iff, List.mem_append, List.cons_append,
    List.not_mem_nil, or_false]
  tauto

theorem cut_edges {c₂ : Cell} {R : Mesh} {a b : Pt} {L₁ L₂ : List Pt} (h : c₂.IsRotated (a :: L₁ ++ b :: L₂)) :
    edges ((a :: L₁ ++ [b]) :: (b :: L₂ ++ [a]) :: R) = insert s(a, b) (edges (c₂ :: R)) := by
  ext e
  simp only [mem_edges, List.mem_cons (b := c₂), List.mem_cons (b := a :: L₁ ++ [b]),
    List.mem_cons (b := b :: L₂ ++ [a]), exists_eq_or_imp, mem_cellEdges_rot h, Finset.mem_insert, cellEdges_two,
    List.mem_append]
  simp only [edgesTo, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_swap (a := b) (b := a)]
  tauto

theorem map_verts {M : Mesh} {u v m : Pt} (h : s(u, v) ∈ edges M) :
    verts (M.map (splitCell u v m)) = insert m (verts M) := by
  ext p
  simp only [mem_verts, List.mem_map, exists_exists_and_eq_and, mem_splitCell, Finset.mem_insert]
  rw [mem_edges] at h
  obtain ⟨c, hc, hc'⟩ := h
  constructor
  · rintro ⟨d, hd, q | q⟩
    · exact Or.inr ⟨d, hd, q⟩
    · exact Or.inl q.2
  · rintro (q | ⟨d, hd, q⟩)
    · exact ⟨c, hc, Or.inr ⟨hc', q⟩⟩
    · exact ⟨d, hd, Or.inl q⟩

theorem map_edges {M : Mesh} {u v m : Pt} (h : s(u, v) ∈ edges M) :
    edges (M.map (splitCell u v m)) = insert s(u, m) (insert s(m, v) ((edges M).erase s(u, v))) := by
  ext e
  simp only [mem_edges, List.mem_map, exists_exists_and_eq_and, mem_edges_splitCell, Finset.mem_insert,
    Finset.mem_erase]
  rw [mem_edges] at h
  obtain ⟨c, hc, hc'⟩ := h
  constructor
  · rintro ⟨d, hd, q | q⟩
    · exact Or.inr (Or.inr ⟨q.2, d, hd, q.1⟩)
    · tauto
  · rintro (q | q | ⟨q', d, hd, q⟩)
    · exact ⟨c, hc, Or.inr ⟨hc', Or.inl q⟩⟩
    · exact ⟨c, hc, Or.inr ⟨hc', Or.inr q⟩⟩
    · exact ⟨d, hd, Or.inl ⟨q, q'⟩⟩

theorem addNode_le {c c' : Cell} {R R' : Mesh} (h : AddNode c R c' R') :
    R'.length = R.length ∧ (verts (c' :: R')).card ≤ (verts (c :: R)).card + 1 ∧
      (edges (c' :: R')).card ≤ (edges (c :: R)).card + 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨u, v, m, he, -, rfl, rfl⟩
  · simp
  · have he' : s(u, v) ∈ edges (c :: R) := (mem_edges _ _).2 ⟨c, by simp, he⟩
    rw [← List.map_cons (f := splitCell u v m), map_verts he', map_edges he']
    refine ⟨by simp, Finset.card_insert_le _ _, ?_⟩
    have h1 := Finset.card_insert_le s(u, m) (insert s(m, v) ((edges (c :: R)).erase s(u, v)))
    have h2 := Finset.card_insert_le s(m, v) ((edges (c :: R)).erase s(u, v))
    have h3 := Finset.card_erase_add_one he'
    omega

theorem step_le {M N : Mesh} (h : Step M N) :
    N.length = M.length + 1 ∧ (verts N).card ≤ (verts M).card + 2 ∧ (edges N).card ≤ (edges M).card + 3 := by
  obtain ⟨c, c₁, c₂, R, R₁, R₂, a, b, L₁, L₂, hp, h1, h2, hr, -, -, rfl⟩ := h
  have e1 : verts M = verts (c :: R) := by ext p; simp only [mem_verts, hp.mem_iff]
  have e2 : edges M = edges (c :: R) := by ext p; simp only [mem_edges, hp.mem_iff]
  obtain ⟨a1, a2, a3⟩ := addNode_le h1
  obtain ⟨b1, b2, b3⟩ := addNode_le h2
  rw [cut_verts hr, cut_edges hr, e1, e2, hp.length_eq]
  have := Finset.card_insert_le s(a, b) (edges (c₂ :: R₂))
  refine ⟨by simp [a1, b1], by omega, by omega⟩

theorem steps_le {n : ℕ} {M N : Mesh} (h : Steps n M N) :
    N.length = M.length + n ∧ (verts N).card ≤ (verts M).card + 2 * n ∧
      (edges N).card ≤ (edges M).card + 3 * n := by
  induction h with
  | zero M => simp
  | succ h1 h2 ih =>
    have := step_le h2
    omega

theorem cost (k : ℕ) (hk : 1 ≤ k) : 2 + 3 * (k - 1) = 3 * k - 1 := by omega

theorem unk_le (k n : ℕ) (M N : Mesh) (hk : 1 ≤ k) (h : Steps n M N) :
    N.length = M.length + n ∧ unknowns k N ≤ unknowns k M + (3 * k - 1 + k * (k - 1) / 2) * n := by
  obtain ⟨h1, h2, h3⟩ := steps_le h
  refine ⟨h1, ?_⟩
  unfold unknowns
  rw [h1, ← cost k hk]
  have := Nat.mul_le_mul_left (k - 1) h3
  nlinarith

theorem count_le (K : ℕ) (M : Mesh) (h : ∀ c ∈ M, c.length ≤ K) :
    (verts M).card ≤ K * M.length ∧ (edges M).card ≤ K * M.length := by
  have hv : M.flatten.length ≤ K * M.length := by
    induction M with
    | nil => simp
    | cons c M ih =>
      have := ih fun d hd => h d (by simp [hd])
      have := h c (by simp)
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      nlinarith
  have hE : (M.flatMap cellEdges).length = M.flatten.length := by
    clear h hv
    induction M with
    | nil => rfl
    | cons c M ih => simp [cellEdges_length] at ih ⊢
  exact ⟨(List.toFinset_card_le _).trans hv, (List.toFinset_card_le _).trans (hE.le.trans hv)⟩

theorem unk_le' (k K n : ℕ) (M N : Mesh) (hk : 1 ≤ k) (hK : 3 ≤ K) (hM : ∀ c ∈ M, c.length ≤ K) (h : Steps n M N) :
    unknowns k N ≤ (K * k + k * (k - 1) / 2) * N.length := by
  obtain ⟨h1, h2⟩ := unk_le k n M N hk h
  obtain ⟨h3, h4⟩ := count_le K M hM
  refine h2.trans ?_
  unfold unknowns
  rw [h1]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 3 * (j + 1) - 1 ≤ K * (j + 1) := by
    have := Nat.mul_le_mul_right (j + 1) hK
    omega
  have h5 := Nat.mul_le_mul_left j h4
  have h6 := Nat.mul_le_mul_right n e
  simp only [Nat.add_sub_cancel] at *
  generalize (j + 1) * j / 2 = q at *
  nlinarith

/-- The marked cell of the example. -/
def T (x : ℝ) : Cell := [(x, 1), (0, 1), (0, 0), (x, 0)]

theorem split_tail (x : ℝ) (m : Pt) : ∀ L : List Pt, (0, 0) ∉ L → x ≠ 0 →
    splitTo (0, 0) (x, 0) m (0, 0) (L ++ [(x, 0)]) = L ++ [(x, 0), m]
  | [], _, _ => by simp [splitTo, Sym2.eq_swap]
  | [y], h, hx => by
    have hy : y ≠ (0, 0) := fun q => h (by simp [q])
    have hx' : ((x, 0) : Pt) ≠ (0, 0) := by simp [hx]
    have : s(y, ((x, 0) : Pt)) ≠ s((0, 0), (x, 0)) := by
      rw [Ne, Sym2.eq_iff]; tauto
    simp only [List.cons_append, List.nil_append]
    rw [splitTo, if_neg this]
    simp [splitTo, Sym2.eq_swap]
  | y :: z :: t, h, hx => by
    have hy : y ≠ (0, 0) := fun q => h (by simp [q])
    have hz : z ≠ (0, 0) := fun q => h (by simp [q])
    have : s(y, z) ≠ s(((0, 0) : Pt), (x, 0)) := by
      rw [Ne, Sym2.eq_iff]; tauto
    have ih := split_tail x m (z :: t) (fun q => h (List.mem_cons_of_mem _ q)) hx
    simp only [List.cons_append] at ih ⊢
    rw [splitTo, if_neg this, ih]

/-- The unmarked cell of the example. -/
def Bt (x : ℝ) (L : List Pt) : Cell := (0, 0) :: (((0, -1) : Pt) :: (1, -1) :: L) ++ [(x, 0)]

theorem split_Bt (x : ℝ) (m : Pt) (L : List Pt) (h : (0, 0) ∉ L) (hx : x ≠ 0) :
    splitCell (0, 0) (x, 0) m (Bt x L) = Bt x L ++ [m] := by
  have h1 : s(((0, 0) : Pt), ((0, -1) : Pt)) ≠ s((0, 0), (x, 0)) := by
    rw [Ne, Sym2.eq_iff]; simp
  have h2 := split_tail x m (((0, -1) : Pt) :: (1, -1) :: L) (by simp [h]) hx
  simp only [Bt, splitCell, List.cons_append] at h2 ⊢
  rw [splitTo, if_neg h1, h2]
  simp

/-- State of the example after `n` steps, compared with the initial mesh. -/
def Inv (M : Mesh) (n : ℕ) (x : ℝ) (N : Mesh) : Prop :=
  0 < x ∧ Steps n M N ∧ (verts N).card = (verts M).card + 2 * n ∧ (edges N).card = (edges M).card + 3 * n ∧
    (∀ p ∈ verts N, 0 < p.1 → x ≤ p.1) ∧
    ∃ (R : Mesh) (L : List Pt), N = T x :: R ∧ Bt x L ∈ R ∧ (0, 0) ∉ L ∧ (∀ p ∈ L, p.2 ≤ 0) ∧ L.length = n

theorem new_card {M : Mesh} {u v m : Pt} (h : s(u, v) ∈ edges M) (hm : m ∉ verts M) (huv : u ≠ v) :
    (verts (M.map (splitCell u v m))).card = (verts M).card + 1 ∧
      (edges (M.map (splitCell u v m))).card = (edges M).card + 1 := by
  have key : ∀ e ∈ edges M, m ∉ e := by
    intro e he hme
    obtain ⟨c, hc, hc'⟩ := (mem_edges _ _).1 he
    exact hm ((mem_verts _ _).2 ⟨c, hc, cellEdges_mem c e m hme hc'⟩)
  have hmu : m ≠ u := fun q => key _ h (by simp [q])
  rw [map_verts h, map_edges h, Finset.card_insert_of_notMem hm, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_erase_add_one h]
  · exact ⟨rfl, rfl⟩
  · intro q; exact key _ (Finset.mem_of_mem_erase q) (by simp)
  · rw [Finset.mem_insert]
    rintro (q | q)
    · rw [Sym2.eq_iff] at q; tauto
    · exact key _ (Finset.mem_of_mem_erase q) (by simp)

theorem inv_step {M N : Mesh} {n : ℕ} {x : ℝ} (h : Inv M n x N) : ∃ N', Inv M (n + 1) (x / 2) N' := by
  obtain ⟨hx, hs, hV, hE, hmin, R, L, rfl, hB, hL0, hL2, hLn⟩ := h
  have hx0 : x ≠ 0 := hx.ne'
  have hx2 : x / 2 ≠ x := by intro q; linarith
  have hx3 : x / 2 ≠ 0 := by positivity
  set m : Pt := (x / 2, 0) with hm
  set m' : Pt := (x / 2, 1) with hm'
  set c₁ : Cell := [(x, 1), (0, 1), (0, 0), m, (x, 0)] with hc₁
  set c₂ : Cell := [(x, 1), m', (0, 1), (0, 0), m, (x, 0)] with hc₂
  set R₁ := R.map (splitCell (0, 0) (x, 0) m) with hR₁
  set R₂ := R₁.map (splitCell (x, 1) (0, 1) m') with hR₂
  have s1 : splitCell (0, 0) (x, 0) m (T x) = c₁ := by
    simp [T, splitCell, splitTo, hc₁, hx0]
  have s2 : splitCell (x, 1) (0, 1) m' c₁ = c₂ := by
    simp [splitCell, splitTo, hc₁, hc₂, hx0, hm, hx3]
  have hn1 : m ∉ verts (T x :: R) := by
    intro q
    have := hmin _ q (by simp [hm, hx])
    simp only [hm] at this; linarith
  have he1c : s(((0, 0) : Pt), (x, 0)) ∈ cellEdges (T x) := by simp [T, cellEdges, edgesTo]
  have he1 : s(((0, 0) : Pt), (x, 0)) ∈ edges (T x :: R) := (mem_edges _ _).2 ⟨_, by simp, he1c⟩
  have e1 : (T x :: R).map (splitCell (0, 0) (x, 0) m) = c₁ :: R₁ := by rw [List.map_cons, s1]
  have v1 : verts (c₁ :: R₁) = insert m (verts (T x :: R)) := by rw [← e1, map_verts he1]
  obtain ⟨k1, k1'⟩ := new_card he1 hn1 (by simp [hx0.symm])
  rw [e1] at k1 k1'
  have hn2 : m' ∉ verts (c₁ :: R₁) := by
    rw [v1, Finset.mem_insert]
    rintro (q | q)
    · simp [hm, hm'] at q
    · have := hmin _ q (by simp [hm', hx])
      simp only [hm'] at this; linarith
  have he2c : s(((x, 1) : Pt), (0, 1)) ∈ cellEdges c₁ := by simp [hc₁, cellEdges, edgesTo]
  have he2 : s(((x, 1) : Pt), (0, 1)) ∈ edges (c₁ :: R₁) := (mem_edges _ _).2 ⟨_, by simp, he2c⟩
  have e2 : (c₁ :: R₁).map (splitCell (x, 1) (0, 1) m') = c₂ :: R₂ := by rw [List.map_cons, s2]
  have v2 : verts (c₂ :: R₂) = insert m' (verts (c₁ :: R₁)) := by rw [← e2, map_verts he2]
  obtain ⟨k2, k2'⟩ := new_card he2 hn2 (by simp [hx0])
  rw [e2] at k2 k2'
  have hrot : c₂.IsRotated (m' :: [(0, 1), (0, 0)] ++ m :: [(x, 0), (x, 1)]) := ⟨1, by simp [hc₂]⟩
  have hn3 : s(m', m) ∉ edges (c₂ :: R₂) := by
    rw [← e2, map_edges he2, Finset.mem_insert, Finset.mem_insert]
    rintro (q | q | q)
    · rw [Sym2.eq_iff] at q; simp [hm, hm', hx2] at q
    · rw [Sym2.eq_iff] at q; simp [hm, hm', hx3] at q
    · obtain ⟨c, hc, hc'⟩ := (mem_edges _ _).1 (Finset.mem_of_mem_erase q)
      exact hn2 ((mem_verts _ _).2 ⟨c, hc, cellEdges_mem c _ m' (by simp) hc'⟩)
  have vN := cut_verts (R := R₂) hrot
  refine ⟨_, by positivity, Steps.succ hs ⟨T x, c₁, c₂, R, R₁, R₂, m', m, [(0, 1), (0, 0)], [(x, 0), (x, 1)],
    List.Perm.refl _, Or.inr ⟨_, _, m, he1c, ?_, s1.symm, rfl⟩, Or.inr ⟨_, _, m', he2c, ?_, s2.symm, rfl⟩,
    hrot, by simp, by simp, rfl⟩, ?_, ?_, ?_, _, L ++ [(x, 0)], rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp [hm]; ring
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp [hm']
    · ring
    · norm_num
  · rw [vN, k2, k1, hV]; ring
  · rw [cut_edges hrot, Finset.card_insert_of_notMem hn3, k2', k1', hE]; ring
  · rw [vN, v2, v1]
    intro p hp h0
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · simp [hm']
    · simp [hm]
    · have := hmin p hp h0; linarith
  · refine List.mem_cons_of_mem _ ?_
    have q1 : Bt x L ++ [m] ∈ R₁ := by
      rw [← split_Bt x m L hL0 hx0]; exact List.mem_map_of_mem hB
    have q2 : splitCell (x, 1) (0, 1) m' (Bt x L ++ [m]) = Bt x L ++ [m] := by
      apply splitCell_eq
      intro q
      have := cellEdges_mem _ _ ((x, 1) : Pt) (by simp) q
      simp only [Bt, hm, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
      rcases this with q | q | q | (q | q) | q
      · simp at q
      · simp at q; linarith
      · simp at q; linarith
      · have := hL2 _ q; norm_num at this
      · simp at q
      · simp at q
    have q3 : Bt x L ++ [m] ∈ R₂ := by
      have := List.mem_map_of_mem (f := splitCell (x, 1) (0, 1) m') q1
      rwa [q2] at this
    have q4 : Bt (x / 2) (L ++ [(x, 0)]) = Bt x L ++ [m] := by simp [Bt, hm]
    rw [q4]; exact q3
  · simp [hL0, hx0.symm]
  · intro p hp
    rcases List.mem_append.1 hp with q | q
    · exact hL2 p q
    · simp at q; simp [q]
  · simp [hLn]

theorem example_exists : ∃ M : Mesh, M.length = 2 ∧ (∀ c ∈ M, c.length = 4) ∧ ∀ n : ℕ, ∃ N : Mesh, Steps n M N ∧
    (∀ k : ℕ, 1 ≤ k → unknowns k N = unknowns k M + (3 * k - 1 + k * (k - 1) / 2) * n) ∧
    ∃ c ∈ N, n + 4 ≤ c.length := by
  refine ⟨[T 1, Bt 1 []], rfl, by simp [T, Bt], fun n => ?_⟩
  have : ∃ x N, Inv [T 1, Bt 1 []] n x N := by
    induction n with
    | zero =>
      refine ⟨1, _, one_pos, Steps.zero _, rfl, rfl, ?_, [Bt 1 []], [], rfl, by simp, by simp, by simp, rfl⟩
      intro p hp h0
      obtain ⟨c, hc, hp⟩ := (mem_verts _ _).1 hp
      simp only [T, Bt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp_all
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp_all
    | succ n ih =>
      obtain ⟨x, N, h⟩ := ih
      exact ⟨x / 2, inv_step h⟩
  obtain ⟨x, N, hx, hs, hV, hE, -, R, L, rfl, hB, -, -, hLn⟩ := this
  refine ⟨_, hs, fun k hk => ?_, Bt x L, List.mem_cons_of_mem _ hB, by simp [Bt, hLn]⟩
  have hl := (steps_le hs).1
  unfold unknowns
  rw [hl, hV, hE, ← cost k hk]
  ring

end OMAProof.S_arxiv_2112_09888_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_09888_c2.main :=
  ⟨OMAProof.S_arxiv_2112_09888_c2.unk_le, OMAProof.S_arxiv_2112_09888_c2.unk_le',
    OMAProof.S_arxiv_2112_09888_c2.example_exists⟩
