import OMAStatements.S_arxiv_2610_27814_c2
open OMA.S_arxiv_2610_27814_c2
variable {K V B : Type} [Field K] [DecidableEq V]

private def Pencil (p : Point K) (u : Line K) : Prop :=
  u.2.2 = -(u.1*p.1+u.2.1*p.2)

private lemma first (p q : Point K) : Pencil p (line p q) := by
  simp only [Pencil,line]; ring

private lemma second (p q : Point K) : Pencil q (line p q) := by
  simp only [Pencil,line]; ring

private lemma coords {p : Point K} {x y a : Line K} (hx : Pencil p x) (hy : Pencil p y)
    (detxy : det x y ≠ 0) (ha : Pencil p a) : ∃ r s, a = blend r s x y := by
  refine ⟨det a y / det x y, det x a / det x y, ?_⟩
  unfold Pencil at hx hy ha
  unfold det at *
  apply Prod.ext
  · dsimp [blend]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff detxy]; ring
  apply Prod.ext
  · dsimp [blend]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff detxy]; ring
  · dsimp [blend]; rw [hx,hy,ha]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff detxy]; ring

private lemma decomp {p q : Point K} (ne : p ≠ q) (r : Line K) :
    ∃ a b, Pencil p a ∧ Pencil q b ∧ r = blend 1 1 a b := by
  let C := r.2.2 + r.1*q.1 + r.2.1*q.2
  have h : ∃ u v : K, u*(q.1-p.1)+v*(q.2-p.2) = C := by
    by_cases e : q.1 = p.1
    · have d : q.2-p.2 ≠ 0 := sub_ne_zero.mpr (fun eq => ne (Prod.ext e.symm eq.symm))
      exact ⟨0,C/(q.2-p.2),by rw [zero_mul,zero_add,div_mul_cancel₀ _ d]⟩
    · exact ⟨C/(q.1-p.1),0,by rw [zero_mul,add_zero,div_mul_cancel₀ _ (sub_ne_zero.mpr e)]⟩
  obtain ⟨u,v,h⟩ := h
  refine ⟨(u,v,-(u*p.1+v*p.2)),(r.1-u,r.2.1-v,r.2.2+(u*p.1+v*p.2)),rfl,?_,?_⟩
  · simp only [Pencil]
    calc
      _ = C - r.1*q.1 - r.2.1*q.2 + (u*p.1+v*p.2) := by unfold C; ring
      _ = _ := by rw [← h]; ring
  · apply Prod.ext
    · dsimp [blend]; ring
    apply Prod.ext <;> dsimp [blend] <;> ring

variable {M : Mesh K V B} {i j : V}
private def piece (i : V) (a b c d e g : Line K) : Load K V := fun k z =>
  if i = k then evalL a z * evalL b z * evalL c z * evalL d z * evalL e z * evalL g z else 0

private lemma splitFirst {x y a b c d e g : Line K}
    (h : ∃ r s, a = blend r s x y)
    (A : Span M false (piece i b c d e x g)) (B' : Span M false (piece i b c d e y g)) :
    Span M false (piece i a b c d e g) := by
  obtain ⟨r,s,rfl⟩ := h
  have eq : piece i (blend r s x y) b c d e g = fun k z =>
      r * piece i b c d e x g k z + s * piece i b c d e y g k z := by
    funext k z
    have lin : evalL (blend r s x y) z = r * evalL x z + s * evalL y z := by
      simp only [blend, evalL]; ring
    simp only [piece, lin]
    split <;> ring
  rw [eq]
  exact .combine _ _ A B'

private def Spokes (M : Mesh K V B) := ∀ i, ∃ a b, M.spoke i a ∧ M.spoke i b ∧
      det (line (M.inside i) (M.rim a)) (line (M.inside i) (M.rim b)) ≠ 0

set_option maxHeartbeats 2500000 in
private lemma five (sp : Spokes M) {l p q : Line K} (hl : Pencil (M.inside i) l)
    (hp : Pencil (M.inside i) p) (hq : Pencil (M.inside i) q) (g : Line K) :
    Span M false (atNode i l p q g) := by
  obtain ⟨a,b,A,B',D⟩ := sp i
  let x := line (M.inside i) (M.rim a)
  let y := line (M.inside i) (M.rim b)
  have L := coords (first _ _) (first _ _) D hl
  have P := coords (first _ _) (first _ _) D hp
  have Q := coords (first _ _) (first _ _) D hq
  have eq : atNode i l p q g = piece i l l l p q g := by
    funext k z
    simp only [atNode,piece]
    split <;> ring
  rw [eq]
  apply splitFirst L <;> apply splitFirst L <;> apply splitFirst L <;>
    apply splitFirst P <;> apply splitFirst Q
  · have eq : piece i x x x x x g = atNode i x x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x x x x y g = atNode i x x y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x x x y x g = atNode i x y x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x x x y y g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x x y x x g = atNode i x y x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x x y x y g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x x y y x g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x x y y y g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i x y x x x g = atNode i x y x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x y x x y g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x y x y x g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x y x y y g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i x y y x x g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i x y y x y g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i x y y y x g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i x y y y y g = atNode i y x y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y x x x x g = atNode i x y x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i y x x x y g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i y x x y x g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i y x x y y g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y x y x x g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i y x y x y g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y x y y x g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y x y y y g = atNode i y x y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y y x x x g = atNode i x y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary A _ _ _
  · have eq : piece i y y x x y g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y y x y x g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y y x y y g = atNode i y x y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y y y x x g = atNode i y x x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y y y x y g = atNode i y x y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y y y y x g = atNode i y y x g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _
  · have eq : piece i y y y y y g = atNode i y y y g := by
      funext k z
      simp only [atNode,piece]
      split <;> ring
    rw [eq]
    exact .boundary B' _ _ _

private lemma splitLast {l a b c p q : Line K} (h : a = blend 1 1 p q)
    (A : Span M false (atNode i l b c p)) (B' : Span M false (atNode i l b c q)) :
    Span M false (atNode i l a b c) := by
  subst a
  have eq : atNode i l (blend 1 1 p q) b c = fun k z =>
      1 * atNode i l b c p k z + 1 * atNode i l b c q k z := by
    funext k z
    have lin : evalL (blend 1 1 p q) z = evalL p z + evalL q z := by
      simp only [blend,evalL]; ring
    simp only [atNode,lin]
    split <;> ring
  rw [eq]
  exact .combine _ _ A B'

private lemma endpoints (sp : Spokes M) (edge : M.edge i j) (ne : M.inside i ≠ M.inside j)
    (a b c : Line K) :
    let l := line (M.inside i) (M.inside j)
    Span M false (atNode i l a b c) ∧ Span M false (atNode j l a b c) := by
  let l := line (M.inside i) (M.inside j)
  have move (p q r : Line K) : Span M false (atNode i l p q r) ↔
      Span M false (atNode j l p q r) := by
    have h : Span M false (fun k z => atNode i l p q r k z - atNode j l p q r k z) :=
      .shared edge p q r
    constructor
    · intro u
      have aux (x y : K) : 1*x + -1*(x-y) = y := by ring
      simpa only [aux] using Span.combine 1 (-1) u h
    · intro u
      simpa only [one_mul,sub_add_cancel] using Span.combine 1 1 h u
  have sw (k : V) (p q r : Line K) : atNode k l p q r = atNode k l p r q := by
    funext m z
    simp only [atNode]
    split <;> ring
  have rot (k : V) (p q r : Line K) : atNode k l p q r = atNode k l q r p := by
    funext m z
    simp only [atNode]
    split <;> ring
  have left : Span M false (atNode i l a b c) := by
    obtain ⟨p,u,hp,hu,ha⟩ := decomp ne a
    obtain ⟨q,v,hq,hv,hb⟩ := decomp ne b
    obtain ⟨r,w,hr,hw,hc⟩ := decomp ne c
    have L : Pencil (M.inside i) l := first _ _
    have R : Pencil (M.inside j) l := second _ _
    apply splitLast ha <;> apply splitLast hb <;> apply splitLast hc
    · exact five sp L hp hq r
    · exact five sp L hp hq w
    · rw [sw]; exact five sp L hp hr v
    · rw [move,rot]; exact five sp R hv hw p
    · rw [rot]; exact five sp L hq hr u
    · rw [move,sw]; exact five sp R hu hw q
    · rw [move]; exact five sp R hu hv r
    · rw [move]; exact five sp R hu hv w
  exact ⟨left,(move _ _ _).mp left⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814_c2.main := by
  intro K V B _ _ M distinct sp F h
  induction h with
  | zero => exact .zero
  | combine r s _ _ ih ig => exact .combine r s ih ig
  | boundary e a b c => exact .boundary e a b c
  | shared e a b c => exact .shared e a b c
  | localTerm _ e side a b c =>
    have both := endpoints sp e (distinct _ _ e) a b c
    rcases side with rfl|rfl
    · exact both.1
    · exact both.2
