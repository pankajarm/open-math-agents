import OMAStatements.S_mo_319231
import Mathlib

namespace OMA_H_S
open FirstOrder FirstOrder.Language OMA.S_mo_319231

variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] [LinearOrder M]

noncomputable def G (lt : L.Formula (Fin 2)) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) :
    L.Formula (Fin 1 ⊕ (Fin n ⊕ Fin n)) :=
  Formula.iAlls (Fin m)
    ((Formula.iInf fun i : Fin m => lt.relabel ![Sum.inr i, Sum.inl (Sum.inl 0)]).imp
      ((φ.relabel (Sum.elim Sum.inr fun i => Sum.inl (Sum.inr (Sum.inl i)))).iff
       (φ.relabel (Sum.elim Sum.inr fun i => Sum.inl (Sum.inr (Sum.inr i))))))

lemma G_real (lt : L.Formula (Fin 2)) (hlt : ∀ a b : M, lt.Realize ![a, b] ↔ a < b)
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (c : M) (u v : Fin n → M) :
    (G lt φ).Realize (Sum.elim (fun _ => c) (Sum.elim u v)) ↔
      ∀ a : Fin m → M, (∀ i, a i < c) → (φ.Realize (Sum.elim a u) ↔ φ.Realize (Sum.elim a v)) := by
  unfold G
  rw [Formula.realize_iAlls]
  refine forall_congr' fun a => ?_
  rw [Formula.realize_imp, Formula.realize_iInf, Formula.realize_iff, Formula.realize_relabel,
    Formula.realize_relabel]
  refine imp_congr (forall_congr' fun i => ?_) (iff_of_eq (congrArg₂ Iff ?_ ?_))
  · rw [Formula.realize_relabel, ← hlt]
    apply iff_of_eq
    congr 1
    funext x
    fin_cases x <;> rfl
  all_goals
    congr 1
    funext x
    cases x <;> rfl

lemma part1 [WellFoundedLT M] (hd : OrderDefinable L M) (j : M ↪ₑ[L] M) (hj : ∃ x, j x ≠ x) :
    ∃ k : ℕ → M, (∀ x < k 0, j x = x) ∧ k 0 < j (k 0) ∧ (∀ n, k (n + 1) = j (k n)) ∧
        GoodIndiscernible L k := by
  obtain ⟨lt, hlt⟩ := hd
  have mono : StrictMono j := by
    intro a b h
    have := (j.map_formula lt ![a, b]).2 ((hlt a b).2 h)
    have e : (j ∘ ![a, b]) = ![j a, j b] := by
      funext x; fin_cases x <;> rfl
    rw [e] at this
    exact (hlt _ _).1 this
  obtain ⟨κ, hκ, hmin⟩ := wellFounded_lt.has_min {x : M | j x ≠ x} hj
  have fix : ∀ x < κ, j x = x := fun x hx => by
    by_contra h
    exact hmin x h hx
  have hκ' : κ < j κ := lt_of_le_of_ne (mono.id_le κ) (Ne.symm hκ)
  obtain ⟨k, hk0, hks⟩ : ∃ k : ℕ → M, k 0 = κ ∧ ∀ n, k (n + 1) = j (k n) :=
    ⟨fun n => Nat.rec κ (fun _ x => j x) n, rfl, fun _ => rfl⟩
  have kmono : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero => rw [hks, hk0]; exact hκ'
    | succ n ih =>
      rw [hks (n+1)]
      conv_lhs => rw [hks n]
      exact mono ih
  have J : ∀ r, ∃ J : M ↪ₑ[L] M, ∀ i, J (k i) = k (i + r) := by
    intro r
    induction r with
    | zero => exact ⟨ElementaryEmbedding.refl L M, fun i => rfl⟩
    | succ r ih =>
      obtain ⟨J, hJ⟩ := ih
      refine ⟨j.comp J, fun i => ?_⟩
      rw [ElementaryEmbedding.comp_apply, hJ, ← hks]
      rfl
  have step : ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (r : ℕ) (a : Fin m → M),
      (∀ i, a i < k r) → (φ.Realize (Sum.elim a (fun i => k (r + i.val))) ↔
        φ.Realize (Sum.elim a (fun i => k (r + 1 + i.val)))) := by
    intro m n φ r a ha
    have base : (G lt φ).Realize (Sum.elim (fun _ => k 0)
        (Sum.elim (fun i : Fin n => k i.val) (fun i : Fin n => k (i.val + 1)))) := by
      rw [G_real lt hlt]
      intro b hb
      have := j.map_formula φ (Sum.elim b fun i : Fin n => k i.val)
      have e : (j ∘ Sum.elim b fun i : Fin n => k i.val) = Sum.elim b fun i : Fin n => k (i.val+1) := by
        funext x
        cases x with
        | inl x => exact fix _ (hk0 ▸ hb x)
        | inr x => exact (hks _).symm
      rw [e] at this
      exact this.symm
    obtain ⟨Jr, hJ⟩ := J r
    have := (Jr.map_formula (G lt φ) _).2 base
    have e : (Jr ∘ Sum.elim (fun _ : Fin 1 => k 0)
        (Sum.elim (fun i : Fin n => k i.val) (fun i : Fin n => k (i.val + 1))))
        = Sum.elim (fun _ => k r) (Sum.elim (fun i : Fin n => k (r + i.val))
          (fun i : Fin n => k (r + 1 + i.val))) := by
      funext x
      rcases x with x | x | x
      · simp [hJ]
      · simp [hJ, add_comm]
      · simp only [Function.comp_apply, Sum.elim_inr, hJ]
        congr 1; omega
    rw [e, G_real lt hlt] at this
    exact this a ha
  have steps : ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (r r' : ℕ) (a : Fin m → M),
      r ≤ r' → (∀ i, a i < k r) → (φ.Realize (Sum.elim a (fun i => k (r + i.val))) ↔
        φ.Realize (Sum.elim a (fun i => k (r' + i.val)))) := by
    intro m n φ r r' a h ha
    induction r', h using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      exact ih.trans (step m n φ t a fun i => lt_of_lt_of_le (ha i) (kmono.monotone ht))
  have main : ∀ (n m : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (r : ℕ) (a : Fin m → M)
      (s : Fin n → ℕ), StrictMono s → (∀ i, r ≤ s i) → (∀ i, a i < k r) →
      (φ.Realize (Sum.elim a (k ∘ s)) ↔ φ.Realize (Sum.elim a (fun i => k (r + i.val)))) := by
    intro n
    induction n with
    | zero =>
      intro m φ r a s _ _ _
      have : (k ∘ s) = fun i : Fin 0 => k (r + i.val) := funext fun i => i.elim0
      rw [this]
    | succ n ih =>
      intro m φ r a s hs hr ha
      let g : Fin m ⊕ Fin (n+1) → Fin (m+1) ⊕ Fin n :=
        Sum.elim (fun i => Sum.inl i.castSucc) (Fin.cases (Sum.inl (Fin.last m)) Sum.inr)
      have key : ∀ (s : Fin (n+1) → ℕ) (q : ℕ), StrictMono s → s 0 = q → r ≤ q →
          (φ.Realize (Sum.elim a (k ∘ s)) ↔
            (φ.relabel g).Realize (Sum.elim (Fin.snoc a (k q)) (fun i => k (q + 1 + i.val)))) := by
        intro s q hs hq hrq
        have h1 := ih (m+1) (φ.relabel g) (q+1) (Fin.snoc a (k q)) (s ∘ Fin.succ)
          (hs.comp (Fin.strictMono_succ))
          (fun i => by
            have := hs (Fin.succ_pos i)
            simp only [Function.comp_apply]; omega)
          (fun i => by
            refine Fin.lastCases ?_ (fun i => ?_) i
            · rw [Fin.snoc_last]; exact kmono (Nat.lt_succ_self _)
            · rw [Fin.snoc_castSucc]
              exact lt_of_lt_of_le (ha i) (kmono.monotone (by omega)))
        rw [← h1, Formula.realize_relabel]
        apply iff_of_eq
        congr 1
        funext x
        rcases x with x | x
        · simp [g]
        · refine Fin.cases ?_ (fun x => ?_) x
          · simp [g, hq]
          · simp [g]
      rw [key s (s 0) hs rfl (hr 0)]
      have h2 := key (fun i => s 0 + i.val) (s 0)
        (fun x y h => Nat.add_lt_add_left h _) (by simp) (hr 0)
      rw [← h2]
      exact (steps m (n+1) φ r (s 0) a (hr 0) ha).symm
  refine ⟨k, hk0 ▸ fix, hk0 ▸ hκ', hks, kmono, ?_⟩
  intro m n φ r a s t hs ht hrs hrt ha
  rw [main n m φ r a s hs hrs ha, main n m φ r a t ht hrt ha]

noncomputable def D {n : ℕ} (ψ : Fin n → L.Formula (ℕ ⊕ Unit)) (θ : L.Formula (Fin n ⊕ Unit)) :
    L.Formula (ℕ ⊕ Unit) :=
  Formula.iExs (Fin n)
    ((Formula.iInf fun i => (ψ i).relabel (Sum.elim (fun v => Sum.inl (Sum.inl v)) fun _ => Sum.inr i)) ⊓
      θ.relabel (Sum.elim Sum.inr fun u => Sum.inl (Sum.inr u)))

lemma D_real {n : ℕ} (ψ : Fin n → L.Formula (ℕ ⊕ Unit)) (θ : L.Formula (Fin n ⊕ Unit))
    (v : ℕ → M) (x : Fin n → M)
    (h : ∀ i y, (ψ i).Realize (Sum.elim v fun _ => y) ↔ y = x i) (y : M) :
    (D ψ θ).Realize (Sum.elim v fun _ => y) ↔ θ.Realize (Sum.elim x fun _ => y) := by
  unfold D
  rw [Formula.realize_iExs]
  have : ∀ z : Fin n → M, Formula.Realize
      ((Formula.iInf fun i => (ψ i).relabel (Sum.elim (fun v => Sum.inl (Sum.inl v)) fun _ => Sum.inr i)) ⊓
      θ.relabel (Sum.elim Sum.inr fun u => Sum.inl (Sum.inr u)))
      (Sum.elim (Sum.elim v fun _ => y) z) ↔ z = x ∧ θ.Realize (Sum.elim z fun _ => y) := by
    intro z
    rw [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel, funext_iff]
    refine and_congr (forall_congr' fun i => ?_) (iff_of_eq ?_)
    · rw [Formula.realize_relabel, ← h]
      apply iff_of_eq
      congr 1
      funext a
      cases a <;> rfl
    · congr 1
      funext a
      cases a <;> rfl
  simp only [this]
  simp

lemma shift (k : ℕ → M) (hk : Indiscernible L k) (ψ : L.Formula ℕ) :
    ψ.Realize k ↔ ψ.Realize (k ∘ Nat.succ) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ a ∈ ψ.freeVarFinset, a < N :=
    ⟨ψ.freeVarFinset.sup id + 1, fun a ha => Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)⟩
  let f : ψ.freeVarFinset → Fin N := fun a => ⟨a.1, hN _ a.2⟩
  let φ : L.Formula (Fin N) := BoundedFormula.restrictFreeVar ψ f
  have h : ∀ (w : Fin N → M) (v : ℕ → M), (∀ a, w (f a) = v a.1) → (φ.Realize w ↔ ψ.Realize v) := by
    intro w v hw
    exact BoundedFormula.realize_restrictFreeVar v hw
  rw [← h (k ∘ Fin.val) k (fun _ => rfl), ← h (k ∘ fun i => i.val + 1) (k ∘ Nat.succ) (fun _ => rfl)]
  exact hk.2 N φ Fin.val (fun i => i.val + 1) (fun _ _ h => h) (fun _ _ h => Nat.succ_lt_succ h)

lemma hullEx [WellFoundedLT M] (hd : OrderDefinable L M) (k : ℕ → M) {n : ℕ} (x : Fin n → M)
    (hx : ∀ i, x i ∈ Hull L k) (θ : L.Formula (Fin n ⊕ Unit))
    (he : ∃ y, θ.Realize (Sum.elim x fun _ => y)) :
    ∃ y ∈ Hull L k, θ.Realize (Sum.elim x fun _ => y) := by
  obtain ⟨lt, hlt⟩ := hd
  choose ψ hψ using hx
  obtain ⟨y, hy, hmin⟩ := wellFounded_lt.has_min {y | θ.Realize (Sum.elim x fun _ => y)} he
  let θ' : L.Formula (Fin n ⊕ Unit) := θ ⊓ Formula.iAlls Unit
    ((θ.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i)) fun _ => Sum.inr ())).imp
      (lt.relabel ![Sum.inr (), Sum.inl (Sum.inr ())]).not)
  have h' : ∀ w, θ'.Realize (Sum.elim x fun _ => w) ↔
      θ.Realize (Sum.elim x fun _ => w) ∧ ∀ z, θ.Realize (Sum.elim x fun _ => z) → ¬ z < w := by
    intro w
    simp only [θ']
    rw [Formula.realize_inf, Formula.realize_iAlls]
    refine and_congr Iff.rfl ?_
    have : ∀ z : Unit → M, Formula.Realize
        ((θ.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i)) fun _ => Sum.inr ())).imp
          (lt.relabel ![Sum.inr (), Sum.inl (Sum.inr ())]).not)
        (Sum.elim (Sum.elim x fun _ => w) z) ↔
        (θ.Realize (Sum.elim x fun _ => z ()) → ¬ z () < w) := by
      intro z
      rw [Formula.realize_imp, Formula.realize_not, Formula.realize_relabel, Formula.realize_relabel,
        ← hlt]
      refine imp_congr (iff_of_eq ?_) (not_congr (iff_of_eq ?_))
      · congr 1
        funext a
        cases a <;> rfl
      · congr 1
        funext a
        fin_cases a <;> rfl
    simp only [this]
    exact ⟨fun h z => h (fun _ => z), fun h z => h (z ())⟩
  refine ⟨y, ⟨D ψ θ', fun w => ?_⟩, hy⟩
  rw [D_real ψ θ' k x hψ, h']
  constructor
  · rintro ⟨hw, hw'⟩
    exact le_antisymm (not_lt.1 (hw' y hy)) (not_lt.1 (hmin w hw))
  · rintro rfl
    exact ⟨hy, fun z hz => hmin z hz⟩

lemma part2 [WellFoundedLT M] (hd : OrderDefinable L M) (k : ℕ → M) (hk : Indiscernible L k) :
    ∃ S : L.ElementarySubstructure M, (S : Set M) = Hull L k ∧
        ∃ j : S ↪ₑ[L] S, ∀ (n : ℕ) (x : S), (x : M) = k n → (j x : M) = k (n + 1) := by
  let S0 : L.Substructure M :=
    { carrier := Hull L k
      fun_mem := by
        intro n f x hx
        let θ : L.Formula (Fin n ⊕ Unit) :=
          Term.equal (Term.var (Sum.inr ())) (Term.func f fun i => Term.var (Sum.inl i))
        have h : ∀ y, θ.Realize (Sum.elim x fun _ => y) ↔ y = Structure.funMap f x := by
          intro y
          simp [θ, Function.comp_def]
        obtain ⟨y, hy, hθ⟩ := hullEx hd k x hx θ ⟨_, (h _).2 rfl⟩
        exact (h y).1 hθ ▸ hy }
  let S : L.ElementarySubstructure M := S0.toElementarySubstructure (by
    intro n φ x a ha
    let θ : L.Formula (Fin n ⊕ Unit) :=
      BoundedFormula.toFormula φ |>.relabel
        (Sum.elim Empty.elim (Fin.lastCases (Sum.inr ()) Sum.inl))
    have h : ∀ y, θ.Realize (Sum.elim (fun i => (x i : M)) fun _ => y) ↔
        φ.Realize default (Fin.snoc (fun i => (x i : M)) y) := by
      intro y
      simp only [θ, Formula.realize_relabel, BoundedFormula.realize_toFormula]
      apply iff_of_eq
      congr 1
      · exact Subsingleton.elim _ _
      · funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    obtain ⟨y, hy, hθ⟩ := hullEx hd k (fun i => (x i : M)) (fun i => (x i).2) θ ⟨a, (h a).2 ha⟩
    exact ⟨⟨y, hy⟩, (h y).1 hθ⟩)
  refine ⟨S, rfl, ?_⟩
  have mem : ∀ x : S, (x : M) ∈ Hull L k := fun x => x.2
  choose ψ hψ using mem
  have img : ∀ x : S, ∃ y ∈ Hull L k, ∀ z, (ψ x).Realize (Sum.elim (k ∘ Nat.succ) fun _ => z) ↔ z = y := by
    intro x
    let U : L.Formula ℕ :=
      Formula.iExs Unit (ψ x) ⊓ Formula.iAlls (Fin 2)
        (((ψ x).relabel (Sum.elim Sum.inl fun _ => Sum.inr 0)).imp
          (((ψ x).relabel (Sum.elim Sum.inl fun _ => Sum.inr 1)).imp
            (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))))
    have hU : ∀ v : ℕ → M, U.Realize v ↔ (∃ y, (ψ x).Realize (Sum.elim v fun _ => y)) ∧
        ∀ y z, (ψ x).Realize (Sum.elim v fun _ => y) → (ψ x).Realize (Sum.elim v fun _ => z) → y = z := by
      intro v
      simp only [U]
      rw [Formula.realize_inf, Formula.realize_iExs, Formula.realize_iAlls]
      refine and_congr ⟨fun ⟨u, hu⟩ => ⟨u (), hu⟩, fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩⟩ ?_
      have : ∀ w : Fin 2 → M, Formula.Realize
          (((ψ x).relabel (Sum.elim Sum.inl fun _ => Sum.inr 0)).imp
          (((ψ x).relabel (Sum.elim Sum.inl fun _ => Sum.inr 1)).imp
            (Term.equal (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr 1))))) (Sum.elim v w) ↔
          ((ψ x).Realize (Sum.elim v fun _ => w 0) → (ψ x).Realize (Sum.elim v fun _ => w 1) → w 0 = w 1) := by
        intro w
        rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_relabel, Formula.realize_relabel,
          Formula.realize_equal]
        refine imp_congr (iff_of_eq ?_) (imp_congr (iff_of_eq ?_) Iff.rfl)
        all_goals
          congr 1
          funext a
          cases a <;> rfl
      simp only [this]
      exact ⟨fun h y z => h ![y, z], fun h w => h (w 0) (w 1)⟩
    have h0 : U.Realize k := (hU k).2 ⟨⟨_, (hψ x _).2 rfl⟩,
      fun y z a b => ((hψ x y).1 a).trans ((hψ x z).1 b).symm⟩
    obtain ⟨⟨y, hy⟩, hu⟩ := (hU _).1 ((shift k hk U).1 h0)
    have hz : ∀ z, (ψ x).Realize (Sum.elim (k ∘ Nat.succ) fun _ => z) ↔ z = y :=
      fun z => ⟨fun h => hu z y h hy, fun h => h ▸ hy⟩
    refine ⟨y, ?_, hz⟩
    let χ : L.Formula (ℕ ⊕ Unit) := (ψ x).relabel (Sum.map Nat.succ id)
    refine ⟨χ, fun z => ?_⟩
    have e : χ.Realize (Sum.elim k fun _ => z) ↔ (ψ x).Realize (Sum.elim (k ∘ Nat.succ) fun _ => z) := by
      simp only [χ, Formula.realize_relabel]
      apply iff_of_eq
      congr 1
      funext a
      cases a <;> rfl
    rw [e, hz]
  choose f hfm hf using img
  let g : S → S := fun x => ⟨f x, hfm x⟩
  have pres : ∀ (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → S),
      φ.Realize (g ∘ x) ↔ φ.Realize x := by
    intro n φ x
    rw [← S.subtype.map_formula φ x, ← S.subtype.map_formula φ (g ∘ x)]
    let θ : L.Formula (Fin n ⊕ Unit) := φ.relabel Sum.inl
    let Θ : L.Formula ℕ := (D (fun i => ψ (x i)) θ).relabel (Sum.elim id fun _ => 0)
    have hΘ : ∀ (v : ℕ → M) (y : Fin n → M),
        (∀ i z, (ψ (x i)).Realize (Sum.elim v fun _ => z) ↔ z = y i) → (Θ.Realize v ↔ φ.Realize y) := by
      intro v y h
      have e : Θ.Realize v ↔ (D (fun i => ψ (x i)) θ).Realize (Sum.elim v fun _ => v 0) := by
        simp only [Θ, Formula.realize_relabel]
        apply iff_of_eq
        congr 1
        funext a
        cases a <;> rfl
      rw [e, D_real _ θ v y h]
      simp only [θ, Formula.realize_relabel, Sum.elim_comp_inl]
    have a := hΘ k (S.subtype ∘ x) (fun i z => hψ (x i) z)
    have b := hΘ (k ∘ Nat.succ) (S.subtype ∘ (g ∘ x)) (fun i z => hf (x i) z)
    rw [← a, ← b]
    exact (shift k hk Θ).symm
  refine ⟨⟨g, fun n φ x => pres n φ x⟩, ?_⟩
  intro n x hx
  show f x = k (n+1)
  let V : L.Formula ℕ := Formula.iAlls Unit
    ((ψ x).iff (Term.equal (Term.var (Sum.inr ())) (Term.var (Sum.inl n))))
  have hV : ∀ v : ℕ → M, V.Realize v ↔
      ∀ y, ((ψ x).Realize (Sum.elim v fun _ => y) ↔ y = v n) := by
    intro v
    simp only [V]
    rw [Formula.realize_iAlls]
    constructor
    · intro h y
      have := h fun _ => y
      rwa [Formula.realize_iff, Formula.realize_equal] at this
    · intro h w
      rw [Formula.realize_iff, Formula.realize_equal]
      exact h (w ())
  have h0 : V.Realize k := (hV k).2 (fun y => by rw [← hx]; exact hψ x y)
  have h1 := (hV _).1 ((shift k hk V).1 h0) (f x)
  exact h1.1 ((hf x _).2 rfl)

end OMA_H_S

open FirstOrder FirstOrder.Language OMA.S_mo_319231 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_319231.main := by
  intro L M _ _ _ hd
  have sub : ∀ (S : L.ElementarySubstructure M) (j : S ↪ₑ[L] S), (∃ x, j x ≠ x) →
      ∃ k : ℕ → M, GoodIndiscernible L k := by
    intro S j hj
    obtain ⟨lt, hlt⟩ := hd
    have hltS : ∀ a b : S, lt.Realize ![a, b] ↔ a < b := by
      intro a b
      rw [← S.subtype.map_formula lt (![a, b])]
      have e : (S.subtype ∘ ![a, b]) = ![(a : M), (b : M)] := by
        funext x; fin_cases x <;> rfl
      rw [e, hlt]
      rfl
    obtain ⟨k, -, -, -, hk⟩ := part1 (L := L) (M := S) ⟨lt, hltS⟩ j hj
    refine ⟨fun n => (k n : M), fun a b h => hk.1 h, ?_⟩
    intro m n φ r a s t hs ht hrs hrt ha
    have h0 : (G lt φ).Realize (Sum.elim (fun _ => k r) (Sum.elim (k ∘ s) (k ∘ t))) := by
      rw [G_real lt hltS]
      intro b hb
      exact hk.2 m n φ r b s t hs ht hrs hrt hb
    have h1 := (S.subtype.map_formula (G lt φ) _).2 h0
    have e : (S.subtype ∘ Sum.elim (fun _ : Fin 1 => k r) (Sum.elim (k ∘ s) (k ∘ t)))
        = Sum.elim (fun _ => (k r : M)) (Sum.elim ((fun n => (k n : M)) ∘ s) ((fun n => (k n : M)) ∘ t)) := by
      funext x
      rcases x with x | x | x <;> rfl
    rw [e, G_real lt hlt] at h1
    exact h1 a ha
  have gi : ∀ k : ℕ → M, GoodIndiscernible L k → Indiscernible L k := by
    intro k hk
    refine ⟨hk.1, fun n φ s t hs ht => ?_⟩
    have := hk.2 0 n (φ.relabel Sum.inr) 0 Fin.elim0 s t hs ht (fun _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _) (fun i => i.elim0)
    simpa only [Formula.realize_relabel, Sum.elim_comp_inr] using this
  have ne : ∀ k : ℕ → M, Indiscernible L k →
      ∃ (S : L.ElementarySubstructure M) (j : S ↪ₑ[L] S), ∃ x, j x ≠ x := by
    intro k hk
    obtain ⟨S, hS, j, hj⟩ := part2 hd k hk
    have m : k 0 ∈ (S : Set M) := by
      rw [hS]
      refine ⟨Term.equal (Term.var (Sum.inr ())) (Term.var (Sum.inl 0)), fun y => ?_⟩
      simp
    refine ⟨S, j, ⟨k 0, m⟩, fun h => ?_⟩
    have := hj 0 ⟨k 0, m⟩ rfl
    rw [h] at this
    exact (hk.1 Nat.zero_lt_one).ne this
  refine ⟨fun j hj => part1 hd j hj, fun k hk => part2 hd k hk, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨S, j, hj⟩
    obtain ⟨k, hk⟩ := sub S j hj
    exact ⟨k, gi k hk⟩
  · rintro ⟨k, hk⟩
    exact ne k hk
  · rintro ⟨k, hk⟩
    obtain ⟨S, j, hj⟩ := ne k hk
    exact sub S j hj
  · rintro ⟨k, hk⟩
    exact ⟨k, gi k hk⟩
