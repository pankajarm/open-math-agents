import OMAStatements.S_mo_60456
import Mathlib

namespace OMA_H_S
open OMA.S_mo_60456
variable {NT T : Type} [Fintype NT]

lemma ins_long (G : CNF_SCFG NT T) (A : NT) (w : List T) (h : 2 ≤ w.length) :
    insideProb G A w = ∑ k ∈ Finset.Ico 1 w.length, ∑ B : NT, ∑ C : NT,
      G.binProb A B C * insideProb G B (w.take k) * insideProb G C (w.drop k) := by
  match w, h with
  | a :: b :: l, _ =>
    rw [insideProb]
    exact Finset.sum_attach (Finset.Ico 1 (a::b::l).length) (fun k => ∑ B : NT, ∑ C : NT,
      G.binProb A B C * insideProb G B ((a::b::l).take k) * insideProb G C ((a::b::l).drop k))

lemma ins_nonneg (G : CNF_SCFG NT T) : ∀ (n : ℕ) (A : NT) (w : List T), w.length = n → 0 ≤ insideProb G A w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A w hw
    match w, hw with
    | [], _ => simp [insideProb]
    | [a], _ => simp [insideProb, G.lex_nonneg]
    | a :: b :: l, hw =>
      rw [ins_long G A _ (by simp)]
      refine Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun C _ => ?_
      rw [Finset.mem_Ico] at hk
      refine mul_nonneg (mul_nonneg (G.bin_nonneg _ _ _) ?_) ?_
      · exact ih _ (by rw [← hw, List.length_take]; omega) B _ rfl
      · exact ih _ (by rw [← hw, List.length_drop]; omega) C _ rfl

lemma ylen (t : ParseTree NT T) : 1 ≤ t.yield.length := by
  induction t with
  | leaf => simp [ParseTree.yield]
  | node A l r hl hr => simp [ParseTree.yield]; omega

variable [DecidableEq NT] [DecidableEq T]

lemma mem_long (A : NT) (w : List T) (h : 2 ≤ w.length) (t : ParseTree NT T) :
    t ∈ allParseTrees A w ↔ ∃ k ∈ Finset.Ico 1 w.length, ∃ p : NT × NT,
      ∃ l ∈ allParseTrees p.1 (w.take k), ∃ r ∈ allParseTrees p.2 (w.drop k), ParseTree.node A l r = t := by
  match w, h with
  | a :: b :: l, _ =>
    rw [allParseTrees]
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_univ, Subtype.exists, exists_prop]

lemma mem_all : ∀ (n : ℕ) (A : NT) (w : List T), w.length = n → ∀ t : ParseTree NT T,
    t ∈ allParseTrees A w ↔ t.root = A ∧ t.yield = w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A w hw t
    match w, hw with
    | [], _ =>
      have := ylen t
      constructor
      · simp [allParseTrees]
      · rintro ⟨_, h⟩; rw [h] at this; simp at this
    | [a], _ =>
      rw [allParseTrees, Finset.mem_singleton]
      constructor
      · rintro rfl; simp [ParseTree.root, ParseTree.yield]
      · rintro ⟨h1, h2⟩
        cases t with
        | leaf B b => simp [ParseTree.root, ParseTree.yield] at h1 h2; rw [h1, h2]
        | node B l r =>
          have := ylen l
          have := ylen r
          have := congrArg List.length h2
          simp [ParseTree.yield] at this; omega
    | a :: b :: l, hw =>
      rw [mem_long A _ (by simp)]
      generalize hv : a :: b :: l = v at hw
      have hv2 : 2 ≤ v.length := by rw [← hv]; simp
      have key : ∀ k ∈ Finset.Ico 1 v.length, (v.take k).length < n ∧ (v.drop k).length < n := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [List.length_take, List.length_drop]; omega
      constructor
      · rintro ⟨k, hk, p, x, hx, y, hy, rfl⟩
        rw [ih _ (key k hk).1 _ _ rfl] at hx
        rw [ih _ (key k hk).2 _ _ rfl] at hy
        simp [ParseTree.root, ParseTree.yield, hx.2, hy.2]
      · rintro ⟨h1, h2⟩
        cases t with
        | leaf B c =>
          have := congrArg List.length h2
          simp [ParseTree.yield] at this; omega
        | node B x y =>
          simp only [ParseTree.root] at h1
          simp only [ParseTree.yield] at h2
          have hx := ylen x
          have hy := ylen y
          have hk : x.yield.length ∈ Finset.Ico 1 v.length := by
            rw [Finset.mem_Ico, ← h2, List.length_append]; omega
          refine ⟨_, hk, (x.root, y.root), x, ?_, y, ?_, by rw [h1]⟩
          · rw [ih _ (key _ hk).1 _ _ rfl]; exact ⟨rfl, by rw [← h2]; simp⟩
          · rw [ih _ (key _ hk).2 _ _ rfl]; exact ⟨rfl, by rw [← h2]; simp⟩

lemma mem_all' (A : NT) (w : List T) (t : ParseTree NT T) :
    t ∈ allParseTrees A w ↔ t.root = A ∧ t.yield = w := mem_all _ A w rfl t

lemma sum_all (G : CNF_SCFG NT T) : ∀ (n : ℕ) (A : NT) (w : List T), w.length = n →
    insideProb G A w = ∑ t ∈ allParseTrees A w, treeProb G t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A w hw
    match w, hw with
    | [], _ => simp [insideProb, allParseTrees]
    | [a], _ => simp [insideProb, allParseTrees, treeProb]
    | a :: b :: l, hw =>
      generalize hv : a :: b :: l = v at hw
      have hv2 : 2 ≤ v.length := by rw [← hv]; simp
      have e : allParseTrees A v = (Finset.Ico 1 v.length).biUnion fun k =>
          (Finset.univ : Finset (NT × NT)).biUnion fun p =>
            (allParseTrees p.1 (v.take k)).biUnion fun l =>
              (allParseTrees p.2 (v.drop k)).image fun r => ParseTree.node A l r := by
        ext t
        rw [mem_long A v hv2]
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      rw [e, ins_long G A v hv2, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [Finset.sum_biUnion, Fintype.sum_prod_type]
        · refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_biUnion]
          · rw [ih _ (by rw [← hw, List.length_take]; omega) B _ rfl,
              ih _ (by rw [← hw, List.length_drop]; omega) C _ rfl, mul_assoc, Finset.sum_mul_sum,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.sum_image (by intro y _ z _ h; injection h), Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [mem_all'] at hx hy
            simp only [treeProb, hx.1, hy.1, mul_assoc]
          · intro x _ y _ hxy
            rw [Function.onFun, Finset.disjoint_left]
            intro t h1 h2
            rw [Finset.mem_image] at h1 h2
            obtain ⟨r, _, rfl⟩ := h1
            obtain ⟨s, _, h⟩ := h2
            injection h with _ h _
            exact hxy h.symm
        · intro p _ q _ hpq
          rw [Function.onFun, Finset.disjoint_left]
          intro t h1 h2
          simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
          obtain ⟨x, hx, y, hy, rfl⟩ := h1
          obtain ⟨x', hx', y', hy', h⟩ := h2
          injection h with _ h3 h4
          subst h3 h4
          rw [mem_all'] at hx hy hx' hy'
          exact hpq (Prod.ext (hx.1.symm.trans hx'.1) (hy.1.symm.trans hy'.1))
      · intro i hi j hj hij
        rw [Function.onFun, Finset.disjoint_left]
        intro t h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        obtain ⟨p, _, x, hx, y, _, rfl⟩ := h1
        obtain ⟨p', _, x', hx', y', _, h⟩ := h2
        injection h with _ h3 _
        subst h3
        rw [mem_all'] at hx hx'
        have := congrArg List.length (hx.2.symm.trans hx'.2)
        rw [Finset.coe_Ico, Set.mem_Ico] at hi hj
        rw [List.length_take, List.length_take] at this
        omega

lemma vit_long (G : CNF_SCFG NT T) (A : NT) (w : List T) (h : 2 ≤ w.length) :
    viterbiProb G A w = finsetMax0 (Finset.Ico 1 w.length).attach (fun k =>
      finsetMax0 (Finset.univ : Finset (NT × NT)) fun p =>
        G.binProb A p.1 p.2 * viterbiProb G p.1 (w.take k.1) * viterbiProb G p.2 (w.drop k.1)) := by
  match w, h with
  | a :: b :: l, _ => rw [viterbiProb]

lemma vit_nonneg (G : CNF_SCFG NT T) (A : NT) (w : List T) : 0 ≤ viterbiProb G A w := by
  match w with
  | [] => simp [viterbiProb]
  | [a] => simp [viterbiProb, G.lex_nonneg]
  | a :: b :: l =>
    rw [vit_long G A _ (by simp), finsetMax0, Finset.le_fold_max]
    exact Or.inl le_rfl

lemma opt (G : CNF_SCFG NT T) (t : ParseTree NT T) :
    0 ≤ treeProb G t ∧ treeProb G t ≤ viterbiProb G t.root t.yield := by
  induction t with
  | leaf A a => simp [treeProb, ParseTree.root, ParseTree.yield, viterbiProb, G.lex_nonneg]
  | node A l r hl hr =>
    have h1 := ylen l
    have h2 := ylen r
    refine ⟨mul_nonneg (mul_nonneg (G.bin_nonneg _ _ _) hl.1) hr.1, ?_⟩
    simp only [ParseTree.root, ParseTree.yield, treeProb]
    rw [vit_long G A _ (by rw [List.length_append]; omega), finsetMax0, Finset.le_fold_max]
    have hk : l.yield.length ∈ Finset.Ico 1 (l.yield ++ r.yield).length := by
      rw [Finset.mem_Ico, List.length_append]; omega
    refine Or.inr ⟨⟨_, hk⟩, Finset.mem_attach _ _, ?_⟩
    rw [finsetMax0, Finset.le_fold_max]
    refine Or.inr ⟨(l.root, r.root), Finset.mem_univ _, ?_⟩
    simp only [List.take_left, List.drop_left]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl.2 (G.bin_nonneg _ _ _)) hr.2 hr.1
      (mul_nonneg (G.bin_nonneg _ _ _) (vit_nonneg _ _ _))

lemma exists_tree [Nonempty NT] : ∀ (w : List T) (A : NT), w ≠ [] → ∃ t : ParseTree NT T, t.root = A ∧ t.yield = w := by
  intro w
  induction w with
  | nil => intro A h; exact absurd rfl h
  | cons a l ih =>
    intro A _
    cases l with
    | nil => exact ⟨.leaf A a, rfl, rfl⟩
    | cons b m =>
      obtain ⟨t, _, ht⟩ := ih A (by simp)
      exact ⟨.node A (.leaf A a) t, rfl, by simp [ParseTree.yield, ht]⟩

lemma attain [Nonempty NT] (G : CNF_SCFG NT T) : ∀ (n : ℕ) (A : NT) (w : List T), w.length = n → w ≠ [] →
    ∃ t : ParseTree NT T, t.root = A ∧ t.yield = w ∧ treeProb G t = viterbiProb G A w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A w hw hne
    match w, hw, hne with
    | [a], _, _ => exact ⟨.leaf A a, rfl, rfl, by simp [treeProb, viterbiProb]⟩
    | a :: b :: l, hw, _ =>
      generalize hv : a :: b :: l = v at hw
      have hv2 : 2 ≤ v.length := by rw [← hv]; simp
      by_cases h0 : viterbiProb G A v ≤ 0
      · obtain ⟨t, h1, h2⟩ := exists_tree v A (by rw [← hv]; simp)
        have := opt G t
        rw [h1, h2] at this
        exact ⟨t, h1, h2, le_antisymm this.2 (h0.trans this.1)⟩
      · have h := le_of_eq (vit_long G A v hv2)
        rw [finsetMax0, Finset.le_fold_max] at h
        rcases h with h | ⟨⟨k, hk⟩, _, h⟩
        · exact absurd h h0
        rw [finsetMax0, Finset.le_fold_max] at h
        rcases h with h | ⟨p, _, h⟩
        · exact absurd h h0
        rw [Finset.mem_Ico] at hk
        obtain ⟨x, x1, x2, x3⟩ := ih _ (by rw [← hw, List.length_take]; omega) p.1 (v.take k) rfl
          (by apply List.ne_nil_of_length_pos; rw [List.length_take]; omega)
        obtain ⟨y, y1, y2, y3⟩ := ih _ (by rw [← hw, List.length_drop]; omega) p.2 (v.drop k) rfl
          (by apply List.ne_nil_of_length_pos; rw [List.length_drop]; omega)
        have e1 : (ParseTree.node A x y).yield = v := by
          simp [ParseTree.yield, x2, y2]
        refine ⟨.node A x y, rfl, e1, le_antisymm ?_ ?_⟩
        · have := (opt G (.node A x y)).2
          rw [e1] at this
          exact this
        · simp only [treeProb, x1, y1, x3, y3]
          exact h

lemma vit_le (G : CNF_SCFG NT T) : ∀ (n : ℕ) (A : NT) (w : List T), w.length = n → viterbiProb G A w ≤ insideProb G A w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A w hw
    match w, hw with
    | [], _ => simp [viterbiProb, insideProb]
    | [a], _ => simp [viterbiProb, insideProb]
    | a :: b :: l, hw =>
      generalize hv : a :: b :: l = v at hw
      have hv2 : 2 ≤ v.length := by rw [← hv]; simp
      have nn : ∀ k (B C : NT), 0 ≤ G.binProb A B C * insideProb G B (v.take k) * insideProb G C (v.drop k) :=
        fun k B C => mul_nonneg (mul_nonneg (G.bin_nonneg _ _ _) (ins_nonneg G _ _ _ rfl)) (ins_nonneg G _ _ _ rfl)
      rw [vit_long G A v hv2, finsetMax0, Finset.fold_max_le]
      refine ⟨ins_nonneg G _ _ _ rfl, ?_⟩
      rintro ⟨k, hk⟩ _
      rw [finsetMax0, Finset.fold_max_le]
      refine ⟨ins_nonneg G _ _ _ rfl, fun p _ => ?_⟩
      dsimp only
      rw [ins_long G A v hv2]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun B _ =>
        Finset.sum_nonneg fun C _ => nn j B C) hk)
      refine le_trans ?_ (Finset.single_le_sum (fun B _ => Finset.sum_nonneg fun C _ => nn k B C) (Finset.mem_univ p.1))
      refine le_trans ?_ (Finset.single_le_sum (fun C _ => nn k p.1 C) (Finset.mem_univ p.2))
      rw [Finset.mem_Ico] at hk
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (G.bin_nonneg _ _ _)) ?_ (vit_nonneg _ _ _)
        (mul_nonneg (G.bin_nonneg _ _ _) (ins_nonneg G _ _ _ rfl))
      · exact ih _ (by rw [← hw, List.length_take]; omega) _ _ rfl
      · exact ih _ (by rw [← hw, List.length_drop]; omega) _ _ rfl

variable [Fintype T]

lemma split (G : CNF_SCFG NT T) (B C : NT) (n k : ℕ) (h : k ≤ n) :
    ∑ w : Fin n → T, insideProb G B ((List.ofFn w).take k) * insideProb G C ((List.ofFn w).drop k)
      = lengthMass G B k * lengthMass G C (n-k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, lengthMass, lengthMass, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv k m) _ _ fun x => ?_
  simp [Fin.appendEquiv, List.ofFn_fin_append]

lemma lm_long (G : CNF_SCFG NT T) (A : NT) (n : ℕ) (h : 2 ≤ n) :
    lengthMass G A n = ∑ B : NT, ∑ C : NT, G.binProb A B C *
      ∑ k ∈ Finset.Ico 1 n, lengthMass G B k * lengthMass G C (n-k) := by
  have e : ∀ w : Fin n → T, insideProb G A (List.ofFn w) = ∑ B : NT, ∑ C : NT, ∑ k ∈ Finset.Ico 1 n,
      G.binProb A B C * (insideProb G B ((List.ofFn w).take k) * insideProb G C ((List.ofFn w).drop k)) := by
    intro w
    rw [ins_long G A _ (by simpa using h), List.length_ofFn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [lengthMass]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  rw [← Finset.mul_sum, split G B C n k (by omega)]

lemma lm_nonneg (G : CNF_SCFG NT T) (A : NT) (n : ℕ) : 0 ≤ lengthMass G A n :=
  Finset.sum_nonneg fun _ _ => ins_nonneg G _ _ _ rfl

lemma conv (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 (N+1), ∑ k ∈ Finset.Ico 1 n, f k * g (n-k)
      ≤ (∑ k ∈ Finset.Icc 1 N, f k) * ∑ k ∈ Finset.Icc 1 N, g k := by
  rw [Finset.sum_mul_sum, Finset.sum_sigma', Finset.sum_sigma']
  have inj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (⟨x.2, x.1 - x.2⟩ : (_ : ℕ) × ℕ))
      ((Finset.Icc 1 (N+1)).sigma fun n => Finset.Ico 1 n) := by
    rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Icc, Finset.coe_Ico, Set.mem_Icc, Set.mem_Ico] at h1 h2
    simp only [Sigma.mk.injEq, heq_eq_eq] at h ⊢
    omega
  refine le_of_eq_of_le (Finset.sum_image (f := fun y : (_ : ℕ) × ℕ => f y.1 * g y.2) inj).symm ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun c _ _ => mul_nonneg (hf _) (hg _))
  intro y hy
  rw [Finset.mem_image] at hy
  obtain ⟨⟨a, b⟩, h, rfl⟩ := hy
  simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at h ⊢
  omega

lemma mass_le (G : CNF_SCFG NT T) (hG : IsSubstochastic G) : ∀ (N : ℕ) (A : NT), totalMassUpTo G A N ≤ 1 := by
  intro N
  induction N with
  | zero => intro A; simp [totalMassUpTo]
  | succ N ih =>
    intro A
    have l1 : lengthMass G A 1 = ∑ a : T, G.lexProb A a := by
      rw [lengthMass]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) T) _ _ fun x => ?_
      simp [List.ofFn_succ, insideProb]
    have e : totalMassUpTo G A (N+1) = lengthMass G A 1 + ∑ B : NT, ∑ C : NT, G.binProb A B C *
        ∑ n ∈ Finset.Icc 1 (N+1), ∑ k ∈ Finset.Ico 1 n, lengthMass G B k * lengthMass G C (n-k) := by
      have s : Finset.Icc 1 (N+1) = insert 1 (Finset.Icc 2 (N+1)) := by
        ext x; simp; omega
      have h1 : (1:ℕ) ∉ Finset.Icc 2 (N+1) := by simp
      rw [totalMassUpTo, s, Finset.sum_insert h1]
      congr 1
      rw [Finset.sum_congr rfl (fun n hn => lm_long G A n (Finset.mem_Icc.mp hn).1), Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.sum_insert h1, Finset.Ico_self, Finset.sum_empty, zero_add, Finset.mul_sum]
    rw [e, l1]
    refine le_trans ?_ (hG A)
    gcongr with B _ C _
    refine mul_le_of_le_one_right (G.bin_nonneg _ _ _) ?_
    refine (conv _ _ (lm_nonneg G B) (lm_nonneg G C) N).trans ?_
    exact mul_le_one₀ (ih B) (Finset.sum_nonneg fun _ _ => lm_nonneg _ _ _) (ih C)

end OMA_H_S

open OMA.S_mo_60456 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_60456.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro NT T _ _ _ G A w hw
    refine ⟨vit_nonneg G A w, ins_nonneg G _ A w rfl, ?_, fun _ => attain G _ A w rfl hw, vit_le G _ A w rfl⟩
    intro t h1 h2
    have := (opt G t).2
    rwa [h1, h2] at this
  · intro NT T _ _ _ G A w
    exact ⟨mem_all' A w, sum_all G _ A w rfl⟩
  · intro NT T _ _ _ G hG
    classical
    have nn : ∀ (A : NT) (N : ℕ), 0 ≤ totalMassUpTo G A N := fun A N =>
      Finset.sum_nonneg fun _ _ => lm_nonneg _ _ _
    refine ⟨fun A N => ⟨nn A N, mass_le G hG N A⟩, ?_, ?_⟩
    · intro A w
      by_cases hw : w = []
      · subst hw; simp [insideProb]
      have h1 : insideProb G A w ≤ lengthMass G A w.length := by
        have := Finset.single_le_sum (f := fun v : Fin w.length → T => insideProb G A (List.ofFn v))
          (fun _ _ => ins_nonneg G _ _ _ rfl) (Finset.mem_univ w.get)
        simpa [lengthMass] using this
      have h2 : lengthMass G A w.length ≤ totalMassUpTo G A w.length := by
        refine Finset.single_le_sum (f := fun n => lengthMass G A n) (fun _ _ => lm_nonneg _ _ _) ?_
        have := List.length_pos_of_ne_nil hw
        rw [Finset.mem_Icc]; omega
      exact h1.trans (h2.trans (mass_le G hG _ A))
    · intro A p a N
      refine ⟨?_, ?_, ?_⟩
      · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
        split_ifs
        exacts [ins_nonneg G _ _ _ rfl, le_rfl]
      · refine le_trans ?_ (mass_le G hG N A)
        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
        split_ifs
        exacts [le_rfl, ins_nonneg G _ _ _ rfl]
      · refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ((List.prefix_append p [a]).trans h1) h2
        · exact ins_nonneg G _ _ _ rfl
        · exact le_rfl
  · intro ι _ c q hc hN hq hq1 hpos
    set N := ∑ j, c j with hNd
    have key : ∀ i, c i * Real.log (q i) - c i * Real.log (c i / N) ≤ q i * N - c i := by
      intro i
      rcases (hc i).eq_or_lt with h | h
      · rw [← h]; simp; exact mul_nonneg (hq i) hN.le
      have hp : 0 < c i / N := div_pos h hN
      have := Real.log_le_sub_one_of_pos (div_pos (hpos i h) hp)
      rw [Real.log_div (hpos i h).ne' hp.ne'] at this
      have := mul_le_mul_of_nonneg_left this h.le
      have e : c i * (q i / (c i / N) - 1) = q i * N - c i := by
        have := h.ne'
        have := hN.ne'
        field_simp
      rw [e, mul_sub] at this
      exact this
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hNd] at this
    have := mul_le_mul_of_nonneg_right hq1 hN.le
    linarith
