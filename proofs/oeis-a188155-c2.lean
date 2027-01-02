import OMAStatements.S_oeis_a188155_c2
import Mathlib

-- Parent proof credit: the lemma T copied here is from the parent proof now on the upstream default
-- branch (proofs/oeis-a188155.lean), in the form filed by @dreadloop in PR 292490, which edits the
-- version of @oneski in PR 219173; the parent statement is by @KoaOkano (PR 21306).

namespace OMA.P_oeis_a188155_c2
open Finset

abbrev Pt := ℤ × ℤ
def dirs : List Pt := [(1,0),(-1,0),(0,1),(0,-1)]

def ext1D (ds : List Pt) : List Pt → List (List Pt)
  | [] => []
  | h :: t => ((ds.map fun d => h + d).filter fun a => decide (a ∉ h :: t)).map fun a => a :: h :: t

def ext1 (l : List Pt) : List (List Pt) := ext1D dirs l

def nb {m : ℕ} (f : Fin (m+1) → Pt) : List Pt :=
  (dirs.map fun d => f 0 + d).filter fun a => decide (a ∉ List.ofFn f)

lemma ext1_ofFn {m : ℕ} (f : Fin (m+1) → Pt) :
    ext1 (List.ofFn f) = (nb f).map fun a => a :: List.ofFn f := by
  rw [List.ofFn_succ]
  simp only [ext1, ext1D, nb, List.ofFn_succ]

lemma ofFn_cons {m : ℕ} (a : Pt) (f : Fin (m+1) → Pt) :
    List.ofFn (Fin.cons a f : Fin (m+2) → Pt) = a :: List.ofFn f := by
  rw [List.ofFn_succ]; simp

lemma nb_nodup {m : ℕ} (f : Fin (m+1) → Pt) : (nb f).Nodup := by
  unfold nb
  apply List.Nodup.filter
  apply List.Nodup.map (add_right_injective (f 0))
  decide

noncomputable def S : (m : ℕ) → Finset (Fin (m+1) → Pt)
  | 0 => {fun _ => 0}
  | m+1 => (S m).biUnion fun f => ((nb f).toFinset).image fun a => (Fin.cons a f : Fin (m+2) → Pt)

lemma sum_S {m : ℕ} (F : (Fin (m+2) → Pt) → ℤ) :
    ∑ f ∈ S (m+1), F f = ∑ f ∈ S m, ((nb f).map fun a => F (Fin.cons a f)).sum := by
  rw [S, sum_biUnion]
  · refine sum_congr rfl fun f _ => ?_
    rw [sum_image, List.sum_toFinset _ (nb_nodup f)]
    intro a _ b _ h
    exact (Fin.cons_inj.1 h).1
  · intro f _ g _ hfg
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [mem_image] at hw hw'
    obtain ⟨a, _, rfl⟩ := hw
    obtain ⟨b, _, hb⟩ := hw'
    exact hfg (Fin.cons_inj.1 hb).2.symm

def Rl (V : List Pt → ℤ) : ℕ → List Pt → ℤ
  | 0, l => V l
  | j+1, l => ((ext1 l).map (Rl V j)).sum

lemma sum_S_Rl (V : List Pt → ℤ) : ∀ j i : ℕ,
    ∑ f ∈ S j, Rl V i (List.ofFn f) = Rl V (i + j) [(0,0)]
  | 0, i => by simp [S, Rl]; rfl
  | j+1, i => by
    rw [sum_S]
    have : ∀ f : Fin (j+1) → Pt,
        ((nb f).map fun a => Rl V i (List.ofFn (Fin.cons a f : Fin (j+2) → Pt))).sum =
          Rl V (i+1) (List.ofFn f) := by
      intro f
      rw [Rl, ext1_ofFn, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      simp [ofFn_cons]
    simp only [this]
    rw [sum_S_Rl V j (i+1)]
    congr 1
    omega


lemma mem_S : ∀ (m : ℕ) (f : Fin (m+1) → Pt), f ∈ S m ↔
    f (Fin.last m) = 0 ∧ Function.Injective f ∧ ∀ k : Fin m, ∃ d ∈ dirs, f k.castSucc = f k.succ + d
  | 0, f => by
    simp only [S, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, fun a b _ => Fin.ext (by omega), fun k => k.elim0⟩
    · rintro ⟨h, -, -⟩
      funext k
      rw [show k = Fin.last 0 from Fin.ext (by omega), h]
  | m+1, f => by
    obtain ⟨a, g, rfl⟩ : ∃ a g, f = (Fin.cons a g : Fin (m+2) → Pt) :=
      ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
    have hS : (Fin.cons a g : Fin (m+2) → Pt) ∈ S (m+1) ↔ g ∈ S m ∧ a ∈ nb g := by
      simp only [S, mem_biUnion, mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨g', hg', a', ha', h⟩
        obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 h
        exact ⟨hg', ha'⟩
      · rintro ⟨hg, ha⟩
        exact ⟨g, hg, a, ha, rfl⟩
    rw [hS, mem_S m g, Fin.cons_injective_iff, Fin.forall_fin_succ]
    simp only [nb, List.mem_filter, List.mem_map, List.mem_ofFn, decide_eq_true_eq]
    have hl : (Fin.cons a g : Fin (m+2) → Pt) (Fin.last (m+1)) = g (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [hl]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
      ← Fin.succ_castSucc, Fin.cons_succ]
    constructor
    · rintro ⟨⟨h0, hinj, hch⟩, ⟨d, hd, rfl⟩, hnot⟩
      exact ⟨h0, ⟨hnot, hinj⟩, ⟨d, hd, rfl⟩, hch⟩
    · rintro ⟨h0, ⟨hnot, hinj⟩, ⟨d, hd, had⟩, hch⟩
      exact ⟨⟨h0, hinj, hch⟩, ⟨d, hd, had.symm⟩, hnot⟩


lemma step_iff (p q : Pt) : |q.1 - p.1| + |q.2 - p.2| = 1 ↔ ∃ d ∈ dirs, p = q + d := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Prod.mk_add_mk, Prod.mk.injEq]
  rcases abs_cases (q1 - p1) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
  rcases abs_cases (q2 - p2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h0, h1] <;> omega

noncomputable def box (n : ℕ) : Finset Pt := Finset.Ico (0:ℤ) n ×ˢ Finset.Ico (0:ℤ) n

noncomputable def walksG (m n : ℕ) : Finset (Fin (m+1) → Pt) :=
  (Fintype.piFinset fun _ => box n).filter fun w => Function.Injective w ∧
    ∀ k : Fin m, |(w k.succ).1 - (w k.castSucc).1| + |(w k.succ).2 - (w k.castSucc).2| = 1

noncomputable def B {m : ℕ} (n : ℕ) (f : Fin (m+1) → Pt) : Finset Pt :=
  (box n).filter fun x => ∀ k, x + f k ∈ box n

lemma walks_eq (m n : ℕ) :
    walksG m n = (S m).biUnion fun f => (B n f).image fun x => fun k => x + f k := by
  ext w
  simp only [walksG, B, mem_filter, Fintype.mem_piFinset, mem_biUnion, mem_image]
  constructor
  · rintro ⟨hb, hinj, hst⟩
    refine ⟨fun k => w k - w (Fin.last m), ?_, w (Fin.last m), ⟨hb _, fun k => ?_⟩, ?_⟩
    · rw [mem_S]
      refine ⟨sub_self _, fun a b h => hinj (sub_left_inj.1 h), fun k => ?_⟩
      obtain ⟨d, hd, e⟩ := (step_iff _ _).1 (hst k)
      exact ⟨d, hd, by rw [e]; abel⟩
    · simpa using hb k
    · funext k; simp
  · rintro ⟨f, hf, x, ⟨hx, hk⟩, rfl⟩
    rw [mem_S] at hf
    obtain ⟨-, hinj, hch⟩ := hf
    refine ⟨hk, fun a b h => hinj (add_left_cancel h), fun k => ?_⟩
    rw [step_iff]
    obtain ⟨d, hd, e⟩ := hch k
    exact ⟨d, hd, by show x + f k.castSucc = x + f k.succ + d; rw [e]; abel⟩

lemma card_walks (m n : ℕ) : (walksG m n).card = ∑ f ∈ S m, (B n f).card := by
  rw [walks_eq, card_biUnion]
  · refine sum_congr rfl fun f hf => card_image_of_injective _ ?_
    intro x y h
    have := congrFun h (Fin.last m)
    rw [mem_S] at hf
    simp only [hf.1, add_zero] at this
    exact this
  · intro f hf g hg hfg
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [mem_image] at hw hw'
    obtain ⟨x, _, rfl⟩ := hw
    obtain ⟨y, _, hy⟩ := hw'
    rw [Finset.mem_coe, mem_S] at hf hg
    have hxy : y = x := by
      have := congrFun hy (Fin.last m)
      simp only [hf.1, hg.1, add_zero] at this
      exact this
    subst hxy
    exact hfg (funext fun k => (add_left_cancel (congrFun hy k)).symm)


lemma fold_min (c : Pt → ℤ) (t : ℤ) : ∀ (l : List Pt) (a : ℤ),
    t ≤ l.foldl (fun a p => min a (c p)) a ↔ t ≤ a ∧ ∀ p ∈ l, t ≤ c p
  | [], a => by simp
  | p :: l, a => by
    rw [List.foldl_cons, fold_min c t l, le_min_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

lemma fold_max (c : Pt → ℤ) (t : ℤ) : ∀ (l : List Pt) (a : ℤ),
    l.foldl (fun a p => max a (c p)) a ≤ t ↔ a ≤ t ∧ ∀ p ∈ l, c p ≤ t
  | [], a => by simp
  | p :: l, a => by
    rw [List.foldl_cons, fold_max c t l, max_le_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

def lo (c : Pt → ℤ) (l : List Pt) : ℤ := l.foldl (fun a p => min a (c p)) 0
def hi (c : Pt → ℤ) (l : List Pt) : ℤ := l.foldl (fun a p => max a (c p)) 0
def spanc (c : Pt → ℤ) (l : List Pt) : ℕ := (hi c l - lo c l).toNat

lemma card_C (n : ℕ) (c : Pt → ℤ) (l : List Pt) :
    ((Ico (0:ℤ) n).filter fun t => ∀ p ∈ l, 0 ≤ t + c p ∧ t + c p < n).card = n - spanc c l := by
  have hl : lo c l ≤ 0 := ((fold_min c (lo c l) l 0).1 le_rfl).1
  have hh : 0 ≤ hi c l := ((fold_max c (hi c l) l 0).1 le_rfl).1
  have : ((Ico (0:ℤ) n).filter fun t => ∀ p ∈ l, 0 ≤ t + c p ∧ t + c p < n) =
      Ico (-lo c l) (n - hi c l) := by
    ext t
    have h1 := fold_min c (-t) l 0
    have h2 := fold_max c (n - 1 - t) l 0
    simp only [lo, hi] at hl hh
    simp only [mem_filter, mem_Ico, lo, hi]
    constructor
    · rintro ⟨⟨ht0, htn⟩, h⟩
      have a1 := h1.2 ⟨by omega, fun p hp => by have := h p hp; omega⟩
      have a2 := h2.2 ⟨by omega, fun p hp => by have := h p hp; omega⟩
      omega
    · rintro ⟨ha, hb⟩
      have b1 := (h1.1 (by omega)).2
      have b2 := (h2.1 (by omega)).2
      exact ⟨⟨by omega, by omega⟩, fun p hp => ⟨by have := b1 p hp; omega,
        by have := b2 p hp; omega⟩⟩
  rw [this, Int.card_Ico, spanc]
  omega

lemma card_B {m : ℕ} (n : ℕ) (f : Fin (m+1) → Pt) :
    (B n f).card = (n - spanc Prod.fst (List.ofFn f)) * (n - spanc Prod.snd (List.ofFn f)) := by
  have : B n f = ((Ico (0:ℤ) n).filter fun t => ∀ p ∈ List.ofFn f, 0 ≤ t + p.1 ∧ t + p.1 < n) ×ˢ
      ((Ico (0:ℤ) n).filter fun t => ∀ p ∈ List.ofFn f, 0 ≤ t + p.2 ∧ t + p.2 < n) := by
    ext ⟨x, y⟩
    simp only [B, box, mem_filter, mem_product, mem_Ico, List.forall_mem_ofFn_iff,
      Prod.fst_add, Prod.snd_add]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact ⟨⟨h1, fun k => (h k).1⟩, ⟨h2, fun k => (h k).2⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨h1, h2⟩, fun k => ⟨h3 k, h4 k⟩⟩
  rw [this, card_product, card_C, card_C]


def V (n : ℕ) (l : List Pt) : ℤ :=
  ((n - spanc Prod.fst l : ℕ) : ℤ) * ((n - spanc Prod.snd l : ℕ) : ℤ)

lemma count_Rl (n : ℕ) : ((walksG 9 n).card : ℤ) = Rl (V n) 9 [(0,0)] := by
  have h := sum_S_Rl (V n) 9 0
  rw [Nat.zero_add] at h
  rw [card_walks, ← h]
  push_cast
  refine sum_congr rfl fun f _ => ?_
  rw [card_B]
  push_cast
  rfl

lemma list_comb (L : List (List Pt)) (a b c d : List Pt → ℤ) :
    (L.map fun x => a x - 3 * b x + 3 * c x - d x).sum =
      (L.map a).sum - 3 * (L.map b).sum + 3 * (L.map c).sum - (L.map d).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma Rl_comb (F1 F2 F3 F4 : List Pt → ℤ) : ∀ j l,
    Rl (fun l => F1 l - 3 * F2 l + 3 * F3 l - F4 l) j l =
      Rl F1 j l - 3 * Rl F2 j l + 3 * Rl F3 j l - Rl F4 j l
  | 0, l => rfl
  | j+1, l => by
    simp only [Rl]
    rw [← list_comb]
    congr 1
    exact List.map_congr_left fun x _ => Rl_comb F1 F2 F3 F4 j x

lemma Rl_nonneg (I : List Pt → ℤ) (hI : ∀ l, 0 ≤ I l) : ∀ j l, 0 ≤ Rl I j l
  | 0, l => hI l
  | j+1, l => by
    simp only [Rl]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact Rl_nonneg I hI j y

lemma list_zero : ∀ (L : List ℤ), (∀ x ∈ L, 0 ≤ x) → L.sum = 0 → ∀ x ∈ L, x = 0
  | [], _, _ => by simp
  | y :: L, h, hs => by
    have hy := h y (List.mem_cons_self ..)
    have hL : 0 ≤ L.sum := List.sum_nonneg fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons] at hs
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact list_zero L (fun z hz => h z (List.mem_cons_of_mem _ hz)) (by omega) x hx

lemma Rl_zero (I F : List Pt → ℤ) (hI : ∀ l, 0 ≤ I l) (hIF : ∀ l, I l = 0 → F l = 0) :
    ∀ j l, Rl I j l = 0 → Rl F j l = 0
  | 0, l => hIF l
  | j+1, l => by
    simp only [Rl]
    intro h
    have h' := list_zero _ (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact Rl_nonneg I hI j y) h
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact Rl_zero I F hI hIF j y (h' _ (List.mem_map.2 ⟨y, hy, rfl⟩))

def ind (l : List Pt) : ℤ := if spanc Prod.fst l ≤ 9 ∧ spanc Prod.snd l ≤ 9 then 0 else 1

lemma D_zero (k : ℕ) (l : List Pt) (h : ind l = 0) :
    V (k+12) l - 3 * V (k+11) l + 3 * V (k+10) l - V (k+9) l = 0 := by
  unfold ind at h
  split_ifs at h with hs
  · obtain ⟨ha, hb⟩ := hs
    unfold V
    generalize spanc Prod.fst l = a at *
    generalize spanc Prod.snd l = b at *
    rw [Nat.cast_sub (by omega : a ≤ k+12), Nat.cast_sub (by omega : b ≤ k+12),
      Nat.cast_sub (by omega : a ≤ k+11), Nat.cast_sub (by omega : b ≤ k+11),
      Nat.cast_sub (by omega : a ≤ k+10), Nat.cast_sub (by omega : b ≤ k+10),
      Nat.cast_sub (by omega : a ≤ k+9), Nat.cast_sub (by omega : b ≤ k+9)]
    push_cast
    ring
  · simp at h

def vadd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a :: l, [] => a :: l
  | x :: a, y :: b => (x + y) :: vadd a b

lemma getD_vadd : ∀ (a b : List ℤ) (i : ℕ), (vadd a b).getD i 0 = a.getD i 0 + b.getD i 0
  | [], b, i => by simp [vadd]
  | x :: a, [], i => by simp [vadd]
  | x :: a, y :: b, 0 => by simp [vadd]
  | x :: a, y :: b, i+1 => by simp only [vadd, List.getD_cons_succ]; exact getD_vadd a b i

def W (l : List Pt) : List ℤ := (List.range 12).map (fun n => V n l) ++ [ind l]

def RV : ℕ → List Pt → List ℤ
  | 0, l => W l
  | j+1, l => (ext1 l).foldr (fun l' acc => vadd (RV j l') acc) []

lemma RV_getD (i : ℕ) : ∀ j l, (RV j l).getD i 0 = Rl (fun l => (W l).getD i 0) j l
  | 0, l => rfl
  | j+1, l => by
    simp only [RV, Rl]
    induction ext1 l with
    | nil => simp
    | cons x L ih => rw [List.foldr_cons, getD_vadd, ih, RV_getD i j x, List.map_cons, List.sum_cons]

lemma W_V (n : ℕ) (hn : n < 12) (l : List Pt) : (W l).getD n 0 = V n l := by
  unfold W
  rw [List.getD_append _ _ _ _ (by simpa using hn)]
  simp [List.getD_eq_getElem?_getD, hn]

lemma W_ind (l : List Pt) : (W l).getD 12 0 = ind l := by
  unfold W
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp


/-! Symmetry of the enumeration under the reflections and the diagonal swap. -/

lemma ext1D_perm {ds ds' : List Pt} (h : ds.Perm ds') (l : List Pt) :
    (ext1D ds l).Perm (ext1D ds' l) := by
  cases l with
  | nil => exact List.Perm.refl _
  | cons x t => exact ((h.map _).filter _).map _

lemma ext1D_map (σ τ : Pt → Pt) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hτ : ∀ p, τ (σ p) = p)
    (ds : List Pt) (l : List Pt) :
    (ext1D ds l).map (List.map σ) = ext1D (ds.map σ) (l.map σ) := by
  have hinj : Function.Injective σ := fun a b h => by rw [← hτ a, h, hτ]
  cases l with
  | nil => rfl
  | cons x t =>
    simp only [ext1D, List.map_cons]
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.filter_cons]
      have hm : (σ x + σ d ∉ σ x :: List.map σ t) ↔ (x + d ∉ x :: t) := by
        rw [← hadd, ← List.map_cons, List.mem_map]
        constructor
        · intro h1 h2; exact h1 ⟨_, h2, rfl⟩
        · rintro h1 ⟨y, hy, e⟩; exact h1 (by rw [← hinj e]; exact hy)
      by_cases hc : x + d ∉ x :: t
      · have hc' := hm.2 hc
        simp only [hc, hc', not_false_eq_true, decide_true, if_true, List.map_cons, ih, hadd]
      · have hc' : ¬ (σ x + σ d ∉ σ x :: List.map σ t) := fun h => hc (hm.1 h)
        simp only [hc, hc', decide_false, Bool.false_eq_true, if_false, ih]

lemma Rl_sym (F : List Pt → ℤ) (σ τ : Pt → Pt) (hadd : ∀ a b, σ (a + b) = σ a + σ b)
    (hτ : ∀ p, τ (σ p) = p) (hd : (dirs.map σ).Perm dirs) (hF : ∀ l, F (l.map σ) = F l) :
    ∀ j l, Rl F j (l.map σ) = Rl F j l
  | 0, l => hF l
  | j+1, l => by
    simp only [Rl, ext1]
    have hp : (ext1D dirs (l.map σ)).Perm ((ext1D dirs l).map (List.map σ)) := by
      rw [ext1D_map σ τ hadd hτ]
      exact ext1D_perm hd.symm _
    rw [(hp.map (Rl F j)).sum_eq, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => Rl_sym F σ τ hadd hτ hd hF j c

def rx (p : Pt) : Pt := (-p.1, p.2)
def ry (p : Pt) : Pt := (p.1, -p.2)
def sw (p : Pt) : Pt := (p.2, p.1)

lemma fold_neg_min (c : Pt → ℤ) : ∀ (l : List Pt) (a : ℤ),
    l.foldl (fun a p => min a (-c p)) (-a) = -(l.foldl (fun a p => max a (c p)) a)
  | [], a => rfl
  | p :: l, a => by
    simp only [List.foldl_cons]
    rw [← fold_neg_min c l (max a (c p)), min_neg_neg]

lemma fold_neg_max (c : Pt → ℤ) : ∀ (l : List Pt) (a : ℤ),
    l.foldl (fun a p => max a (-c p)) (-a) = -(l.foldl (fun a p => min a (c p)) a)
  | [], a => rfl
  | p :: l, a => by
    simp only [List.foldl_cons]
    rw [← fold_neg_max c l (min a (c p)), max_neg_neg]

lemma spanc_map (c : Pt → ℤ) (σ : Pt → Pt) (l : List Pt) :
    spanc c (l.map σ) = spanc (fun p => c (σ p)) l := by
  simp only [spanc, hi, lo, List.foldl_map]

lemma spanc_neg (c : Pt → ℤ) (l : List Pt) : spanc (fun p => -c p) l = spanc c l := by
  unfold spanc hi lo
  have h1 := fold_neg_max c l 0
  have h2 := fold_neg_min c l 0
  simp only [neg_zero] at h1 h2
  rw [h1, h2]
  congr 1
  ring

lemma V_rx (n : ℕ) (l : List Pt) : V n (l.map rx) = V n l := by
  simp only [V, spanc_map, rx]
  rw [spanc_neg]

lemma V_ry (n : ℕ) (l : List Pt) : V n (l.map ry) = V n l := by
  simp only [V, spanc_map, ry]
  rw [spanc_neg]

lemma V_sw (n : ℕ) (l : List Pt) : V n (l.map sw) = V n l := by
  simp only [V, spanc_map, sw]
  exact mul_comm _ _

lemma ind_rx (l : List Pt) : ind (l.map rx) = ind l := by
  simp only [ind, spanc_map, rx]; rw [spanc_neg]

lemma ind_ry (l : List Pt) : ind (l.map ry) = ind l := by
  simp only [ind, spanc_map, ry]; rw [spanc_neg]

lemma ind_sw (l : List Pt) : ind (l.map sw) = ind l := by
  simp only [ind, spanc_map, sw]
  by_cases h : spanc Prod.fst l ≤ 9 ∧ spanc Prod.snd l ≤ 9
  · rw [if_pos h, if_pos (show spanc (fun p : Pt => p.2) l ≤ 9 ∧ spanc (fun p : Pt => p.1) l ≤ 9
      from ⟨h.2, h.1⟩)]
  · rw [if_neg h, if_neg (show ¬(spanc (fun p : Pt => p.2) l ≤ 9 ∧ spanc (fun p : Pt => p.1) l ≤ 9)
      from fun h' => h ⟨h'.2, h'.1⟩)]

lemma W_rx (l : List Pt) : W (l.map rx) = W l := by simp only [W, V_rx, ind_rx]
lemma W_ry (l : List Pt) : W (l.map ry) = W l := by simp only [W, V_ry, ind_ry]
lemma W_sw (l : List Pt) : W (l.map sw) = W l := by simp only [W, V_sw, ind_sw]

lemma Rl_rx (i j : ℕ) (l : List Pt) :
    Rl (fun l => (W l).getD i 0) j (l.map rx) = Rl (fun l => (W l).getD i 0) j l :=
  Rl_sym _ rx rx (fun a b => by simp [rx]; ring) (fun p => by simp [rx])
    (by decide) (fun l => by rw [W_rx]) j l

lemma Rl_ry (i j : ℕ) (l : List Pt) :
    Rl (fun l => (W l).getD i 0) j (l.map ry) = Rl (fun l => (W l).getD i 0) j l :=
  Rl_sym _ ry ry (fun a b => by simp [ry]; ring) (fun p => by simp [ry])
    (by decide) (fun l => by rw [W_ry]) j l

lemma Rl_sw (i j : ℕ) (l : List Pt) :
    Rl (fun l => (W l).getD i 0) j (l.map sw) = Rl (fun l => (W l).getD i 0) j l :=
  Rl_sym _ sw sw (fun a b => by simp [sw]) (fun p => by simp [sw])
    (by decide) (fun l => by rw [W_sw]) j l

/-! The finite check: by symmetry only the straight and the turning two-move subtrees. -/

def gs : List Pt := [(2, 0), (1, 0), (0, 0)]
def gt : List Pt := [(1, 1), (1, 0), (0, 0)]

lemma e0 : ext1 [(0, 0)] = [[(1, 0), (0, 0)], [(-1, 0), (0, 0)], [(0, 1), (0, 0)], [(0, -1), (0, 0)]] := by decide +kernel
lemma e1 : ext1 [(1, 0), (0, 0)] = [[(2, 0), (1, 0), (0, 0)], [(1, 1), (1, 0), (0, 0)], [(1, -1), (1, 0), (0, 0)]] := by decide +kernel
lemma e2 : ext1 [(-1, 0), (0, 0)] = [[(-2, 0), (-1, 0), (0, 0)], [(-1, 1), (-1, 0), (0, 0)], [(-1, -1), (-1, 0), (0, 0)]] := by decide +kernel
lemma e3 : ext1 [(0, 1), (0, 0)] = [[(1, 1), (0, 1), (0, 0)], [(-1, 1), (0, 1), (0, 0)], [(0, 2), (0, 1), (0, 0)]] := by decide +kernel
lemma e4 : ext1 [(0, -1), (0, 0)] = [[(1, -1), (0, -1), (0, 0)], [(-1, -1), (0, -1), (0, 0)], [(0, -2), (0, -1), (0, 0)]] := by decide +kernel

/-- The first two levels of the recursion, written out. -/
lemma Rl_two (F : List Pt → ℤ) : Rl F 9 [(0, 0)] =
    Rl F 7 [(2, 0), (1, 0), (0, 0)] +
    Rl F 7 [(1, 1), (1, 0), (0, 0)] +
    Rl F 7 [(1, -1), (1, 0), (0, 0)] +
    Rl F 7 [(-2, 0), (-1, 0), (0, 0)] +
    Rl F 7 [(-1, 1), (-1, 0), (0, 0)] +
    Rl F 7 [(-1, -1), (-1, 0), (0, 0)] +
    Rl F 7 [(1, 1), (0, 1), (0, 0)] +
    Rl F 7 [(-1, 1), (0, 1), (0, 0)] +
    Rl F 7 [(0, 2), (0, 1), (0, 0)] +
    Rl F 7 [(1, -1), (0, -1), (0, 0)] +
    Rl F 7 [(-1, -1), (0, -1), (0, 0)] +
    Rl F 7 [(0, -2), (0, -1), (0, 0)] := by
  rw [show Rl F 9 [(0, 0)] = ((ext1 [(0, 0)]).map (Rl F 8)).sum from rfl, e0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show Rl F 8 [(1, 0), (0, 0)] = ((ext1 [(1, 0), (0, 0)]).map (Rl F 7)).sum from rfl, e1]
  rw [show Rl F 8 [(-1, 0), (0, 0)] = ((ext1 [(-1, 0), (0, 0)]).map (Rl F 7)).sum from rfl, e2]
  rw [show Rl F 8 [(0, 1), (0, 0)] = ((ext1 [(0, 1), (0, 0)]).map (Rl F 7)).sum from rfl, e3]
  rw [show Rl F 8 [(0, -1), (0, 0)] = ((ext1 [(0, -1), (0, 0)]).map (Rl F 7)).sum from rfl, e4]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

lemma Rl_total (i : ℕ) : Rl (fun l => (W l).getD i 0) 9 [(0, 0)] =
    4 * Rl (fun l => (W l).getD i 0) 7 gs + 8 * Rl (fun l => (W l).getD i 0) 7 gt := by
  rw [Rl_two]
  rw [show ([(2, 0), (1, 0), (0, 0)] : List Pt) = gs from rfl]
  rw [show ([(1, 1), (1, 0), (0, 0)] : List Pt) = gt from rfl]
  rw [show ([(1, -1), (1, 0), (0, 0)] : List Pt) = (gt).map ry by decide, Rl_ry]
  rw [show ([(-2, 0), (-1, 0), (0, 0)] : List Pt) = (gs).map rx by decide, Rl_rx]
  rw [show ([(-1, 1), (-1, 0), (0, 0)] : List Pt) = (gt).map rx by decide, Rl_rx]
  rw [show ([(-1, -1), (-1, 0), (0, 0)] : List Pt) = ((gt).map rx).map ry by decide, Rl_ry, Rl_rx]
  rw [show ([(1, 1), (0, 1), (0, 0)] : List Pt) = (gt).map sw by decide, Rl_sw]
  rw [show ([(-1, 1), (0, 1), (0, 0)] : List Pt) = ((gt).map ry).map sw by decide, Rl_sw, Rl_ry]
  rw [show ([(0, 2), (0, 1), (0, 0)] : List Pt) = (gs).map sw by decide, Rl_sw]
  rw [show ([(1, -1), (0, -1), (0, 0)] : List Pt) = ((gt).map rx).map sw by decide, Rl_sw, Rl_rx]
  rw [show ([(-1, -1), (0, -1), (0, 0)] : List Pt) = (((gt).map rx).map ry).map sw by decide, Rl_sw, Rl_ry, Rl_rx]
  rw [show ([(0, -2), (0, -1), (0, 0)] : List Pt) = ((gs).map rx).map sw by decide, Rl_sw, Rl_rx]
  ring

lemma es : ext1 gs = [[(3, 0), (2, 0), (1, 0), (0, 0)], [(2, 1), (2, 0), (1, 0), (0, 0)], [(2, -1), (2, 0), (1, 0), (0, 0)]] := by decide +kernel
lemma et : ext1 gt = [[(2, 1), (1, 1), (1, 0), (0, 0)], [(0, 1), (1, 1), (1, 0), (0, 0)], [(1, 2), (1, 1), (1, 0), (0, 0)]] := by decide +kernel

theorem ks0 : RV 6 [(3, 0), (2, 0), (1, 0), (0, 0)] = [0, 0, 0, 0, 82, 594, 1948, 4496, 8282, 13172, 19104, 26070, 0] := by decide +kernel

theorem ks1 : RV 6 [(2, 1), (2, 0), (1, 0), (0, 0)] = [0, 0, 0, 0, 108, 746, 2337, 4969, 8564, 13077, 18502, 24839, 0] := by decide +kernel

theorem ks2 : RV 6 [(2, -1), (2, 0), (1, 0), (0, 0)] = [0, 0, 0, 0, 108, 746, 2337, 4969, 8564, 13077, 18502, 24839, 0] := by decide +kernel

theorem kt0 : RV 6 [(2, 1), (1, 1), (1, 0), (0, 0)] = [0, 0, 0, 0, 85, 671, 2252, 4937, 8628, 13275, 18872, 25419, 0] := by decide +kernel

theorem kt1 : RV 6 [(0, 1), (1, 1), (1, 0), (0, 0)] = [0, 0, 0, 0, 122, 770, 2222, 4438, 7356, 10966, 15268, 20262, 0] := by decide +kernel

theorem kt2 : RV 6 [(1, 2), (1, 1), (1, 0), (0, 0)] = [0, 0, 0, 0, 106, 766, 2469, 5322, 9227, 14134, 20037, 26936, 0] := by decide +kernel

lemma Rl_vals (i : ℕ) : Rl (fun l => (W l).getD i 0) 9 [(0, 0)] =
    4 * (([0, 0, 0, 0, 82, 594, 1948, 4496, 8282, 13172, 19104, 26070, 0] : List ℤ).getD i 0 + ([0, 0, 0, 0, 108, 746, 2337, 4969, 8564, 13077, 18502, 24839, 0] : List ℤ).getD i 0 + ([0, 0, 0, 0, 108, 746, 2337, 4969, 8564, 13077, 18502, 24839, 0] : List ℤ).getD i 0) +
      8 * (([0, 0, 0, 0, 85, 671, 2252, 4937, 8628, 13275, 18872, 25419, 0] : List ℤ).getD i 0 + ([0, 0, 0, 0, 122, 770, 2222, 4438, 7356, 10966, 15268, 20262, 0] : List ℤ).getD i 0 + ([0, 0, 0, 0, 106, 766, 2469, 5322, 9227, 14134, 20037, 26936, 0] : List ℤ).getD i 0) := by
  rw [Rl_total, show Rl (fun l => (W l).getD i 0) 7 gs =
      ((ext1 gs).map (Rl (fun l => (W l).getD i 0) 6)).sum from rfl, es,
    show Rl (fun l => (W l).getD i 0) 7 gt =
      ((ext1 gt).map (Rl (fun l => (W l).getD i 0) 6)).sum from rfl, et]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← RV_getD, ← RV_getD, ← RV_getD, ← RV_getD, ← RV_getD, ← RV_getD]
  rw [ks0, ks1, ks2, kt0, kt1, kt2]
  ring

lemma my_small (n : ℕ) (hn : n < 12) : Rl (V n) 9 [(0, 0)] =
    4 * (([0, 0, 0, 0, 82, 594, 1948, 4496, 8282, 13172, 19104, 26070, 0] : List ℤ).getD n 0 + ([0, 0, 0, 0, 108, 746, 2337, 4969, 8564, 13077, 18502, 24839, 0] : List ℤ).getD n 0 + ([0, 0, 0, 0, 108, 746, 2337, 4969, 8564, 13077, 18502, 24839, 0] : List ℤ).getD n 0) +
      8 * (([0, 0, 0, 0, 85, 671, 2252, 4937, 8628, 13275, 18872, 25419, 0] : List ℤ).getD n 0 + ([0, 0, 0, 0, 122, 770, 2222, 4438, 7356, 10966, 15268, 20262, 0] : List ℤ).getD n 0 + ([0, 0, 0, 0, 106, 766, 2469, 5322, 9227, 14134, 20037, 26936, 0] : List ℤ).getD n 0) := by
  have h := Rl_vals n
  have e : (fun l => (W l).getD n 0) = V n := funext (W_V n hn)
  rw [e] at h
  exact h

lemma my_rec (k : ℕ) : Rl (V (k+12)) 9 [(0, 0)] = 3 * Rl (V (k+11)) 9 [(0, 0)] -
    3 * Rl (V (k+10)) 9 [(0, 0)] + Rl (V (k+9)) 9 [(0, 0)] := by
  have hind : Rl ind 9 [(0, 0)] = 0 := by
    have h := Rl_vals 12
    have e : (fun l => (W l).getD 12 0) = ind := funext W_ind
    rw [e] at h
    rw [h]
    decide
  have hz := Rl_zero ind (fun l => V (k+12) l - 3 * V (k+11) l + 3 * V (k+10) l - V (k+9) l)
    (fun l => by unfold ind; split_ifs <;> norm_num) (fun l h => D_zero k l h) 9 [(0, 0)] hind
  rw [Rl_comb] at hz
  linarith

/-! The parent's `shapes`, evaluated once: the 12 values of `sequence` and the span bound. -/

def P (w : OMA.S_oeis_a188155_c2.Profile) : List ℤ :=
  (List.range 12).map (fun n => OMA.S_oeis_a188155_c2.placed n w) ++ [if w.2.1 ≤ 9 ∧ w.2.2 ≤ 9 then 0 else 1]

def PV (L : List OMA.S_oeis_a188155_c2.Profile) : List ℤ := L.foldr (fun w acc => vadd (P w) acc) []

lemma PV_getD (i : ℕ) : ∀ L : List OMA.S_oeis_a188155_c2.Profile,
    (PV L).getD i 0 = (L.map fun w => (P w).getD i 0).sum
  | [] => by simp [PV]
  | w :: L => by
    rw [List.map_cons, List.sum_cons, ← PV_getD i L]
    exact getD_vadd _ _ i

lemma P_placed (n : ℕ) (hn : n < 12) (w : OMA.S_oeis_a188155_c2.Profile) : (P w).getD n 0 = OMA.S_oeis_a188155_c2.placed n w := by
  unfold P
  rw [List.getD_append _ _ _ _ (by simpa using hn)]
  simp [List.getD_eq_getElem?_getD, hn]

lemma P_ind (w : OMA.S_oeis_a188155_c2.Profile) : (P w).getD 12 0 = if w.2.1 ≤ 9 ∧ w.2.2 ≤ 9 then 0 else 1 := by
  unfold P
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

lemma sh1 : OMA.S_oeis_a188155_c2.shapes = OMA.S_oeis_a188155_c2.enumerate 7 1 4 (2, 0) [(2, 0), (1, 0), (0, 0)] ++ OMA.S_oeis_a188155_c2.enumerate 7 2 8 (1, 1) [(1, 1), (1, 0), (0, 0)] := by
  unfold OMA.S_oeis_a188155_c2.shapes
  rw [OMA.S_oeis_a188155_c2.enumerate]
  norm_num [OMA.S_oeis_a188155_c2.move]
  rw [OMA.S_oeis_a188155_c2.enumerate]
  norm_num [OMA.S_oeis_a188155_c2.move]

lemma shA : OMA.S_oeis_a188155_c2.enumerate 7 1 4 (2, 0) [(2, 0), (1, 0), (0, 0)] = OMA.S_oeis_a188155_c2.enumerate 6 1 4 (3, 0) [(3, 0), (2, 0), (1, 0), (0, 0)] ++ OMA.S_oeis_a188155_c2.enumerate 6 2 8 (2, 1) [(2, 1), (2, 0), (1, 0), (0, 0)] := by
  rw [OMA.S_oeis_a188155_c2.enumerate]
  norm_num [OMA.S_oeis_a188155_c2.move]

lemma shB : OMA.S_oeis_a188155_c2.enumerate 7 2 8 (1, 1) [(1, 1), (1, 0), (0, 0)] = OMA.S_oeis_a188155_c2.enumerate 6 2 8 (2, 1) [(2, 1), (1, 1), (1, 0), (0, 0)] ++ (OMA.S_oeis_a188155_c2.enumerate 6 2 8 (0, 1) [(0, 1), (1, 1), (1, 0), (0, 0)] ++ OMA.S_oeis_a188155_c2.enumerate 6 2 8 (1, 2) [(1, 2), (1, 1), (1, 0), (0, 0)]) := by
  rw [OMA.S_oeis_a188155_c2.enumerate, show List.range 2 = [0, 1] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  norm_num [OMA.S_oeis_a188155_c2.move]

theorem kp0 : PV (OMA.S_oeis_a188155_c2.enumerate 6 1 4 (3, 0) [(3, 0), (2, 0), (1, 0), (0, 0)]) = [0, 0, 0, 0, 328, 2376, 7792, 17984, 33128, 52688, 76416, 104280, 0] := by decide +kernel

theorem kp1 : PV (OMA.S_oeis_a188155_c2.enumerate 6 2 8 (2, 1) [(2, 1), (2, 0), (1, 0), (0, 0)]) = [0, 0, 0, 0, 864, 5968, 18696, 39752, 68512, 104616, 148016, 198712, 0] := by decide +kernel

theorem kp2 : PV (OMA.S_oeis_a188155_c2.enumerate 6 2 8 (2, 1) [(2, 1), (1, 1), (1, 0), (0, 0)]) = [0, 0, 0, 0, 680, 5368, 18016, 39496, 69024, 106200, 150976, 203352, 0] := by decide +kernel

theorem kp3 : PV (OMA.S_oeis_a188155_c2.enumerate 6 2 8 (0, 1) [(0, 1), (1, 1), (1, 0), (0, 0)]) = [0, 0, 0, 0, 976, 6160, 17776, 35504, 58848, 87728, 122144, 162096, 0] := by decide +kernel

theorem kp4 : PV (OMA.S_oeis_a188155_c2.enumerate 6 2 8 (1, 2) [(1, 2), (1, 1), (1, 0), (0, 0)]) = [0, 0, 0, 0, 848, 6128, 19752, 42576, 73816, 113072, 160296, 215488, 0] := by decide +kernel

lemma seq_piece (L : List OMA.S_oeis_a188155_c2.Profile) (n : ℕ) (hn : n < 12) :
    (L.map (OMA.S_oeis_a188155_c2.placed n)).sum = (PV L).getD n 0 := by
  rw [PV_getD]
  congr 1
  exact List.map_congr_left fun w _ => (P_placed n hn w).symm

lemma all_piece (L : List OMA.S_oeis_a188155_c2.Profile) (h : (PV L).getD 12 0 = 0) :
    L.all (fun w => w.2.1 ≤ 9 ∧ w.2.2 ≤ 9) = true := by
  rw [PV_getD] at h
  have h0 := list_zero _ (fun x hx => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
    rw [P_ind]; split_ifs <;> norm_num) h
  rw [List.all_eq_true]
  intro w hw
  have := h0 _ (List.mem_map.2 ⟨w, hw, rfl⟩)
  rw [P_ind] at this
  split_ifs at this with hc
  · simpa using hc
  · simp at this

lemma sv_all (n : ℕ) (hn : n < 12) : OMA.S_oeis_a188155_c2.sequence n =
    ([0, 0, 0, 0, 328, 2376, 7792, 17984, 33128, 52688, 76416, 104280, 0] : List ℤ).getD n 0 + ([0, 0, 0, 0, 864, 5968, 18696, 39752, 68512, 104616, 148016, 198712, 0] : List ℤ).getD n 0 + ([0, 0, 0, 0, 680, 5368, 18016, 39496, 69024, 106200, 150976, 203352, 0] : List ℤ).getD n 0 + ([0, 0, 0, 0, 976, 6160, 17776, 35504, 58848, 87728, 122144, 162096, 0] : List ℤ).getD n 0 + ([0, 0, 0, 0, 848, 6128, 19752, 42576, 73816, 113072, 160296, 215488, 0] : List ℤ).getD n 0 := by
  unfold OMA.S_oeis_a188155_c2.sequence
  rw [sh1, shA, shB]
  simp only [List.map_append, List.sum_append]
  rw [seq_piece _ n hn, seq_piece _ n hn, seq_piece _ n hn, seq_piece _ n hn, seq_piece _ n hn,
    kp0, kp1, kp2, kp3, kp4]
  ring

lemma sv0 : OMA.S_oeis_a188155_c2.sequence 0 = 0 := by rw [sv_all 0 (by norm_num)]; decide
lemma sv1 : OMA.S_oeis_a188155_c2.sequence 1 = 0 := by rw [sv_all 1 (by norm_num)]; decide
lemma sv2 : OMA.S_oeis_a188155_c2.sequence 2 = 0 := by rw [sv_all 2 (by norm_num)]; decide
lemma sv3 : OMA.S_oeis_a188155_c2.sequence 3 = 0 := by rw [sv_all 3 (by norm_num)]; decide
lemma sv4 : OMA.S_oeis_a188155_c2.sequence 4 = 3696 := by rw [sv_all 4 (by norm_num)]; decide
lemma sv5 : OMA.S_oeis_a188155_c2.sequence 5 = 26000 := by rw [sv_all 5 (by norm_num)]; decide
lemma sv6 : OMA.S_oeis_a188155_c2.sequence 6 = 82032 := by rw [sv_all 6 (by norm_num)]; decide
lemma sv7 : OMA.S_oeis_a188155_c2.sequence 7 = 175312 := by rw [sv_all 7 (by norm_num)]; decide
lemma sv8 : OMA.S_oeis_a188155_c2.sequence 8 = 303328 := by rw [sv_all 8 (by norm_num)]; decide
lemma sv9 : OMA.S_oeis_a188155_c2.sequence 9 = 464304 := by rw [sv_all 9 (by norm_num)]; decide
lemma sv10 : OMA.S_oeis_a188155_c2.sequence 10 = 657848 := by rw [sv_all 10 (by norm_num)]; decide
lemma sv11 : OMA.S_oeis_a188155_c2.sequence 11 = 883928 := by rw [sv_all 11 (by norm_num)]; decide

/-- The parent's lemma for the recurrence (@dreadloop, PR 292490), unchanged apart from names. -/
theorem T (L : List OMA.S_oeis_a188155_c2.Profile) (k : ℕ) (h : L.all fun w => w.2.1 ≤ 9 ∧ w.2.2 ≤ 9) :
    (L.map (OMA.S_oeis_a188155_c2.placed (k + 12))).sum =
      3 * (L.map (OMA.S_oeis_a188155_c2.placed (k + 11))).sum -
      3 * (L.map (OMA.S_oeis_a188155_c2.placed (k + 10))).sum +
      (L.map (OMA.S_oeis_a188155_c2.placed (k + 9))).sum := by
  induction L with
  | nil => simp
  | cons w L i =>
    simp at *
    simp (disch := omega) [OMA.S_oeis_a188155_c2.placed]
    linarith [i h.2]

lemma shapes_ok : OMA.S_oeis_a188155_c2.shapes.all fun w => w.2.1 ≤ 9 ∧ w.2.2 ≤ 9 := by
  have h0 := all_piece _ (by rw [kp0]; rfl)
  have h1 := all_piece _ (by rw [kp1]; rfl)
  have h2 := all_piece _ (by rw [kp2]; rfl)
  have h3 := all_piece _ (by rw [kp3]; rfl)
  have h4 := all_piece _ (by rw [kp4]; rfl)
  rw [sh1, shA, shB]
  simp only [List.all_append, h0, h1, h2, h3, h4, Bool.and_self]

lemma seq_rec (k : ℕ) : OMA.S_oeis_a188155_c2.sequence (k+12) =
    3 * OMA.S_oeis_a188155_c2.sequence (k+11) - 3 * OMA.S_oeis_a188155_c2.sequence (k+10) +
      OMA.S_oeis_a188155_c2.sequence (k+9) :=
  T _ k shapes_ok

lemma count_eq (n : ℕ) : (OMA.S_oeis_a188155_c2.walkCount n : ℤ) = OMA.S_oeis_a188155_c2.sequence n := by
  show ((walksG 9 n).card : ℤ) = _
  rw [count_Rl]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 12 with h | h
    · rw [my_small n h]
      interval_cases n <;> simp only [sv0, sv1, sv2, sv3, sv4, sv5, sv6, sv7, sv8, sv9, sv10, sv11] <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
      rw [my_rec, seq_rec, ih (k+11) (by omega), ih (k+10) (by omega), ih (k+9) (by omega)]

lemma part1 (n : ℕ) : OMA.S_oeis_a188155_c2.lag 0 n - 3 * OMA.S_oeis_a188155_c2.lag 1 n +
    3 * OMA.S_oeis_a188155_c2.lag 2 n - OMA.S_oeis_a188155_c2.lag 3 n =
      OMA.S_oeis_a188155_c2.numerator n := by
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;>
      simp [OMA.S_oeis_a188155_c2.lag, OMA.S_oeis_a188155_c2.numerator, sv0, sv1, sv2, sv3, sv4, sv5, sv6, sv7, sv8, sv9, sv10, sv11]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
    have e0 : OMA.S_oeis_a188155_c2.lag 0 (k+12) = OMA.S_oeis_a188155_c2.sequence (k+12) := by
      simp [OMA.S_oeis_a188155_c2.lag]
    have e1 : OMA.S_oeis_a188155_c2.lag 1 (k+12) = OMA.S_oeis_a188155_c2.sequence (k+11) := by
      simp [OMA.S_oeis_a188155_c2.lag]
    have e2 : OMA.S_oeis_a188155_c2.lag 2 (k+12) = OMA.S_oeis_a188155_c2.sequence (k+10) := by
      simp [OMA.S_oeis_a188155_c2.lag]
    have e3 : OMA.S_oeis_a188155_c2.lag 3 (k+12) = OMA.S_oeis_a188155_c2.sequence (k+9) := by
      simp [OMA.S_oeis_a188155_c2.lag]
    have en : OMA.S_oeis_a188155_c2.numerator (k+12) = 0 := by
      unfold OMA.S_oeis_a188155_c2.numerator
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [e0, e1, e2, e3, en, seq_rec]
    ring

end OMA.P_oeis_a188155_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a188155_c2.main :=
  ⟨OMA.P_oeis_a188155_c2.count_eq, OMA.P_oeis_a188155_c2.part1, OMA.P_oeis_a188155_c2.seq_rec⟩
