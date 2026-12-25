import OMAStatements.S_mo_288884
import Mathlib

namespace OMA_H_S
open MeasureTheory Set OMA.S_mo_288884

lemma res_len (f : ℕ → ℝ) (n : ℕ) : (res f n).length = n := by simp [res]

lemma res_succ (f : ℕ → ℝ) (n : ℕ) : res f (n+1) = res f n ++ [f n] := by
  simp [res, List.range_succ]

lemma res_get (f : ℕ → ℝ) (n k : ℕ) (h : k < (res f n).length) : (res f n)[k] = f k := by
  simp [res]

lemma res_pre (f : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) : res f n <+: res f m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [res_succ]; exact ih.trans (List.prefix_append _ _)

lemma branch {ε : ENNReal} {T : Set (List ℝ)} {s σ : List ℝ} (hA : Avoids ε T s) (hσ : σ ∈ T)
    (hs : s <+: σ) (V : Set ℝ) (hV : IsOpen V) (hv : volume (V ∩ Icc 0 1) < ε) (a : ℝ) :
    ∃ f : ℕ → ℝ, (∀ n, res f n ∈ T) ∧ res f σ.length = σ ∧ (∀ k, σ.length ≤ k → f k ∉ V)
      ∧ f σ.length ≠ a := by
  obtain ⟨d, hd0, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (tsub_pos_of_lt hv)
  have hd0' : (0:ℝ) < d := by exact_mod_cast hd0
  have hI : volume (Ioo (a - d/2) (a + d/2)) = (d : ENNReal) := by
    rw [Real.volume_Ioo]; ring_nf; simp
  have hU : volume ((V ∪ Ioo (a - d/2) (a + d/2)) ∩ Icc 0 1) < ε := by
    rw [union_inter_distrib_right]
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add le_rfl ((measure_mono inter_subset_left).trans hI.le)) ?_
    have := ENNReal.add_lt_add_left (ne_top_of_lt hv) hd
    rwa [add_tsub_cancel_of_le hv.le] at this
  obtain ⟨f, h1, h2, h3⟩ := hA σ hσ hs _ (hV.union isOpen_Ioo) hU
  refine ⟨f, h1, h2, fun k hk h => h3 k hk (Or.inl h), fun h => h3 _ le_rfl (Or.inr ?_)⟩
  rw [h]; constructor <;> linarith

lemma stemmax {ε : ENNReal} {T T' : Set (List ℝ)} {s σ t : List ℝ} (hA : Avoids ε T s) (hσ : σ ∈ T)
    (hs : s <+: σ) (V : Set ℝ) (hV : IsOpen V) (hv : volume (V ∩ Icc 0 1) < ε)
    (hsub : ∀ f : ℕ → ℝ, (∀ n, res f n ∈ T) → res f σ.length = σ →
      (∀ k, σ.length ≤ k → f k ∉ V) → res f (σ.length+1) ∈ T')
    (ht : ∀ τ ∈ T', τ <+: t ∨ t <+: τ) (hst : σ <+: t) : t <+: σ := by
  by_cases hl : t.length ≤ σ.length
  · rw [hst.eq_of_length (le_antisymm hst.length_le hl)]
  · push Not at hl
    obtain ⟨f, h1, h2, h3, h4⟩ := branch hA hσ hs V hV hv (t[σ.length])
    have hτ := ht _ (hsub f h1 h2 h3)
    have hp : res f (σ.length+1) <+: t := by
      rcases hτ with h | h
      · exact h
      · have := h.length_le
        rw [res_len] at this
        have e : t.length = (res f (σ.length+1)).length := by rw [res_len]; omega
        rw [h.eq_of_length e]
    exfalso
    apply h4
    have := hp.getElem (i := σ.length) (by rw [res_len]; omega)
    rwa [res_get] at this

lemma prune {T : Set (List ℝ)} {ε : ENNReal} {s : List ℝ} {V : Set ℝ} (h : EpsRobust ε T)
    (hs : IsStem T s) (hV : IsOpen V) (hv : volume (V ∩ Icc 0 1) < ε) :
    EpsRobust (ε - volume (V ∩ Icc 0 1)) (Prune T s V) ∧ IsStem (Prune T s V) s := by
  obtain ⟨_, hT, hnd, s', hs', hA⟩ := h
  have : s' = s := by
    have a := hs.2.2 s' hs'.1 hs'.2.1
    have b := hs'.2.2 s hs.1 hs.2.1
    exact a.eq_of_length (le_antisymm a.length_le b.length_le)
  subst s'
  have hmem : ∀ σ ∈ Prune T s V, s <+: σ → ∀ f : ℕ → ℝ, (∀ n, res f n ∈ T) → res f σ.length = σ →
      (∀ k, σ.length ≤ k → f k ∉ V) → ∀ n, res f n ∈ Prune T s V := by
    intro σ hσ _ f h1 h2 h3 n
    refine ⟨h1 n, fun k hk hsk => ?_⟩
    rw [res_get]
    by_cases hk' : k < σ.length
    · have e : σ[k] = f k := by
        have : (res f σ.length)[k]'(by rw [res_len]; exact hk') = f k := res_get _ _ _ _
        simpa only [h2] using this
      rw [← e]; exact hσ.2 k hk' hsk
    · exact h3 k (by omega)
  have hsP : s ∈ Prune T s V := ⟨hs.1, fun k hk hsk => by omega⟩
  have pre : ∀ σ ∈ Prune T s V, ∀ τ, τ <+: σ → τ ∈ Prune T s V := by
    intro σ hσ τ hτ
    refine ⟨hT.prefixes σ hσ.1 τ hτ, fun k hk hsk => ?_⟩
    rw [hτ.getElem hk]
    exact hσ.2 k _ hsk
  have ext : ∀ σ ∈ Prune T s V, ∃ r, σ ++ [r] ∈ Prune T s V := by
    intro σ hσ
    have key : ∀ σ ∈ Prune T s V, s <+: σ → ∃ r, σ ++ [r] ∈ Prune T s V := by
      intro σ hσ h
      obtain ⟨f, h1, h2, h3⟩ := hA σ hσ.1 h V hV hv
      refine ⟨f σ.length, ?_⟩
      have := hmem σ hσ h f h1 h2 h3 (σ.length+1)
      rwa [res_succ, h2] at this
    rcases hs.2.1 σ hσ.1 with h | h
    · by_cases e : σ.length = s.length
      · exact key σ hσ (by rw [h.eq_of_length e])
      · have hlt : σ.length < s.length := lt_of_le_of_ne h.length_le e
        refine ⟨s[σ.length], pre s hsP _ ?_⟩
        have : σ ++ [s[σ.length]] = s.take (σ.length+1) := by
          rw [List.take_succ_eq_append_getElem hlt, ← List.prefix_iff_eq_take.1 h]
        rw [this]; exact List.take_prefix _ _
    · exact key σ hσ h
  refine ⟨⟨tsub_pos_of_lt hv, ⟨⟨s, hsP⟩, pre, fun σ h => hT.values σ h.1, ext⟩,
    fun σ h => hnd σ h.1, s, ?st, ?_⟩, ?st⟩
  case st =>
    refine ⟨hsP, fun σ h => hs.2.1 σ h.1, fun t ht htc => ?_⟩
    rcases hs.2.1 t ht.1 with h | h
    · exact h
    refine stemmax hA hs.1 List.prefix_rfl V hV hv (fun f h1 h2 h3 => ?_) htc h
    exact hmem s hsP List.prefix_rfl f h1 h2 h3 _
  · intro σ hσ h U hU hu
    have huv : volume ((V ∪ U) ∩ Icc 0 1) < ε := by
      rw [union_inter_distrib_right]
      refine lt_of_le_of_lt (measure_union_le _ _) ?_
      have := ENNReal.add_lt_add_left (ne_top_of_lt hv) hu
      rwa [add_tsub_cancel_of_le hv.le] at this
    obtain ⟨f, h1, h2, h3⟩ := hA σ hσ.1 h _ (hV.union hU) huv
    exact ⟨f, hmem σ hσ h f h1 h2 (fun k hk c => h3 k hk (Or.inl c)), h2,
      fun k hk c => h3 k hk (Or.inr c)⟩

def I (b : Bool) : Set ℝ := if b then Ioc (1/2) 1 else Icc 0 (1/2)

lemma I_sub (b : Bool) : I b ⊆ Icc 0 1 := by
  intro r hr
  cases b <;> simp [I] at hr <;> constructor <;> linarith [hr.1, hr.2]

lemma I_vol (b : Bool) : volume (I b) = ENNReal.ofReal (1/2) := by
  cases b
  · show volume (Icc (0:ℝ) (1/2)) = _
    rw [Real.volume_Icc, sub_zero]
  · show volume (Ioc (1/2:ℝ) 1) = _
    rw [Real.volume_Ioc]; congr 1; norm_num

lemma I_inf (b : Bool) (U : Set ℝ) (hu : volume (U ∩ Icc 0 1) < ENNReal.ofReal (1/2)) :
    (I b \ U).Infinite := by
  intro hf
  have h0 : volume (I b \ U) = 0 := hf.measure_zero _
  have : volume (I b) ≤ volume (I b \ U) + volume (U ∩ Icc 0 1) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro r hr
    by_cases h : r ∈ U
    · exact Or.inr ⟨h, I_sub b hr⟩
    · exact Or.inl ⟨hr, h⟩
  rw [h0, zero_add, I_vol] at this
  exact absurd (lt_of_le_of_lt this hu) (lt_irrefl _)

def A (x : ℕ → Bool) : Set (List ℝ) :=
  {σ | σ.Nodup ∧ ∀ k (h : k < σ.length), σ[k] ∈ I (x k.unpair.1)}

lemma A_app {x : ℕ → Bool} {σ : List ℝ} {r : ℝ} (h : σ ∈ A x) (hr : r ∈ I (x σ.length.unpair.1))
    (hn : r ∉ σ) : σ ++ [r] ∈ A x := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [List.nodup_append]
    refine ⟨h.1, by simp, ?_⟩
    intro a ha b hb e
    simp at hb
    subst hb; subst e; exact hn ha
  · by_cases hk' : k < σ.length
    · rw [List.getElem_append_left hk']; exact h.2 k hk'
    · have : k = σ.length := by simp at hk; omega
      subst this
      simpa using hr

lemma A_av (x : ℕ → Bool) : Avoids (ENNReal.ofReal (1/2)) (A x) [] := by
  intro σ hσ _ U _ hu
  have pick : ∀ l : List ℝ, ∃ r, r ∈ I (x l.length.unpair.1) \ U ∧ r ∉ l := by
    intro l
    obtain ⟨r, h1, h2⟩ := (I_inf (x l.length.unpair.1) U hu).exists_notMem_finset l.toFinset
    exact ⟨r, h1, by simpa using h2⟩
  choose g hg hg' using pick
  let F : ℕ → List ℝ := fun n => Nat.rec σ (fun _ l => l ++ [g l]) n
  have F0 : F 0 = σ := rfl
  have FS : ∀ n, F (n+1) = F n ++ [g (F n)] := fun _ => rfl
  have Fl : ∀ n, (F n).length = σ.length + n := by
    intro n; induction n with
    | zero => simp [F0]
    | succ n ih => rw [FS]; simp [ih]; omega
  have FA : ∀ n, F n ∈ A x := by
    intro n; induction n with
    | zero => exact hσ
    | succ n ih => rw [FS]; exact A_app ih (hg _).1 (hg' _)
  have Fm : ∀ n m, n ≤ m → F n <+: F m := by
    intro n m h
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => rw [FS]; exact ih.trans (List.prefix_append _ _)
  let f : ℕ → ℝ := fun k => (F (k+1))[k]?.getD 0
  have fF : ∀ n k (h : k < (F n).length), f k = (F n)[k] := by
    intro n k h
    have h' : k < (F (k+1)).length := by have := Fl (k+1); omega
    have e : f k = (F (k+1))[k] := by simp [f, List.getElem?_eq_getElem h']
    rw [e]
    rcases le_total (k+1) n with c | c
    · exact (Fm _ _ c).getElem h'
    · exact ((Fm _ _ c).getElem h).symm
  have rf : ∀ n m, n ≤ (F m).length → res f n = (F m).take n := by
    intro n m h
    apply List.ext_getElem
    · simp [res_len, h]
    · intro k h1 h2
      rw [res_get, List.getElem_take]
      exact fF _ _ _
  refine ⟨f, fun n => ?_, ?_, fun k hk => ?_⟩
  · rw [rf n n (by rw [Fl]; omega)]
    refine ⟨(FA n).1.sublist (List.take_sublist _ _), fun k hk => ?_⟩
    rw [List.getElem_take]; exact (FA n).2 k _
  · rw [rf _ 0 (by rw [F0]), F0, List.take_length]
  · have h1 : k < (F (k - σ.length)).length + 1 := by rw [Fl]; omega
    have hl : (F (k - σ.length)).length = k := by rw [Fl]; omega
    have h2 : k < (F (k - σ.length + 1)).length := by have := Fl (k - σ.length + 1); omega
    have : f k = g (F (k - σ.length)) := by
      rw [fF (k - σ.length + 1) k h2]
      simp only [FS]
      rw [List.getElem_append_right (by omega)]
      simp
    rw [this]; exact (hg _).2

lemma A_stem (x : ℕ → Bool) : IsStem (A x) [] := by
  have nil : [] ∈ A x := ⟨List.nodup_nil, fun k h => by simp at h⟩
  refine ⟨nil, fun σ _ => Or.inr List.nil_prefix, fun t _ ht => ?_⟩
  refine stemmax (A_av x) nil List.prefix_rfl ∅ isOpen_empty (by simp) (fun f h1 _ _ => h1 _)
    ht List.nil_prefix

lemma A_tree (x : ℕ → Bool) : IsTree (A x) := by
  have nil : [] ∈ A x := ⟨List.nodup_nil, fun k h => by simp at h⟩
  refine ⟨⟨[], nil⟩, ?_, ?_, ?_⟩
  · intro σ hσ τ hτ
    refine ⟨hσ.1.sublist hτ.sublist, fun k hk => ?_⟩
    rw [hτ.getElem hk]; exact hσ.2 k _
  · intro σ hσ r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    exact I_sub _ (hσ.2 k hk)
  · intro σ hσ
    obtain ⟨r, h1, h2⟩ := (I_inf (x σ.length.unpair.1) ∅ (by simp)).exists_notMem_finset σ.toFinset
    exact ⟨r, A_app hσ h1.1 (by simpa using h2)⟩

end OMA_H_S

open MeasureTheory Set OMA.S_mo_288884 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_288884.main := by
  refine ⟨fun T ε s V h hs hV hv => prune h hs hV hv, ?_, ?_, ?_⟩
  · intro T s N ⟨ε, h⟩ hs hN
    obtain ⟨U, hNU, hU, hu⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) N ε (by rw [hN]; exact h.1)
    have hv : volume (U ∩ Icc 0 1) < ε := lt_of_le_of_lt (measure_mono inter_subset_left) hu
    have := prune h hs hU hv
    exact ⟨Prune T s U, fun σ h => h.1, ⟨_, this.1⟩, this.2,
      fun σ hσ k hk hsk c => hσ.2 k hk hsk (hNU c)⟩
  · refine ⟨A, fun x => ⟨⟨_, by norm_num, A_tree x, fun σ h => h.1, [], A_stem x, A_av x⟩, A_stem x⟩, ?_⟩
    rintro x y hxy ⟨T, ⟨ε, _, hT, _⟩, hx, hy⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    have long : ∀ n, ∃ σ ∈ T, σ.length = n := by
      intro n
      induction n with
      | zero =>
        obtain ⟨σ, hσ⟩ := hT.nonempty
        exact ⟨[], hT.prefixes σ hσ [] List.nil_prefix, rfl⟩
      | succ n ih =>
        obtain ⟨σ, hσ, hl⟩ := ih
        obtain ⟨r, hr⟩ := hT.extend σ hσ
        exact ⟨_, hr, by simp [hl]⟩
    obtain ⟨σ, hσ, hl⟩ := long (Nat.pair i 0 + 1)
    have h1 := (hx hσ).2 (Nat.pair i 0) (by omega)
    have h2 := (hy hσ).2 (Nat.pair i 0) (by omega)
    rw [Nat.unpair_pair] at h1 h2
    dsimp only at h1 h2
    revert h1 h2 hi
    cases x i <;> cases y i <;> simp [I] <;> intros <;> linarith
  · intro hc
    have : Cardinal.mk ℝ = Cardinal.mk (Cardinal.aleph.{0} 1).ord.ToType := by
      rw [Cardinal.mk_real, hc, Cardinal.mk_toType, Cardinal.card_ord]
    obtain ⟨e⟩ := Cardinal.eq.1 this
    refine ⟨e, fun T ⟨ε, h⟩ a => ?_⟩
    obtain ⟨hε, hT, hnd, s, hs, hA⟩ := h
    have hcount : (Set.Iic a).Countable := by
      have h1 : (Set.Iio a).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
        exact Cardinal.mk_Iio_ord_toType a
      rw [← Set.Iio_insert]; exact h1.insert a
    have hN : volume (e ⁻¹' Set.Iic a) = 0 := (hcount.preimage e.injective).measure_zero _
    obtain ⟨U, hNU, hU, hu⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) _ ε (by rw [hN]; exact hε)
    have hv : volume (U ∩ Icc 0 1) < ε := lt_of_le_of_lt (measure_mono inter_subset_left) hu
    obtain ⟨f, f1, f2, f3⟩ := hA s hs.1 List.prefix_rfl U hU hv
    set σ := res f (s.length+1) with hσdef
    have hσ : σ ∈ T := f1 _
    have hsσ : s <+: σ := by
      have := res_pre f (Nat.le_succ s.length)
      rwa [f2] at this
    have hσl : σ.length = s.length+1 := res_len _ _
    let T' : Set (List ℝ) := {τ | τ ∈ T ∧ (τ <+: σ ∨ σ <+: τ)}
    have hσ' : σ ∈ T' := ⟨hσ, Or.inl List.prefix_rfl⟩
    have path : ∀ g : ℕ → ℝ, (∀ n, res g n ∈ T) → res g σ.length = σ → ∀ n, res g n ∈ T' := by
      intro g g1 g2 n
      refine ⟨g1 n, ?_⟩
      rcases le_total n σ.length with c | c
      · left; have := res_pre g c; rwa [g2] at this
      · right; have := res_pre g c; rwa [g2] at this
    have st : IsStem T' σ := by
      refine ⟨hσ', fun τ h => h.2, fun t ht htc => ?_⟩
      rcases ht.2 with h | h
      · exact h
      exact stemmax hA hσ hsσ ∅ isOpen_empty (by simpa using hε)
        (fun g g1 g2 _ => path g g1 g2 _) htc h
    have hT' : IsTree T' := by
      refine ⟨⟨σ, hσ'⟩, ?_, fun τ h => hT.values τ h.1, ?_⟩
      · intro τ hτ ρ hρ
        refine ⟨hT.prefixes τ hτ.1 ρ hρ, ?_⟩
        rcases hτ.2 with c | c
        · exact Or.inl (hρ.trans c)
        · exact List.prefix_or_prefix_of_prefix hρ c
      · intro τ hτ
        by_cases c : σ <+: τ
        · obtain ⟨r, hr⟩ := hT.extend τ hτ.1
          exact ⟨r, hr, Or.inr (c.trans (List.prefix_append _ _))⟩
        · have h : τ <+: σ := hτ.2.resolve_right c
          have hlt : τ.length < σ.length := by
            refine lt_of_le_of_ne h.length_le (fun e => c ?_)
            rw [h.eq_of_length e]
          have : τ ++ [σ[τ.length]] = σ.take (τ.length+1) := by
            rw [List.take_succ_eq_append_getElem hlt, ← List.prefix_iff_eq_take.1 h]
          have p : τ ++ [σ[τ.length]] <+: σ := this ▸ List.take_prefix _ _
          exact ⟨_, hT.prefixes σ hσ _ p, Or.inl p⟩
    refine ⟨T', fun τ h => h.1, ⟨ε, hε, hT', fun τ h => hnd τ h.1, σ, st, ?_⟩, σ, st,
      s.length, by omega, ?_⟩
    · intro τ hτ c U hU hu
      obtain ⟨g, g1, g2, g3⟩ := hA τ hτ.1 (hsσ.trans c) U hU hu
      refine ⟨g, path g g1 ?_, g2, g3⟩
      have := res_pre g c.length_le
      rw [g2] at this
      exact (List.prefix_of_prefix_length_le this c (by rw [res_len])).eq_of_length (res_len _ _)
    · have : σ[s.length]'(by omega) = f s.length := res_get _ _ _ _
      rw [this]
      by_contra hcon
      exact f3 _ le_rfl (hNU (not_lt.1 hcon))
