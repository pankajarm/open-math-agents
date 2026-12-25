import OMAStatements.S_mo_288594
import Mathlib

namespace OMA_H_S
open OMA.S_mo_288594 Cardinal

lemma mono {κ lam lam' μ : Cardinal.{0}} (h : lam ≤ lam') (H : SqArrow κ lam' μ) : SqArrow κ lam μ := by
  intro f
  have h' : #lam.out ≤ #lam'.out := by simpa using h
  obtain ⟨e⟩ := h'
  obtain ⟨S, hS, hc⟩ := H (fun s => e (f s))
  refine ⟨S, hS, ?_⟩
  have : (fun s => e (f s)) '' {s : Finset κ.out | (s : Set κ.out) ⊆ S} = e '' (f '' {s | (s : Set κ.out) ⊆ S}) := by
    rw [Set.image_image]
  rw [this, mk_image_eq e.injective] at hc
  exact hc

lemma p0 : P 0 := by
  intro f
  refine ⟨Set.univ, by simp, ?_⟩
  refine lt_of_le_of_lt (mk_set_le _) ?_
  rw [mk_out]
  simp

lemma step (n : ℕ) (hq : Q n) (hp : P n) : P (n+1) := by
  classical
  intro f
  obtain ⟨H, hH, hc⟩ := hq f
  let I := f '' {s : Finset alephω.out | (s : Set alephω.out) ⊆ H}
  have hI : #I ≤ #(aleph n).out := by
    rw [mk_out]
    have h2 : (aleph ((n+1 : ℕ) : Ordinal) : Cardinal.{0}) = Order.succ (aleph (n : Ordinal)) := by
      rw [succ_aleph, Nat.cast_succ]
    have hc' : #I < Order.succ (aleph (n : Ordinal) : Cardinal.{0}) := lt_of_lt_of_eq hc h2
    exact Order.lt_succ_iff.1 hc'
  obtain ⟨e⟩ := hI
  have hH' : #alephω.out = #H := by rw [hH, mk_out]
  obtain ⟨φ⟩ := Cardinal.eq.1 hH'
  let ψ : alephω.out ↪ alephω.out := φ.toEmbedding.trans (Function.Embedding.subtype _)
  have mem : ∀ s : Finset alephω.out, f (s.map ψ) ∈ I := by
    intro s
    refine ⟨_, ?_, rfl⟩
    intro x hx
    simp only [Finset.coe_map, Set.mem_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact (φ y).2
  obtain ⟨K, hK, hKc⟩ := hp (fun s => e ⟨f (s.map ψ), mem s⟩)
  refine ⟨ψ '' K, by rw [mk_image_eq ψ.injective, hK], ?_⟩
  let J := (fun s => e ⟨f (s.map ψ), mem s⟩) '' {s : Finset alephω.out | (s : Set alephω.out) ⊆ K}
  have : #(f '' {s : Finset alephω.out | (s : Set alephω.out) ⊆ ψ '' K}) ≤ #J := by
    have key : ∀ y ∈ f '' {s : Finset alephω.out | (s : Set alephω.out) ⊆ ψ '' K}, ∃ h : y ∈ I, e ⟨y, h⟩ ∈ J := by
      rintro y ⟨s, hs, rfl⟩
      let t := s.preimage ψ ψ.injective.injOn
      have ht : t.map ψ = s := by
        ext x
        simp only [t, Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hx
          obtain ⟨a, _, rfl⟩ := hs hx
          exact ⟨a, hx, rfl⟩
      have htK : (t : Set alephω.out) ⊆ K := by
        intro a ha
        have ha' : ψ a ∈ s := by simpa [t] using ha
        obtain ⟨b, hb, hab⟩ := hs ha'
        rwa [← ψ.injective hab]
      have hm := mem t
      rw [ht] at hm
      refine ⟨hm, t, htK, ?_⟩
      exact congrArg e (Subtype.ext (congrArg f ht))
    refine mk_le_of_injective (f := fun y => (⟨e ⟨y.1, (key y.1 y.2).1⟩, (key y.1 y.2).2⟩ : J)) ?_
    intro a b hab
    have := e.injective (Subtype.ext_iff.1 hab)
    exact Subtype.ext (Subtype.ext_iff.1 this :)
  exact lt_of_le_of_lt this hKc

lemma pq (n : ℕ) : P n ↔ ∀ i < n, Q i := by
  constructor
  · intro hp i hi f
    have h1 : (aleph ((i+1 : ℕ) : Ordinal) : Cardinal.{0}) ≤ aleph n := by
      apply aleph_le_aleph.2
      exact_mod_cast hi
    obtain ⟨H, hH, hc⟩ := mono h1 hp f
    refine ⟨H, hH, lt_of_lt_of_le hc ?_⟩
    apply aleph_le_aleph.2
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le i))
  · induction n with
    | zero => intro _; simpa using p0
    | succ n ih =>
      intro h
      exact step n (h n (Nat.lt_succ_self n)) (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))

lemma row : Rowbottom alephω ↔ ∀ n, P n := by
  have lt : ∀ n : ℕ, (aleph n : Cardinal.{0}) < alephω := fun n =>
    aleph_lt_aleph.2 (Ordinal.nat_lt_omega0 n)
  constructor
  · intro h n
    exact h.2 _ (lt n)
  · intro h
    refine ⟨lt_of_le_of_lt (by simp) (lt 0), ?_⟩
    intro lam hl
    have : ∃ n : ℕ, lam ≤ aleph n := by
      by_contra hc
      push Not at hc
      have : alephω ≤ lam := by
        unfold alephω
        rw [aleph_limit Ordinal.isSuccLimit_omega0]
        apply ciSup_le'
        rintro ⟨o, ho⟩
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ho
        exact (hc n).le
      exact absurd hl (not_lt.2 this)
    obtain ⟨n, hn⟩ := this
    exact mono hn (h n)

lemma jon (n : ℕ) (hq : Q n) : Jonsson alephω := by
  classical
  intro f
  have h1 : #(aleph (n+1 : ℕ)).out ≤ #alephω.out := by
    rw [mk_out, mk_out]
    exact aleph_le_aleph.2 (Ordinal.nat_lt_omega0 (n+1)).le
  obtain ⟨e⟩ := h1
  have ne : Nonempty (aleph (n+1 : ℕ)).out := by
    rw [← mk_ne_zero_iff, mk_out]
    exact (aleph_pos _).ne'
  obtain ⟨d⟩ := ne
  let g : Finset alephω.out → (aleph (n+1 : ℕ)).out := fun s =>
    if h : ∃ c, e c = f s then h.choose else d
  obtain ⟨H, hH, hc⟩ := hq g
  refine ⟨H, hH, ?_⟩
  have : ∃ c, c ∉ g '' {s : Finset alephω.out | (s : Set alephω.out) ⊆ H} := by
    by_contra h
    push Not at h
    rw [Set.eq_univ_of_forall h, mk_univ, mk_out] at hc
    exact lt_irrefl _ hc
  obtain ⟨c, hcn⟩ := this
  intro hu
  have hm : e c ∈ f '' {s : Finset alephω.out | (s : Set alephω.out) ⊆ H} := by
    rw [hu]; trivial
  obtain ⟨s, hs, hfs⟩ := hm
  apply hcn
  refine ⟨s, hs, ?_⟩
  have h : ∃ c, e c = f s := ⟨c, hfs.symm⟩
  simp only [g, dif_pos h]
  exact e.injective (h.choose_spec.trans hfs)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_288594.main := by
  classical
  open OMA.S_mo_288594 OMA_H_S in
  have allQ : (∀ n, P n) ↔ ∀ n, Q n :=
    ⟨fun h n => (pq (n+1)).1 (h _) n (Nat.lt_succ_self n), fun h n => (pq n).2 (fun i _ => h i)⟩
  open OMA.S_mo_288594 OMA_H_S in
  have down : ∀ n, P (n+1) → P n := fun n h =>
    (pq n).2 (fun i hi => (pq (n+1)).1 h i (Nat.lt_succ_of_lt hi))
  refine ⟨⟨OMA_H_S.p0, down⟩, OMA_H_S.pq, ⟨OMA_H_S.row, OMA_H_S.row.trans allQ⟩, ?_, ⟨OMA_H_S.jon, ?_, ?_⟩, ?_⟩
  · intro h
    have ex : ∃ n, ¬ OMA.S_mo_288594.Q n := by
      by_contra hc
      push Not at hc
      exact h ((OMA_H_S.row.trans allQ).2 hc)
    have m := Nat.sInf_mem (s := {n | ¬ OMA.S_mo_288594.Q n}) ex
    set k := sInf {n | ¬ OMA.S_mo_288594.Q n} with hk
    have hm : k + 1 ∈ {n | ¬ OMA.S_mo_288594.P n} := fun hp =>
      m ((OMA_H_S.pq (k+1)).1 hp k (Nat.lt_succ_self k))
    unfold OMA.S_mo_288594.RW
    apply le_antisymm (Nat.sInf_le hm)
    apply le_csInf ⟨_, hm⟩
    intro j hj
    by_contra hlt
    apply hj
    refine (OMA_H_S.pq j).2 (fun i hi => ?_)
    have : i < k := by omega
    have := Nat.notMem_of_lt_sInf (hk ▸ this)
    simpa using this
  · intro h
    have : 1 ∉ {n | ¬ OMA.S_mo_288594.P n} := Nat.notMem_of_lt_sInf h
    have h1 : OMA.S_mo_288594.P 1 := by simpa using this
    exact OMA_H_S.jon 0 ((OMA_H_S.pq 1).1 h1 0 Nat.one_pos)
  · intro h
    have hm : 1 ∈ {n | ¬ OMA.S_mo_288594.P n} := fun hp =>
      h (OMA_H_S.jon 0 ((OMA_H_S.pq 1).1 hp 0 Nat.one_pos))
    unfold OMA.S_mo_288594.RW
    apply le_antisymm (Nat.sInf_le hm)
    apply le_csInf ⟨_, hm⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact absurd OMA_H_S.p0 hj
    · exact hp
  · intro n
    constructor
    · intro hh hq i _
      exact (OMA_H_S.row.trans allQ).1 (hh ((OMA_H_S.pq n).2 hq)) i
    · intro hh hp
      have hq := (OMA_H_S.pq n).1 hp
      refine (OMA_H_S.row.trans allQ).2 (fun i => ?_)
      rcases lt_or_ge i n with h | h
      · exact hq i h
      · exact hh hq i h
