import OMAStatements.S_arxiv_2106_08716_c2
import Mathlib

namespace SchW
open OMA.S_arxiv_2106_08716_c2

lemma mem_tr {K : Type} [Field K] {n : ℕ} {s : Equiv.Perm (Fin n)} {c : ℕ} {x : Fin n → K} :
    x ∈ OMA.S_arxiv_2106_08716_c2.translate K n s c ↔ ∀ j : Fin n, n - c ≤ j → x (s j) = 0 := by
  unfold OMA.S_arxiv_2106_08716_c2.translate
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩ j hj
    have := hy j hj
    simpa [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] using this
  · intro h
    refine ⟨fun j => x (s j), h, ?_⟩
    ext j
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- Disjoint coordinate sets of the right sizes, as images of the last positions. -/
lemma perms (n r : ℕ) (c : Fin r → ℕ) (h : ∑ i, c i ≤ n) : ∃ (S : Fin r → Finset (Fin n)) (s : Fin r → Equiv.Perm (Fin n)),
    (∀ i j x, x ∈ S i → x ∈ S j → i = j) ∧ (∀ i, (S i).card = c i) ∧ ∀ (i : Fin r) (x : Fin n), (n - c i ≤ (x : ℕ) ↔ s i x ∈ S i) := by
  classical
  obtain ⟨e⟩ : Nonempty ((Σ i, Fin (c i)) ↪ Fin n) := by
    apply Function.Embedding.nonempty_of_card_le; simpa using h
  let S : Fin r → Finset (Fin n) := fun i => Finset.univ.image fun t : Fin (c i) => e ⟨i, t⟩
  have hc : ∀ i, (S i).card = c i := by
    intro i
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; simpa using e.injective hab
  have hs : ∀ i, ∃ s : Equiv.Perm (Fin n), ∀ x : Fin n, (n - c i ≤ (x : ℕ) ↔ s x ∈ S i) := by
    intro i
    have hi : c i ≤ n := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
    have hcard : Fintype.card {x : Fin n // n - c i ≤ (x : ℕ)} = Fintype.card {x : Fin n // x ∈ S i} := by
      rw [Fintype.card_coe, hc, Fintype.card_subtype]
      have h1 := Fin.card_filter_val_lt (n := n) (m := n - c i)
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun x => (x : ℕ) < n - c i)
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h2
      omega
    let f := Fintype.equivOfCardEq hcard
    refine ⟨f.extendSubtype, fun x => ⟨fun hx => f.extendSubtype_mem x hx, fun hx => ?_⟩⟩
    by_contra hx'
    exact f.extendSubtype_not_mem x hx' hx
  choose s hs using hs
  refine ⟨S, s, ?_, hc, hs⟩
  intro i j x hi hj
  obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hi
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hj
  exact (Sigma.ext_iff.1 (e.injective (ha.trans hb.symm))).1

end SchW

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08716_c2.main := by
  classical
  intro K _ n r c h
  obtain ⟨S, s, hd, hc, hs⟩ := SchW.perms n r c h
  have mem : ∀ i (x : Fin n → K), x ∈ OMA.S_arxiv_2106_08716_c2.translate K n (s i) (c i) ↔ ∀ j ∈ S i, x j = 0 := by
    intro i x
    rw [SchW.mem_tr]
    constructor
    · intro hx j hj
      have := hx ((s i).symm j) ((hs i _).2 (by simpa using hj))
      simpa using this
    · intro hx j hj
      exact hx _ ((hs i j).1 hj)
  let T := Finset.univ.biUnion S
  have hT : T.card = ∑ i, c i := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ => hc i
    · intro i _ j _ hij
      exact Finset.disjoint_left.2 fun x hx hx' => hij (hd i j x hx hx')
  have hfr : Module.finrank K
      (⨅ i, OMA.S_arxiv_2106_08716_c2.translate K n (s i) (c i) : Submodule K (Fin n → K)) = n - ∑ i, c i := by
    have e : (⨅ i, OMA.S_arxiv_2106_08716_c2.translate K n (s i) (c i) : Submodule K (Fin n → K)) =
        ⨅ i ∈ (T : Set (Fin n)), LinearMap.ker (LinearMap.proj i : (Fin n → K) →ₗ[K] K) := by
      ext x
      simp only [Submodule.mem_iInf, mem, LinearMap.mem_ker, LinearMap.proj_apply, Finset.mem_coe]
      constructor
      · intro hx j hj
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hj
        exact hx i j hi
      · intro hx i j hj
        exact hx j (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hj⟩)
    rw [e]
    have f := LinearMap.iInfKerProjEquiv K (fun _ : Fin n => K) (I := (↑(Tᶜ) : Set (Fin n))) (J := (T : Set (Fin n)))
      (by rw [Finset.disjoint_coe]; exact disjoint_compl_left) (by intro x _; by_cases hx : x ∈ T <;> simp [hx])
    rw [f.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [Finset.card_compl, hT, Fintype.card_fin]
  refine ⟨s, ?_, hfr, ?_⟩
  · intro q
    choose v hv using fun i => Submodule.mkQ_surjective _ (q i)
    refine ⟨fun j => if hj : ∃ i, j ∈ S i then v hj.choose j else 0, ?_⟩
    ext1 i
    rw [LinearMap.pi_apply, ← hv i, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem]
    intro j hj
    have hx : ∃ i, j ∈ S i := ⟨i, hj⟩
    have : hx.choose = i := hd _ _ j hx.choose_spec hj
    simp only [Pi.sub_apply, hx, dif_pos, this, sub_self]
  · intro h1
    have h2 : Module.finrank K
      (⨅ i, OMA.S_arxiv_2106_08716_c2.translate K n (s i) (c i) : Submodule K (Fin n → K)) = 1 := by rw [hfr]; omega
    refine ⟨Projectivization.mk'' _ h2, ?_, ?_⟩
    · intro i
      rw [Projectivization.submodule_mk'']
      exact iInf_le _ i
    · intro p hp
      apply Projectivization.submodule_injective
      rw [Projectivization.submodule_mk'']
      exact Submodule.eq_of_le_of_finrank_eq (le_iInf hp) (by rw [h2, Projectivization.finrank_submodule])
