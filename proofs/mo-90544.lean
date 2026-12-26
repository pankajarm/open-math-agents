import OMAStatements.S_mo_90544
import Mathlib

noncomputable section
namespace OMA_H_O
open OMA.S_mo_90544
open scoped TensorProduct

variable {k : Type} [Field k] {n : ℕ} {A B : Corners k n}

theorem c2_ext {M : Type} [AddCommGroup M] [Module k M] {i j : Fin n}
    (F G : C₂ A i j →ₗ[k] M)
    (H : ∀ r (x : A.V i r) (y : A.V r j), F (pair A i r j x y) = G (pair A i r j x y)) : F = G := by
  apply LinearMap.pi_ext'
  intro r
  apply TensorProduct.ext'
  intro x y
  exact H r x y

theorem product_pair (L : Maps A B) (i r j : Fin n) (x : A.V i r) (y : A.V r j) :
    product L i j (pair A i r j x y) = B.m i r j (L i r x) (L r j y) := by
  unfold product pair
  rw [LinearMap.sum_apply, Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

theorem mu_pair (i r j : Fin n) (x : A.V i r) (y : A.V r j) :
    μ A i j (pair A i r j x y) = A.m i r j x y := by
  unfold μ pair
  rw [LinearMap.sum_apply, Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

theorem prod_congr (hA : Directed A) (L L' : Maps A B) (i j : Fin n)
    (H : ∀ r, i < r → r < j → L i r = L' i r ∧ L r j = L' r j) :
    product L i j = product L' i j := by
  apply c2_ext
  intro r x y
  rw [product_pair, product_pair]
  by_cases h1 : r ≤ i
  · rw [hA _ _ h1 x]; simp
  by_cases h2 : j ≤ r
  · rw [hA _ _ h2 y]; simp
  obtain ⟨a, b⟩ := H r (not_le.1 h1) (not_le.1 h2)
  rw [a, b]

def Fixed (h : Sections A) (f L : Maps A B) : Prop :=
  ∀ i j, L i j = f i j + (product L i j).comp (h i j)

theorem zero_eq (hA : Directed A) (L L' : Maps A B) (i j : Fin n) (hij : j ≤ i) :
    L i j = L' i j := by
  ext x
  rw [hA i j hij x]; simp

theorem expand_stable (hA : Directed A) (h : Sections A) (f : Maps A B) :
    ∀ d (i j : Fin n), j.val ≤ i.val + d → expand h f d i j = expand h f (d+1) i j := by
  intro d
  induction d with
  | zero => intro i j hij; exact zero_eq hA _ _ i j (Fin.le_def.2 (by omega))
  | succ d ih =>
    intro i j hij
    change f i j + (product (expand h f d) i j).comp (h i j)
      = f i j + (product (expand h f (d+1)) i j).comp (h i j)
    rw [prod_congr hA (expand h f d) (expand h f (d+1)) i j]
    intro r h1 h2
    rw [Fin.lt_def] at h1 h2
    exact ⟨ih i r (by omega), ih r j (by omega)⟩

theorem expand_fixed (hA : Directed A) (h : Sections A) (f : Maps A B) :
    Fixed h f (expand h f n) := by
  intro i j
  exact expand_stable hA h f n i j (by omega)

theorem fixed_unique (hA : Directed A) (h : Sections A) (f L L' : Maps A B)
    (H : Fixed h f L) (H' : Fixed h f L') : L = L' := by
  have key : ∀ d (i j : Fin n), j.val ≤ i.val + d → L i j = L' i j := by
    intro d
    induction d with
    | zero => intro i j hij; exact zero_eq hA _ _ i j (Fin.le_def.2 (by omega))
    | succ d ih =>
      intro i j hij
      rw [H i j, H' i j, prod_congr hA L L' i j]
      intro r h1 h2
      rw [Fin.lt_def] at h1 h2
      exact ⟨ih i r (by omega), ih r j (by omega)⟩
  funext i j
  exact key n i j (by omega)

theorem prod_mu (L : Maps A B)
    (H : ∀ i r j (x : A.V i r) (y : A.V r j),
      L i j (A.m i r j x y) = B.m i r j (L i r x) (L r j y)) (i j : Fin n) (w : C₂ A i j) :
    product L i j w = L i j (μ A i j w) := by
  have : product L i j = (L i j).comp (μ A i j) := by
    apply c2_ext
    intro r x y
    rw [product_pair, LinearMap.comp_apply, mu_pair, H]
  rw [this]; rfl

theorem ext_fixed (h : Sections A) (f L : Maps A B) (H : ExtendsArrows h f L) :
    Fixed h f L := by
  intro i j
  ext x
  have h2 := H.2 i j x
  rw [map_sub, ← prod_mu L H.1] at h2
  rw [LinearMap.add_apply, LinearMap.comp_apply, ← h2]
  simp

theorem bd_ker (i j : Fin n) (w : C₂ A i j) (hw : w ∈ boundaries A i j) : μ A i j w = 0 := by
  obtain ⟨r, s, x, y, z, rfl⟩ := hw
  rw [map_sub, mu_pair, mu_pair, A.assoc, sub_self]

theorem fixed_mu {h : Sections A} (hs : Splits A h) {f L : Maps A B}
    (hf : ∀ i j w, f i j (μ A i j w) = 0) (H : Fixed h f L) (i j : Fin n)
    (hk : ∀ w, μ A i j w = 0 → product L i j w = 0) (w : C₂ A i j) :
    L i j (μ A i j w) = product L i j w := by
  have e := hk (h i j (μ A i j w) - w) (by rw [map_sub, hs, sub_self])
  rw [map_sub, sub_eq_zero] at e
  rw [H i j, LinearMap.add_apply, LinearMap.comp_apply, hf, zero_add, e]

theorem pair_zero_left (i r j : Fin n) (y : A.V r j) : pair A i r j 0 y = 0 := by
  simp [pair]
theorem pair_zero_right (i r j : Fin n) (x : A.V i r) : pair A i r j x 0 = 0 := by
  simp [pair]

theorem ker_vanish (hA : Directed A) {h : Sections A} (hs : Splits A h) {f L : Maps A B}
    (hf : ∀ i j w, f i j (μ A i j w) = 0) (H : Fixed h f L) (Z : Choices A)
    (hZ : Generates A Z) (hz : ∀ i j, ∀ z ∈ Z i j, product L i j z = 0) :
    ∀ d (i j : Fin n), j.val ≤ i.val + d → ∀ w, μ A i j w = 0 → product L i j w = 0 := by
  have red : ∀ i j : Fin n, (∀ w ∈ boundaries A i j, product L i j w = 0) →
      ∀ w, μ A i j w = 0 → product L i j w = 0 := by
    intro i j hb w hw
    have hw' : w ∈ Submodule.span k (Z i j ∪ boundaries A i j) := by
      rw [hZ i j]; exact hw
    have hle : Submodule.span k (Z i j ∪ boundaries A i j) ≤ (product L i j).ker := by
      rw [Submodule.span_le]
      rintro v (hv | hv)
      · exact hz i j v hv
      · exact hb v hv
    exact hle hw'
  intro d
  induction d with
  | zero =>
    intro i j hij
    apply red
    rintro w ⟨r, s, x, y, z, rfl⟩
    by_cases h1 : r ≤ i
    · rw [hA _ _ h1 x]; simp [pair_zero_left]
    by_cases h2 : j ≤ s
    · rw [hA _ _ h2 z]; simp [pair_zero_right]
    rw [Fin.le_def] at h1 h2
    rw [hA r s (Fin.le_def.2 (by omega)) y]; simp [pair_zero_left, pair_zero_right]
  | succ d ih =>
    intro i j hij
    apply red
    rintro w ⟨r, s, x, y, z, rfl⟩
    by_cases h1 : r ≤ i
    · rw [hA _ _ h1 x]; simp [pair_zero_left]
    by_cases h2 : j ≤ s
    · rw [hA _ _ h2 z]; simp [pair_zero_right]
    rw [Fin.le_def] at h1 h2
    have e1 := fixed_mu hs hf H i s (ih i s (by omega)) (pair A i r s x y)
    have e2 := fixed_mu hs hf H r j (ih r j (by omega)) (pair A r s j y z)
    rw [mu_pair, product_pair] at e1 e2
    rw [map_sub, product_pair, product_pair, e1, e2, B.assoc, sub_self]

def Sp (Z : Choices A) (i j : Fin n) : Submodule k (C₂ A i j) :=
  Submodule.span k (Z i j ∪ boundaries A i j)

def mm (Z : Choices A) (i r j : Fin n) :
    (A.V i r × (C₂ A i r ⧸ Sp Z i r)) →ₗ[k] (A.V r j × (C₂ A r j ⧸ Sp Z r j)) →ₗ[k]
      (A.V i j × (C₂ A i j ⧸ Sp Z i j)) :=
  ((TensorProduct.mk k (A.V i r) (A.V r j)).compr₂
    (((μ A i j).prod (Sp Z i j).mkQ).comp
      (LinearMap.single k (fun r => A.V i r ⊗[k] A.V r j) r))).compl₁₂
    (LinearMap.fst k _ _) (LinearMap.fst k _ _)

theorem mm_apply (Z : Choices A) (i r j : Fin n) (p : A.V i r × (C₂ A i r ⧸ Sp Z i r))
    (q : A.V r j × (C₂ A r j ⧸ Sp Z r j)) :
    mm Z i r j p q = (A.m i r j p.1 q.1, (Sp Z i j).mkQ (pair A i r j p.1 q.1)) := by
  rw [← mu_pair]; rfl

def TT (Z : Choices A) : Corners k n where
  V i j := ModuleCat.of k (A.V i j × (C₂ A i j ⧸ Sp Z i j))
  m i r j := mm Z i r j
  assoc := by
    intro i r s j x y z
    change mm Z i s j (mm Z i r s x y) z = mm Z i r j x (mm Z r s j y z)
    rw [mm_apply, mm_apply, mm_apply, mm_apply]
    refine Prod.ext (A.assoc i r s j _ _ _) ?_
    change (Sp Z i j).mkQ _ = (Sp Z i j).mkQ _
    rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ?_))
    exact ⟨r, s, x.1, y.1, z.1, rfl⟩

def pr (h : Sections A) : Maps A A := fun i j => LinearMap.id - (μ A i j).comp (h i j)

theorem pr_mu {h : Sections A} (hs : Splits A h) (i j : Fin n) (w : C₂ A i j) :
    pr h i j (μ A i j w) = 0 := by
  simp [pr, hs i j w]

def idm : Maps A A := fun _ _ => LinearMap.id

theorem prod_id (i j : Fin n) : product (idm (A := A)) i j = μ A i j := by
  apply c2_ext
  intro r x y
  rw [product_pair, mu_pair]; rfl

theorem id_fixed (h : Sections A) : Fixed h (pr h) idm := by
  intro i j
  rw [prod_id]; simp [pr, idm]

def lf (h : Sections A) (Z : Choices A) : Maps A (TT Z) :=
  fun i j => (LinearMap.inl k (A.V i j) (C₂ A i j ⧸ Sp Z i j)).comp (pr h i j)

def fs (Z : Choices A) (i j : Fin n) : (TT Z).V i j →ₗ[k] A.V i j :=
  LinearMap.fst k (A.V i j) (C₂ A i j ⧸ Sp Z i j)

theorem prod_TT (Z : Choices A) (L : Maps A (TT Z))
    (H : ∀ i j x, fs Z i j (L i j x) = x) (i j : Fin n) (w : C₂ A i j) :
    product L i j w = ((μ A i j w, (Sp Z i j).mkQ w) : A.V i j × (C₂ A i j ⧸ Sp Z i j)) := by
  have : product L i j = (μ A i j).prod (Sp Z i j).mkQ := by
    apply c2_ext (M := A.V i j × (C₂ A i j ⧸ Sp Z i j))
    intro r x y
    refine (product_pair L i r j x y).trans ?_
    refine (mm_apply Z i r j _ _).trans ?_
    have a : (L i r x).1 = x := H i r x
    have b : (L r j y).1 = y := H r j y
    rw [a, b, ← mu_pair]; rfl
  rw [this]; rfl

theorem fs_id (hA : Directed A) (h : Sections A) (Z : Choices A) (L : Maps A (TT Z))
    (H : Fixed h (lf h Z) L) (i j : Fin n) (x : A.V i j) : fs Z i j (L i j x) = x := by
  let L' : Maps A A := fun i j => (fs Z i j).comp (L i j)
  have hp : ∀ i j, product L' i j = (fs Z i j).comp (product L i j) := by
    intro i j
    apply c2_ext
    intro r x y
    refine (product_pair L' i r j x y).trans ?_
    change _ = fs Z i j (product L i j (pair A i r j x y))
    rw [product_pair L i r j x y]
    exact (congrArg Prod.fst (mm_apply Z i r j (L i r x) (L r j y))).symm
  have : Fixed h (pr h) L' := by
    intro i j
    rw [hp]
    ext x
    change fs Z i j (L i j x) = _
    rw [H i j, LinearMap.add_apply, map_add]
    rfl
  have e := fixed_unique hA h (pr h) L' idm this (id_fixed h)
  exact LinearMap.congr_fun (congrFun (congrFun e i) j) x

theorem exists_split (A : Corners k n) : ∃ h : Sections A, Splits A h := by
  have : ∀ i j, ∃ g : A.V i j →ₗ[k] C₂ A i j, ∀ w, μ A i j (g (μ A i j w)) = μ A i j w := by
    intro i j
    obtain ⟨g, hg⟩ := (μ A i j).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
    refine ⟨g', fun w => ?_⟩
    have e1 := LinearMap.congr_fun hg' ((μ A i j).rangeRestrict w)
    have e2 := congrArg Subtype.val (LinearMap.congr_fun hg ((μ A i j).rangeRestrict w))
    have e3 : g' (μ A i j w) = g ((μ A i j).rangeRestrict w) := e1
    rw [e3]; exact e2
  choose h hh using this
  exact ⟨h, hh⟩

theorem fwd (hA : Directed A) (h : Sections A) (hs : Splits A h) (Z : Choices A)
    (P : Presents h Z) : Generates A Z := by
  have hZ : ∀ i j, ∀ z ∈ Z i j, μ A i j z = 0 := by
    have e : expand h (pr h) n = idm :=
      fixed_unique hA h (pr h) _ _ (expand_fixed hA h _) (id_fixed h)
    have := (P A (pr h) (pr_mu hs)).2 ⟨idm, ⟨fun _ _ _ _ _ => rfl, fun i j x => by
      simp [idm, pr]⟩, fun L hL => fixed_unique hA h (pr h) _ _ (ext_fixed h _ _ hL) (id_fixed h)⟩
    intro i j z hz
    have t := this i j z hz
    rwa [e, prod_id] at t
  have hf : ∀ i j w, lf h Z i j (μ A i j w) = 0 := by
    intro i j w
    change (LinearMap.inl k (A.V i j) (C₂ A i j ⧸ Sp Z i j)) (pr h i j (μ A i j w)) = 0
    rw [pr_mu hs, map_zero]
  obtain ⟨L, hL, -⟩ := (P (TT Z) (lf h Z) hf).1 (by
    intro i j z hz
    rw [prod_TT Z _ (fs_id hA h Z _ (expand_fixed hA h _)), hZ i j z hz]
    have : (Sp Z i j).mkQ z = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl hz))
    rw [this]; rfl)
  intro i j
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v (hv | hv)
    · exact hZ i j v hv
    · exact bd_ker i j v hv
  · intro w hw
    have hw' : μ A i j w = 0 := hw
    have e := prod_mu L hL.1 i j w
    rw [prod_TT Z L (fs_id hA h Z L (ext_fixed h _ _ hL)), hw', map_zero] at e
    have e2 : (Sp Z i j).mkQ w = 0 := congrArg Prod.snd e
    exact (Submodule.Quotient.mk_eq_zero _).1 e2

theorem bwd (hA : Directed A) (h : Sections A) (hs : Splits A h) (Z : Choices A)
    (G : Generates A Z) : Presents h Z := by
  intro T f hf
  have F := expand_fixed hA h f
  constructor
  · intro hz
    have K := fun i j : Fin n => ker_vanish hA hs hf F Z G hz n i j (by omega)
    have M := fun i j : Fin n => fixed_mu hs hf F i j (K i j)
    refine ⟨expand h f n, ⟨?_, ?_⟩, fun L hL =>
      fixed_unique hA h f _ _ (ext_fixed h f L hL) F⟩
    · intro i r j x y
      rw [← mu_pair, M, product_pair]
    · intro i j x
      rw [map_sub, M]
      have := LinearMap.congr_fun (F i j) x
      rw [LinearMap.add_apply, LinearMap.comp_apply] at this
      rw [sub_eq_iff_eq_add]; exact this
  · rintro ⟨L, hL, -⟩ i j z hz
    rw [fixed_unique hA h f _ _ F (ext_fixed h f L hL), prod_mu L hL.1]
    have : z ∈ (μ A i j).ker := by
      rw [← G i j]; exact Submodule.subset_span (Or.inl hz)
    rw [LinearMap.mem_ker.1 this, map_zero]

end OMA_H_O
end

theorem OMA.solution : type_of% @OMA.S_mo_90544.main := by
  intro k _ n A hA
  exact ⟨OMA_H_O.exists_split A, fun h hs Z =>
    ⟨OMA_H_O.fwd hA h hs Z, OMA_H_O.bwd hA h hs Z⟩⟩
