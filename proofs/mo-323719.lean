import OMAStatements.S_mo_323719
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_323719

namespace OMA.P323719

/-- The unique vertex map into Δ⁰. -/
def pt0 (n : ℕ) : Fin (n + 1) →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- Read a simplex of Δ¹ as an order map. -/
abbrev dv {n : ℕ} (a : (deltaSimplex 1).obj n) : Fin (n + 1) →o Fin 2 := a

lemma pt0_eq {n : ℕ} (x : Fin (n + 1) →o Fin 1) : x = pt0 n :=
  OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)

lemma oh1_ext {k : ℕ} {f g : Fin 1 →o Fin k} (h : f 0 = g 0) : f = g :=
  OrderHom.ext _ _ (funext fun i => by rw [Subsingleton.elim i 0]; exact h)

/-- The vertex of Δ⁰ in degree n. -/
def vtx (n : ℕ) : (deltaSimplex 0).obj n := pt0 n

/-- The identity 1-simplex of Δ¹. -/
def did1 : (deltaSimplex 1).obj 1 := (OrderHom.id : Fin 2 →o Fin 2)

lemma vtx_eq {n : ℕ} (x : (deltaSimplex 0).obj n) : x = vtx n := pt0_eq x

/-- Elementary homotopies between maps out of Δ⁰ are edges. -/
theorem elem_d0_iff {Y : OMA.S_mo_323719.SSet} (f g : SSetHom (deltaSimplex 0) Y) :
    ElemSimplicialHomotopy f g ↔ ∃ e : Y.obj 1,
      Y.map (constZero 0) e = f.app 0 (vtx 0) ∧ Y.map (constOne 0) e = g.app 0 (vtx 0) := by
  constructor
  · rintro ⟨H, h0, h1⟩
    exact ⟨H.app 1 (vtx 1, did1), (H.naturality (constZero 0) (vtx 1, did1)).symm.trans (h0 0 (vtx 0)),
      (H.naturality (constOne 0) (vtx 1, did1)).symm.trans (h1 0 (vtx 0))⟩
  · rintro ⟨e, he0, he1⟩
    refine ⟨⟨fun n p => Y.map p.2 e, fun θ p => Y.map_comp θ p.2 e⟩, ?_, ?_⟩
    · intro n x
      calc Y.map (constZero n) e = Y.map (pt0 n) (Y.map (constZero 0) e) :=
            Y.map_comp (pt0 n) (constZero 0) e
        _ = Y.map (pt0 n) (f.app 0 (vtx 0)) := by rw [he0]
        _ = f.app n ((deltaSimplex 0).map (pt0 n) (vtx 0)) := (f.naturality _ _).symm
        _ = f.app n x := by rw [vtx_eq x, vtx_eq ((deltaSimplex 0).map (pt0 n) (vtx 0))]
    · intro n x
      calc Y.map (constOne n) e = Y.map (pt0 n) (Y.map (constOne 0) e) :=
            Y.map_comp (pt0 n) (constOne 0) e
        _ = Y.map (pt0 n) (g.app 0 (vtx 0)) := by rw [he1]
        _ = g.app n ((deltaSimplex 0).map (pt0 n) (vtx 0)) := (g.naturality _ _).symm
        _ = g.app n x := by rw [vtx_eq x, vtx_eq ((deltaSimplex 0).map (pt0 n) (vtx 0))]

/-! ### Symmetric simplicial sets -/

section sym

variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {K : SimplicialComplex V} {L : SimplicialComplex W}

/-- The homotopy built from a contiguity. -/
def homOfContig (φ ψ : SimplicialMap K L) (h : AreContiguous φ ψ) :
    SSetHom (ssetProd (symSSet K) (deltaSimplex 1)) (symSSet L) where
  app n p := ⟨fun i => if (dv p.2 i).val = 0 then φ.toFun (p.1.1 i) else ψ.toFun (p.1.1 i), by
    apply L.down_closed (h _ p.1.2)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨p.1.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨p.1.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
    · exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩⟩
  naturality _ _ := Subtype.ext rfl

theorem elem_of_contig (φ ψ : SimplicialMap K L) (h : AreContiguous φ ψ) :
    ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) :=
  ⟨homOfContig φ ψ h, fun _ _ => Subtype.ext (funext fun _ => rfl),
    fun _ _ => Subtype.ext (funext fun _ => rfl)⟩

lemma exists_enum (σ : Finset V) (h : σ.Nonempty) :
    ∃ n, ∃ v : Fin (n + 1) → V, Finset.univ.image v = σ := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr h)
  refine ⟨n, fun i => (σ.equivFin.symm (Fin.cast hn.symm i)).1, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (σ.equivFin.symm _).2
  · intro hx
    exact Finset.mem_image.mpr ⟨Fin.cast hn (σ.equivFin ⟨x, hx⟩), Finset.mem_univ _, by simp⟩

theorem contig_of_elem (φ ψ : SimplicialMap K L)
    (hH : ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ)) : AreContiguous φ ψ := by
  obtain ⟨H, h0, h1⟩ := hH
  intro σ hσ
  obtain ⟨n, v, hv⟩ := exists_enum σ (K.nonempty_of_mem hσ)
  have hvs : K.simplices (Finset.univ.image v) := by rw [hv]; exact hσ
  let w : Fin (2 * n + 1 + 1) → V := fun i => v ⟨i.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hw : Finset.univ.image w = σ := by
    rw [← hv]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      simp only [w, Nat.mod_eq_of_lt i.isLt]
  have hsimp : K.simplices (Finset.univ.image w) := by rw [hw]; exact hσ
  let α : Fin (2 * n + 1 + 1) →o Fin 2 := ⟨fun i => if i.val < n + 1 then 0 else 1, by
    intro a b hab
    simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · decide
    · exfalso; rw [Fin.le_def] at hab; omega
    · exact le_rfl⟩
  let u := H.app (2 * n + 1) (⟨w, hsimp⟩, α)
  have key0 : ∀ i : Fin (n + 1), φ.toFun (v i) ∈ Finset.univ.image u.1 := by
    intro i
    let θ : Fin (n + 1) →o Fin (2 * n + 1 + 1) := ⟨fun j => ⟨j.val, by omega⟩, fun a b h => h⟩
    have hn := H.naturality θ (⟨w, hsimp⟩, α)
    have e1 : (ssetProd (symSSet K) (deltaSimplex 1)).map θ (⟨w, hsimp⟩, α) =
        (⟨v, hvs⟩, constZero n) := by
      refine Prod.ext (Subtype.ext (funext fun j => ?_)) (OrderHom.ext _ _ (funext fun j => ?_))
      · show v ⟨j.val % (n + 1), _⟩ = v j
        exact congrArg v (Fin.ext (show j.val % (n + 1) = j.val from Nat.mod_eq_of_lt j.isLt))
      · show (if j.val < n + 1 then (0 : Fin 2) else 1) = ⟨0, by decide⟩
        rw [if_pos j.isLt]
        rfl
    have hn2 := (h0 n ⟨v, hvs⟩).symm.trans ((congrArg (H.app n) e1).symm.trans hn)
    have := congrArg (fun z => z.1 i) hn2
    exact Finset.mem_image.mpr ⟨θ i, Finset.mem_univ _, this.symm⟩
  have key1 : ∀ i : Fin (n + 1), ψ.toFun (v i) ∈ Finset.univ.image u.1 := by
    intro i
    let θ : Fin (n + 1) →o Fin (2 * n + 1 + 1) :=
      ⟨fun j => ⟨j.val + (n + 1), by omega⟩, fun a b h => by
        rw [Fin.le_def] at h ⊢; simp only; omega⟩
    have hn := H.naturality θ (⟨w, hsimp⟩, α)
    have e1 : (ssetProd (symSSet K) (deltaSimplex 1)).map θ (⟨w, hsimp⟩, α) =
        (⟨v, hvs⟩, constOne n) := by
      refine Prod.ext (Subtype.ext (funext fun j => ?_)) (OrderHom.ext _ _ (funext fun j => ?_))
      · show v ⟨(j.val + (n + 1)) % (n + 1), _⟩ = v j
        exact congrArg v (Fin.ext (show (j.val + (n + 1)) % (n + 1) = j.val by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]))
      · show (if j.val + (n + 1) < n + 1 then (0 : Fin 2) else 1) = ⟨1, by decide⟩
        rw [if_neg (by omega)]
        rfl
    have hn2 := (h1 n ⟨v, hvs⟩).symm.trans ((congrArg (H.app n) e1).symm.trans hn)
    have := congrArg (fun z => z.1 i) hn2
    exact Finset.mem_image.mpr ⟨θ i, Finset.mem_univ _, this.symm⟩
  apply L.down_closed u.2
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [← hv] at hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact key0 i
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [← hv] at hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact key1 i
  · obtain ⟨y, hy⟩ := K.nonempty_of_mem hσ
    exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)⟩

theorem contig_iff (φ ψ : SimplicialMap K L) :
    AreContiguous φ ψ ↔ ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) :=
  ⟨elem_of_contig φ ψ, contig_of_elem φ ψ⟩

end sym

/-! ### Ordered simplicial sets -/

section ord

variable {V W : Type} [LinearOrder V] [LinearOrder W]
  {K : SimplicialComplex V} {L : SimplicialComplex W}

/-- The ordered homotopy built from a contiguity with `φ ≤ ψ`. -/
def ordHom (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun)
    (hle : ∀ v, φ.toFun v ≤ ψ.toFun v) (h : AreContiguous φ ψ) :
    SSetHom (ssetProd (ordSSet K) (deltaSimplex 1)) (ordSSet L) where
  app n p := ⟨⟨fun i => if (dv p.2 i).val = 0 then φ.toFun (p.1.1 i) else ψ.toFun (p.1.1 i), by
      intro a b hab
      have h1 := p.1.1.monotone hab
      have h2 := (dv p.2).monotone hab
      rw [Fin.le_def] at h2
      simp only
      split_ifs with ha hb hb
      · exact hφ h1
      · exact (hφ h1).trans (hle _)
      · exfalso; omega
      · exact hψ h1⟩, by
    apply L.down_closed (h _ p.1.2)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      show (if _ then _ else _) ∈ _
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨p.1.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨p.1.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
    · exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩⟩
  naturality _ _ := Subtype.ext rfl

theorem ord_elem (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun)
    (hle : ∀ v, φ.toFun v ≤ ψ.toFun v) (h : AreContiguous φ ψ) :
    ElemSimplicialHomotopy (ordSSetMap φ hφ) (ordSSetMap ψ hψ) :=
  ⟨ordHom φ ψ hφ hψ hle h,
    fun _ _ => Subtype.ext (OrderHom.ext _ _ (funext fun _ => rfl)),
    fun _ _ => Subtype.ext (OrderHom.ext _ _ (funext fun _ => rfl))⟩

end ord

/-! ### The prism counterexample -/

def K2 : SimplicialComplex (Fin 2) where
  simplices σ := σ.Nonempty
  nonempty_of_mem h := h
  down_closed _ _ h := h

def L4 : SimplicialComplex (Fin 4) where
  simplices σ := σ.Nonempty ∧ (σ ⊆ {0, 1, 3} ∨ σ ⊆ {0, 2, 3})
  nonempty_of_mem h := h.1
  down_closed h hs hn := ⟨hn, h.2.imp hs.trans hs.trans⟩

def phi2 : SimplicialMap K2 L4 where
  toFun v := ⟨v.val, by omega⟩
  map_simplex {σ} h := ⟨h.image _, Or.inl (by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    clear hx
    revert a
    decide)⟩

def psi2 : SimplicialMap K2 L4 where
  toFun v := ⟨v.val + 2, by omega⟩
  map_simplex {σ} h := ⟨h.image _, Or.inr (by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    clear hx
    revert a
    decide)⟩

lemma phi2_mono : Monotone phi2.toFun := fun a b h => by
  show (⟨a.val, _⟩ : Fin 4) ≤ ⟨b.val, _⟩
  rw [Fin.le_def] at h ⊢
  exact h

lemma psi2_mono : Monotone psi2.toFun := fun a b h => by
  show (⟨a.val + 2, _⟩ : Fin 4) ≤ ⟨b.val + 2, _⟩
  rw [Fin.le_def] at h ⊢
  simp only
  omega

def prismHom : SSetHom (ssetProd (ordSSet K2) (deltaSimplex 1)) (ordSSet L4) where
  app n p := ⟨⟨fun i => ⟨(p.1.1 i).val + 2 * (dv p.2 i).val, by
        have := (p.1.1 i).isLt; have := (dv p.2 i).isLt; omega⟩, by
      intro a b hab
      have h1 := p.1.1.monotone hab
      have h2 := (dv p.2).monotone hab
      rw [Fin.le_def] at h1 h2
      show (⟨_, _⟩ : Fin 4) ≤ ⟨_, _⟩
      rw [Fin.le_def]
      simp only
      omega⟩, by
    refine ⟨⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩, ?_⟩
    by_cases hc : ∃ i, (p.1.1 i).val = 1 ∧ (dv p.2 i).val = 0
    · left
      obtain ⟨i, hi1, hi2⟩ := hc
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have hj1 := (p.1.1 j).isLt
      have hj2 := (dv p.2 j).isLt
      have key : ¬((p.1.1 j).val = 0 ∧ (dv p.2 j).val = 1) := by
        rintro ⟨k1, k2⟩
        rcases le_total i j with hij | hij
        · have h1 := p.1.1.monotone hij
          rw [Fin.le_def] at h1
          omega
        · have h2 := (dv p.2).monotone hij
          rw [Fin.le_def] at h2
          omega
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff,
        Fin.ext_iff]
      show (p.1.1 j).val + 2 * (dv p.2 j).val = 0 ∨ (p.1.1 j).val + 2 * (dv p.2 j).val = 1 ∨
        (p.1.1 j).val + 2 * (dv p.2 j).val = 3
      omega
    · right
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have hj1 := (p.1.1 j).isLt
      have hj2 := (dv p.2 j).isLt
      have key : ¬((p.1.1 j).val = 1 ∧ (dv p.2 j).val = 0) := fun h => hc ⟨j, h⟩
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff,
        Fin.ext_iff]
      show (p.1.1 j).val + 2 * (dv p.2 j).val = 0 ∨ (p.1.1 j).val + 2 * (dv p.2 j).val = 2 ∨
        (p.1.1 j).val + 2 * (dv p.2 j).val = 3
      omega⟩
  naturality _ _ := Subtype.ext rfl

theorem prism_elem : ElemSimplicialHomotopy (ordSSetMap phi2 phi2_mono) (ordSSetMap psi2 psi2_mono) :=
  ⟨prismHom,
    fun _ _ => Subtype.ext (OrderHom.ext _ _ (funext fun _ => Fin.ext rfl)),
    fun _ _ => Subtype.ext (OrderHom.ext _ _ (funext fun _ => Fin.ext rfl))⟩

theorem prism_not_contig : ¬ AreContiguous phi2 psi2 := by
  intro h
  have h' := (h Finset.univ ⟨0, Finset.mem_univ _⟩).2
  rcases h' with h' | h'
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)

/-! ### Δ⁰ → Δ¹ and Δ⁰ → Λ²₁ -/

def constMap01 (c : Fin 2) : SSetHom (deltaSimplex 0) (deltaSimplex 1) where
  app _ _ := ⟨fun _ => c, fun _ _ _ => le_rfl⟩
  naturality _ _ := rfl

theorem d01_elem : ElemSimplicialHomotopy (constMap01 0) (constMap01 1) :=
  (elem_d0_iff _ _).2 ⟨(OrderHom.id : Fin 2 →o Fin 2), oh1_ext rfl, oh1_ext rfl⟩

theorem d01_not_elem : ¬ ElemSimplicialHomotopy (constMap01 1) (constMap01 0) := by
  rw [elem_d0_iff]
  rintro ⟨e, he0, he1⟩
  have a0 := congrArg (fun z : Fin 1 →o Fin 2 => z 0) he0
  have a1 := congrArg (fun z : Fin 1 →o Fin 2 => z 0) he1
  change (dv e) 0 = 1 at a0
  change (dv e) 1 = 0 at a1
  have := (dv e).monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [a0, a1] at this
  exact absurd this (by decide)

def hornVert (c : Fin 3) (n : ℕ) : horn21.obj n :=
  ⟨⟨fun _ => c, fun _ _ _ => le_rfl⟩, by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have : c = 0 := hi
    have : c = 2 := hj
    subst c
    exact absurd this (by decide)⟩

def hornMap (c : Fin 3) : SSetHom (deltaSimplex 0) horn21 where
  app n _ := hornVert c n
  naturality _ _ := rfl

def edge01 : horn21.obj 1 :=
  ⟨⟨fun i => Fin.castSucc i, fun a b h => Fin.castSucc_le_castSucc_iff.mpr h⟩, by
    rintro ⟨-, ⟨j, hj⟩⟩
    have h2 : (Fin.castSucc j : Fin 3).val = 2 := congrArg Fin.val hj
    rw [Fin.val_castSucc] at h2
    have := j.isLt
    omega⟩

def edge12 : horn21.obj 1 :=
  ⟨⟨fun i => Fin.succ i, fun a b h => Fin.succ_le_succ_iff.mpr h⟩, by
    rintro ⟨⟨i, hi⟩, -⟩
    have h2 : (Fin.succ i : Fin 3).val = 0 := congrArg Fin.val hi
    rw [Fin.val_succ] at h2
    omega⟩

theorem horn_fg : ElemSimplicialHomotopy (hornMap 0) (hornMap 1) :=
  (elem_d0_iff _ _).2 ⟨edge01, Subtype.ext (oh1_ext rfl), Subtype.ext (oh1_ext rfl)⟩

theorem horn_gh : ElemSimplicialHomotopy (hornMap 1) (hornMap 2) :=
  (elem_d0_iff _ _).2 ⟨edge12, Subtype.ext (oh1_ext rfl), Subtype.ext (oh1_ext rfl)⟩

theorem horn_not_fh : ¬ ElemSimplicialHomotopy (hornMap 0) (hornMap 2) := by
  rw [elem_d0_iff]
  rintro ⟨e, he0, he1⟩
  have a0 := congrArg (fun z : horn21.obj 0 => z.1 0) he0
  have a1 := congrArg (fun z : horn21.obj 0 => z.1 0) he1
  exact e.2 ⟨⟨_, a0⟩, ⟨_, a1⟩⟩

/-! ### Path complex counterexample -/

def K1 : SimplicialComplex (Fin 1) where
  simplices σ := σ.Nonempty
  nonempty_of_mem h := h
  down_closed _ _ h := h

def L3 : SimplicialComplex (Fin 3) where
  simplices σ := σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2})
  nonempty_of_mem h := h.1
  down_closed h hs hn := ⟨hn, h.2.imp hs.trans hs.trans⟩

def constSM (c : Fin 3) (hc : ({c} : Finset (Fin 3)) ⊆ {0, 1} ∨ ({c} : Finset (Fin 3)) ⊆ {1, 2}) :
    SimplicialMap K1 L3 where
  toFun _ := c
  map_simplex {σ} h := by
    have : σ.image (fun _ : Fin 1 => c) = {c} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨y, hy⟩ := h; exact ⟨y, hy, rfl⟩
    rw [this]
    exact ⟨Finset.singleton_nonempty c, hc⟩

def m0 : SimplicialMap K1 L3 := constSM 0 (Or.inl (by decide))
def m1 : SimplicialMap K1 L3 := constSM 1 (Or.inl (by decide))
def m2 : SimplicialMap K1 L3 := constSM 2 (Or.inr (by decide))

lemma image_const_K1 {σ : Finset (Fin 1)} (h : σ.Nonempty) (c : Fin 3) :
    σ.image (fun _ : Fin 1 => c) = {c} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; obtain ⟨y, hy⟩ := h; exact ⟨y, hy, rfl⟩

theorem c01 : AreContiguous m0 m1 := by
  intro σ hσ
  show L3.simplices (σ.image (fun _ => 0) ∪ σ.image (fun _ => 1))
  rw [image_const_K1 hσ, image_const_K1 hσ]
  exact ⟨⟨0, by decide⟩, Or.inl (by decide)⟩

theorem c12 : AreContiguous m1 m2 := by
  intro σ hσ
  show L3.simplices (σ.image (fun _ => 1) ∪ σ.image (fun _ => 2))
  rw [image_const_K1 hσ, image_const_K1 hσ]
  exact ⟨⟨1, by decide⟩, Or.inr (by decide)⟩

theorem not_c02 : ¬ AreContiguous m0 m2 := by
  intro h
  have h' := h {0} (Finset.singleton_nonempty 0)
  change L3.simplices (({0} : Finset (Fin 1)).image (fun _ => 0) ∪
    ({0} : Finset (Fin 1)).image (fun _ => 2)) at h'
  rw [image_const_K1 (Finset.singleton_nonempty 0), image_const_K1 (Finset.singleton_nonempty 0)]
    at h'
  rcases h'.2 with h' | h'
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)

/-! ### Kan complexes -/

section kan

variable {Y : OMA.S_mo_323719.SSet}

def degen (a : Y.obj 0) : Y.obj 1 := Y.map (pt0 1) a

lemma degen_0 (a : Y.obj 0) : Y.map (constZero 0) (degen a) = a := by
  rw [degen, ← Y.map_comp]
  have : (pt0 1).comp (constZero 0) = OrderHom.id := oh1_ext (Subsingleton.elim _ _)
  rw [this, Y.map_id]

lemma degen_1 (a : Y.obj 0) : Y.map (constOne 0) (degen a) = a := by
  rw [degen, ← Y.map_comp]
  have : (pt0 1).comp (constOne 0) = OrderHom.id := oh1_ext (Subsingleton.elim _ _)
  rw [this, Y.map_id]

theorem kan_symm (hY : SatisfiesKan2 Y) (f g : SSetHom (deltaSimplex 0) Y)
    (h : ElemSimplicialHomotopy f g) : ElemSimplicialHomotopy g f := by
  rw [elem_d0_iff] at h ⊢
  obtain ⟨e, he0, he1⟩ := h
  obtain ⟨σ, hσ1, hσ2⟩ := hY.1 (degen (f.app 0 (vtx 0))) e (by rw [degen_0, he0])
  refine ⟨Y.map face2_0 σ, ?_, ?_⟩
  · rw [← Y.map_comp]
    have : face2_0.comp (constZero 0) = face2_2.comp (constOne 0) := oh1_ext rfl
    rw [this, Y.map_comp, hσ2, he1]
  · rw [← Y.map_comp]
    have : face2_0.comp (constOne 0) = face2_1.comp (constOne 0) := oh1_ext rfl
    rw [this, Y.map_comp, hσ1, degen_1]

theorem kan_trans (hY : SatisfiesKan2 Y) (f g k : SSetHom (deltaSimplex 0) Y)
    (h1 : ElemSimplicialHomotopy f g) (h2 : ElemSimplicialHomotopy g k) :
    ElemSimplicialHomotopy f k := by
  rw [elem_d0_iff] at h1 h2 ⊢
  obtain ⟨e, he0, he1⟩ := h1
  obtain ⟨e', he0', he1'⟩ := h2
  obtain ⟨σ, hσ0, hσ2⟩ := hY.2 e' e (by rw [he0', he1])
  refine ⟨Y.map face2_1 σ, ?_, ?_⟩
  · rw [← Y.map_comp]
    have : face2_1.comp (constZero 0) = face2_2.comp (constZero 0) := oh1_ext rfl
    rw [this, Y.map_comp, hσ2, he0]
  · rw [← Y.map_comp]
    have : face2_1.comp (constOne 0) = face2_0.comp (constOne 0) := oh1_ext rfl
    rw [this, Y.map_comp, hσ0, he1']

end kan

theorem refl_elem (X Y : OMA.S_mo_323719.SSet) (f : SSetHom X Y) : ElemSimplicialHomotopy f f :=
  ⟨⟨fun n p => f.app n p.1, fun θ p => f.naturality θ p.1⟩, fun _ _ => rfl, fun _ _ => rfl⟩

end OMA.P323719

open OMA.P323719 in
theorem OMA.solution : type_of% @OMA.S_mo_323719.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro V W _ _ K L φ ψ
    exact contig_iff φ ψ
  · intro V W _ _ K L φ ψ hφ hψ hle h
    exact ord_elem φ ψ hφ hψ hle h
  · exact ⟨K2, L4, phi2, psi2, phi2_mono, psi2_mono,
      fun v => by
        show (⟨v.val, _⟩ : Fin 4) ≤ ⟨v.val + 2, _⟩
        rw [Fin.le_def]
        simp only
        omega,
      prism_elem, prism_not_contig⟩
  · exact refl_elem
  · exact ⟨constMap01 0, constMap01 1, d01_elem, d01_not_elem⟩
  · exact ⟨hornMap 0, hornMap 1, hornMap 2, horn_fg, horn_gh, horn_not_fh⟩
  · intro V W _ _ K L φ ψ h
    exact elem_of_contig ψ φ (fun σ hσ => by
      rw [Finset.union_comm]
      exact contig_of_elem φ ψ h σ hσ)
  · refine ⟨K1, L3, m0, m1, m2, elem_of_contig _ _ c01, elem_of_contig _ _ c12, ?_⟩
    intro h
    exact not_c02 (contig_of_elem _ _ h)
  · intro Y hY
    exact ⟨fun f => refl_elem _ _ f, kan_symm hY, kan_trans hY⟩
