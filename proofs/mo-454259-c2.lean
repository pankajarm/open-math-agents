import OMAStatements.S_mo_454259_c2
import Mathlib

open OMA.S_mo_454259_c2 TensorProduct

namespace BGSections

variable {k G V : Type} [Field k] [Group G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Module k V]

/-- Evaluation at `g` of functions `G → R`. -/
def ev (R : Type) [CommRing R] [Algebra k R] (g : G) : (trivPt k G R).B →ₗ[k] R :=
  (LinearMap.proj g : (G → R) →ₗ[k] R)

noncomputable def evV (R : Type) [CommRing R] [Algebra k R] (g : G) : (trivPt k G R).B ⊗[k] V →ₗ[k] R ⊗[k] V :=
  TensorProduct.map (ev R g) LinearMap.id

def sg (R : Type) [CommRing R] [Algebra k R] (g : G) : R →ₗ[k] (trivPt k G R).B :=
  (LinearMap.single k (fun _ : G => R) g : R →ₗ[k] (G → R))

lemma joint_inj (R : Type) [CommRing R] [Algebra k R] (w w' : (trivPt k G R).B ⊗[k] V)
    (h : ∀ g, evV R g w = evV R g w') : w = w' := by
  have key : ∀ w : (trivPt k G R).B ⊗[k] V, w = ∑ g : G, TensorProduct.map (sg R g) LinearMap.id (evV R g w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finset.sum_add_distrib]; rw [← ha, ← hb]
    | tmul f v =>
      have h1 : f = ∑ g : G, sg (k := k) R g (ev R g f) := (Finset.univ_sum_single (f : G → R)).symm
      have h2 : f ⊗ₜ[k] v = ∑ g : G, (sg (k := k) R g (ev R g f)) ⊗ₜ[k] v := by
        rw [← TensorProduct.sum_tmul, ← h1]
      exact h2
  rw [key w, key w']
  simp only [h]

lemma evV_diag (ρ : Representation k G V) (g h : G) (w : (trivPt k G k).B ⊗[k] V) :
    evV k g (diag ρ _ h w) = TensorProduct.map LinearMap.id (ρ h) (evV k (g * h) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul f v => rfl

lemma evV_atlas (ρ : Representation k G V) (g : G) (v : V) :
    evV k g (atlasSection ρ v) = (1 : k) ⊗ₜ[k] ρ g⁻¹ v := by
  rw [atlasSection, map_sum, Finset.sum_eq_single g]
  · show ((Pi.single g (1 : k) : G → k) g) ⊗ₜ[k] ρ g⁻¹ v = _
    simp
  · intro b _ hb
    show ((Pi.single b (1 : k) : G → k) g) ⊗ₜ[k] ρ b⁻¹ v = _
    simp [Pi.single_apply, hb.symm]
  · simp

lemma one_tmul_inj {v v' : V} (h : (1 : k) ⊗ₜ[k] v = (1 : k) ⊗ₜ[k] v') : v = v' := by
  simpa using congrArg (TensorProduct.lid k V) h

lemma atlas_mem (ρ : Representation k G V) (v : V) : atlasSection ρ v ∈ sections ρ (trivPt k G k) := by
  intro h
  refine joint_inj _ _ _ fun g => ?_
  rw [evV_diag, evV_atlas, evV_atlas, TensorProduct.map_tmul, ← Module.End.mul_apply, ← map_mul]
  simp

lemma atlas_surj (ρ : Representation k G V) (w : (trivPt k G k).B ⊗[k] V) (hw : w ∈ sections ρ (trivPt k G k)) :
    ∃ v, atlasSection ρ v = w := by
  refine ⟨TensorProduct.lid k V (evV k 1 w), joint_inj _ _ _ fun g => ?_⟩
  have h := congrArg (evV k g) (hw g⁻¹)
  rw [evV_diag, mul_inv_cancel] at h
  rw [evV_atlas, ← h]
  generalize evV k 1 w = z
  obtain ⟨z, rfl⟩ := (TensorProduct.lid k V).symm.surjective z
  simp

lemma ev_s (g : G) (w : (trivPt k G k).B ⊗[k] V) :
    evV (G → k) g (pull sMap w) = TensorProduct.map (Algebra.linearMap k (G → k)) LinearMap.id (evV k g w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul f v => rfl

/-- Left translation, an automorphism of the trivial torsor. -/
def trans (u : G) : PtHom (trivPt k G k) (trivPt k G k) where
  f := ({ toFun := fun f g => f (u * g), map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
          map_add' := fun _ _ => rfl, commutes' := fun _ => rfl } : (G → k) →ₐ[k] (G → k))
  equiv h f := by funext g; exact congrArg f (mul_assoc u g h)

lemma ev_trans (u g : G) (w : (trivPt k G k).B ⊗[k] V) : evV k g (pull (trans u) w) = evV k (u * g) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul f v => rfl

lemma ev_st (u g : G) (w : (trivPt k G k).B ⊗[k] V) :
    TensorProduct.map (LinearMap.proj u : (G → k) →ₗ[k] k) LinearMap.id (evV (G → k) g (pull sMap w)) = evV k g w ∧
    TensorProduct.map (LinearMap.proj u : (G → k) →ₗ[k] k) LinearMap.id (evV (G → k) g (pull tMap w)) = evV k (u * g) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha.1, hb.1, ha.2, hb.2, and_self]
  | tmul f v => exact ⟨rfl, rfl⟩

lemma atlas_inv (ρ : Representation k G V) (v : V) (hv : v ∈ ρ.invariants) :
    atlasSection ρ v = (1 : (trivPt k G k).B) ⊗ₜ[k] v := by
  refine joint_inj _ _ _ fun g => ?_
  rw [evV_atlas, hv g⁻¹]
  rfl

lemma inv_of_trans (ρ : Representation k G V) (v : V)
    (h : ∀ u : G, evV k (u * 1) (atlasSection ρ v) = evV k 1 (atlasSection ρ v)) : v ∈ ρ.invariants := by
  intro u
  have := h u⁻¹
  rw [evV_atlas, evV_atlas] at this
  simpa using one_tmul_inj this

/-- The map from the trivial torsor over `P` to `P`. -/
def coact (P : Pt k G) : PtHom P (trivPt k G P.B) where
  f := ({ toFun := fun b g => g • b, map_one' := by funext g; exact smul_one g,
          map_mul' := fun a b => by funext g; exact smul_mul' g a b, map_zero' := by funext g; exact smul_zero g,
          map_add' := fun a b => by funext g; exact smul_add g a b,
          commutes' := fun c => by funext g; exact smul_algebraMap g c } : P.B →ₐ[k] (G → P.B))
  equiv h b := by funext g; exact (mul_smul g h b).symm

/-- The map from the trivial torsor over `P` to the atlas. -/
def toAtlas (P : Pt k G) : PtHom (trivPt k G k) (trivPt k G P.B) where
  f := ({ toFun := fun f g => algebraMap k P.B (f g), map_one' := by funext g; exact map_one _,
          map_mul' := fun a b => by funext g; exact map_mul _ _ _, map_zero' := by funext g; exact map_zero _,
          map_add' := fun a b => by funext g; exact map_add _ _ _,
          commutes' := fun c => rfl } : (G → k) →ₐ[k] (G → P.B))
  equiv h b := rfl

lemma ev_coact (P : Pt k G) (w : P.B ⊗[k] V) : evV P.B (1 : G) (pull (coact P) w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul f v =>
    show ((1 : G) • f) ⊗ₜ[k] v = _
    rw [one_smul]

lemma pull_one {P Q : Pt k G} (φ : PtHom P Q) (v : V) : pull φ ((1 : P.B) ⊗ₜ[k] v) = (1 : Q.B) ⊗ₜ[k] v := by
  show φ.f 1 ⊗ₜ[k] v = _
  rw [map_one]

/-- The global section `1 ⊗ v`. -/
noncomputable def glob (ρ : Representation k G V) (v : ρ.invariants) : GlobalSections ρ :=
  ⟨fun P => (1 : P.B) ⊗ₜ[k] (v : V), fun P g => by
    show (g • (1 : P.B)) ⊗ₜ[k] ρ g v = _
    rw [smul_one, v.2 g], fun P Q φ => pull_one φ _⟩

lemma glob_bij (ρ : Representation k G V) : Function.Bijective (glob ρ) := by
  constructor
  · intro v v' h
    have h1 := congrFun (congrArg Subtype.val h) (trivPt k G k)
    exact Subtype.ext (one_tmul_inj (congrArg (evV k 1) h1))
  · rintro ⟨σ, hσ, hc⟩
    obtain ⟨v, hv⟩ := atlas_surj ρ _ (hσ (trivPt k G k))
    have hinv : v ∈ ρ.invariants := inv_of_trans ρ v fun u => by
      rw [← ev_trans, hv, hc]
    refine ⟨⟨v, hinv⟩, Subtype.ext (funext fun P => ?_)⟩
    have h1 := hc _ _ (coact P)
    rw [← hc _ _ (toAtlas P), ← hv, atlas_inv ρ v hinv, pull_one, ← pull_one (coact P)] at h1
    have h2 := congrArg (evV P.B (1 : G)) h1
    rw [ev_coact, ev_coact] at h2
    exact h2.symm

end BGSections

open BGSections in
theorem OMA.solution : type_of% @OMA.S_mo_454259_c2.main := by
  intro k G V _ _ _ _ _ _ ρ
  refine ⟨⟨Equiv.ofBijective _ (glob_bij ρ), fun v P => rfl⟩, ⟨fun v _ => atlas_mem ρ v, ?_, ?_⟩, fun c => rfl, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · intro v _ v' _ h
    have := congrArg (evV k 1) h
    rw [evV_atlas, evV_atlas] at this
    simpa using one_tmul_inj this
  · intro w hw
    obtain ⟨v, hv⟩ := atlas_surj ρ w hw
    exact ⟨v, trivial, hv⟩
  · refine inv_of_trans ρ v fun u => ?_
    rw [← (ev_st u 1 _).2, ← h, (ev_st u 1 _).1]
  · rw [atlas_inv ρ v h, pull_one, pull_one]
