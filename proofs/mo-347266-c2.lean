import OMAStatements.S_mo_347266_c2
import Mathlib

namespace P347266
open OMA.S_mo_347266_c2

variable {A : Type} [Ring A] {𝒜 : ℕ → AddSubgroup A} (S : DolbeaultData A 𝒜)

lemma fil_of {i : ℕ} {a : ℤ} (h : (i : ℤ) ≤ -a) {x : A} (hx : x ∈ 𝒜 i) : x ∈ Fil 𝒜 a :=
  AddSubgroup.mem_iSup_of_mem (S := fun i : {i : ℕ // (i : ℤ) ≤ -a} => 𝒜 i) ⟨i, h⟩ hx

lemma fil_le {a : ℤ} {K : AddSubgroup A} (h : ∀ i : ℕ, (i : ℤ) ≤ -a → ∀ x ∈ 𝒜 i, x ∈ K) : Fil 𝒜 a ≤ K :=
  iSup_le fun i => h i.1 i.2

lemma fil_anti {a b : ℤ} (h : a ≤ b) : Fil 𝒜 b ≤ Fil 𝒜 a :=
  fil_le fun _ hi _ hx => fil_of (by omega) hx

lemma fil_mul [GradedRing 𝒜] {a c e : ℤ} (h : e ≤ a + c) {x y : A} (hx : x ∈ Fil 𝒜 a) (hy : y ∈ Fil 𝒜 c) :
    x * y ∈ Fil 𝒜 e := by
  have h1 : Fil 𝒜 a ≤ (Fil 𝒜 e).comap (AddMonoidHom.mulRight y) := fil_le fun i hi u hu => by
    have h2 : Fil 𝒜 c ≤ (Fil 𝒜 e).comap (AddMonoidHom.mulLeft u) := fil_le fun j hj v hv =>
      fil_of (i := i + j) (by push_cast; omega) (SetLike.mul_mem_graded hu hv)
    exact h2 hy
  exact h1 hx

lemma D_apply (x : A) : S.D x = S.db x + S.iX x := rfl

lemma iX_fil {i : ℕ} {a : ℤ} (h : (i : ℤ) ≤ -a + 1) {x : A} (hx : x ∈ 𝒜 i) : S.iX x ∈ Fil 𝒜 a := by
  cases i with
  | zero => rw [S.iX_zero x hx]; exact zero_mem _
  | succ i => exact fil_of (by push_cast at h; omega) (S.iX_mem i x hx)

lemma D_fil {a : ℤ} {x : A} (hx : x ∈ Fil 𝒜 a) : S.D x ∈ Fil 𝒜 a := by
  have : Fil 𝒜 a ≤ (Fil 𝒜 a).comap S.D := fil_le fun i hi u hu =>
    add_mem (fil_of hi (S.db_mem i u hu)) (iX_fil S (by omega) hu)
  exact this hx

lemma e_fil {a : ℤ} {x : A} (hx : x ∈ Fil 𝒜 a) : S.ε x ∈ Fil 𝒜 a := by
  have : Fil 𝒜 a ≤ (Fil 𝒜 a).comap (S.ε : A →+ A) := fil_le fun i hi u hu => fil_of hi (S.ε_mem i u hu)
  exact this hx

lemma D_D (x : A) : S.D (S.D x) = 0 := by
  simp only [D_apply, map_add, S.db_db, S.iX_iX]
  have := S.anticomm x
  rw [zero_add, add_zero, add_comm, this]

lemma D_mul (x y : A) : S.D (x * y) = S.D x * y + S.ε x * S.D y := by
  simp only [D_apply, S.db_mul, S.iX_mul]; noncomm_ring

lemma D_e (x : A) : S.D (S.ε x) = -S.ε (S.D x) := by
  simp only [D_apply, map_add, S.ε_db, S.ε_iX]; abel

lemma mem_Z {r a : ℤ} {x : A} : x ∈ Z S r a ↔ x ∈ Fil 𝒜 a ∧ S.D x ∈ Fil 𝒜 (a + r) := Iff.rfl

lemma Z_mul [GradedRing 𝒜] {r a c e : ℤ} (h : a + c = e) {x y : A} (hx : x ∈ Z S r a) (hy : y ∈ Z S r c) :
    x * y ∈ Z S r e := by
  rw [mem_Z] at *
  refine ⟨fil_mul (by omega) hx.1 hy.1, ?_⟩
  rw [D_mul]
  exact add_mem (fil_mul (by omega) hx.2 hy.1) (fil_mul (by omega) (e_fil S hx.1) hy.2)

lemma Z_D {r a b : ℤ} (h : a + r = b) {x : A} (hx : x ∈ Z S r a) : S.D x ∈ Z S r b := by
  rw [mem_Z] at *
  exact ⟨h ▸ hx.2, by rw [D_D]; exact zero_mem _⟩

lemma Z_e {r a : ℤ} {x : A} (hx : x ∈ Z S r a) : S.ε x ∈ Z S r a := by
  rw [mem_Z] at *
  exact ⟨e_fil S hx.1, by rw [D_e]; exact neg_mem (e_fil S hx.2)⟩

lemma mem_B {r a : ℤ} {x : A} : x ∈ B S r a ↔
    ∃ u ∈ Z S (r - 1) (a - r + 1), ∃ v ∈ Z S (r - 1) (a + 1), S.D u + v = x := by
  simp only [B, AddSubgroup.mem_sup, AddSubgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, h⟩; exact ⟨u, hu, v, hv, h⟩
  · rintro ⟨u, hu, v, hv, h⟩; exact ⟨_, ⟨u, hu, rfl⟩, v, hv, h⟩

lemma B_right [GradedRing 𝒜] {r a c e : ℤ} (h : a + c = e) {x y : A} (hx : x ∈ B S r a) (hy : y ∈ Z S r c) :
    x * y ∈ B S r e := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (mem_B S).1 hx
  rw [mem_Z] at hu hv hy
  refine (mem_B S).2 ⟨u * y, (mem_Z S).2 ⟨fil_mul (by omega) hu.1 hy.1, ?_⟩,
    v * y - S.ε u * S.D y, (mem_Z S).2 ⟨sub_mem (fil_mul (by omega) hv.1 hy.1)
      (fil_mul (by omega) (e_fil S hu.1) hy.2), ?_⟩, ?_⟩
  · rw [D_mul]
    exact add_mem (fil_mul (by omega) hu.2 hy.1) (fil_mul (by omega) (e_fil S hu.1) hy.2)
  · rw [map_sub, D_mul, D_mul, D_D, D_e, mul_zero, add_zero]
    exact sub_mem (add_mem (fil_mul (by omega) hv.2 hy.1) (fil_mul (by omega) (e_fil S hv.1) hy.2))
      (fil_mul (by omega) (neg_mem (e_fil S hu.2)) hy.2)
  · rw [D_mul]; noncomm_ring

lemma B_left [GradedRing 𝒜] {r a c e : ℤ} (h : a + c = e) {x y : A} (hx : x ∈ Z S r a) (hy : y ∈ B S r c) :
    x * y ∈ B S r e := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (mem_B S).1 hy
  rw [mem_Z] at hu hv hx
  have hex := e_fil S hx.1
  have hexD := e_fil S hx.2
  refine (mem_B S).2 ⟨S.ε x * u, (mem_Z S).2 ⟨fil_mul (by omega) hex hu.1, ?_⟩,
    x * v + S.ε (S.D x) * u, (mem_Z S).2 ⟨add_mem (fil_mul (by omega) hx.1 hv.1)
      (fil_mul (by omega) hexD hu.1), ?_⟩, ?_⟩
  · rw [D_mul, D_e, S.ε_ε]
    exact add_mem (fil_mul (by omega) (neg_mem hexD) hu.1) (fil_mul (by omega) hx.1 hu.2)
  · rw [map_add, D_mul, D_mul, D_e, D_D, map_zero, neg_zero, zero_mul, zero_add, S.ε_ε]
    exact add_mem (add_mem (fil_mul (by omega) hx.2 hv.1) (fil_mul (by omega) hex hv.2))
      (fil_mul (by omega) hx.2 hu.2)
  · rw [D_mul, D_e, S.ε_ε]; noncomm_ring

lemma B_D {r a b : ℤ} (h : a + r = b) {x : A} (hx : x ∈ B S r a) : S.D x ∈ B S r b := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (mem_B S).1 hx
  refine (mem_B S).2 ⟨v, ?_, 0, zero_mem _, by rw [map_add, D_D]; abel⟩
  have : b - r + 1 = a + 1 := by omega
  rw [this]; exact hv

lemma B_e {r a : ℤ} {x : A} (hx : x ∈ B S r a) : S.ε x ∈ B S r a := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (mem_B S).1 hx
  exact (mem_B S).2 ⟨-S.ε u, neg_mem (Z_e S hu), S.ε v, Z_e S hv, by rw [map_neg, D_e, map_add]; abel⟩

/-- Additive maps on representatives descend. -/
def desc {P Q : AddSubgroup A} {P' Q' : AddSubgroup A} (f : A →+ A) (h1 : ∀ x ∈ P, f x ∈ P')
    (h2 : ∀ x ∈ Q, f x ∈ Q') : P ⧸ Q.addSubgroupOf P →+ P' ⧸ Q'.addSubgroupOf P' :=
  QuotientAddGroup.map _ _ ((f.comp P.subtype).codRestrict P' fun x => h1 x x.2) fun x hx => h2 x hx

def mulE [GradedRing 𝒜] (r a c e : ℤ) (h : a + c = e) : E S r a →+ E S r c →+ E S r e :=
  QuotientAddGroup.lift _
    { toFun := fun x => desc (AddMonoidHom.mulLeft (x : A)) (fun _ hy => Z_mul S h x.2 hy)
        (fun _ hy => B_left S h x.2 hy)
      map_zero' := by
        ext y; refine congrArg QuotientAddGroup.mk (Subtype.ext ?_); exact zero_mul (y : A)
      map_add' := fun x x' => by
        ext y; refine congrArg QuotientAddGroup.mk (Subtype.ext ?_); exact add_mul (x : A) x' y }
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      ext y
      exact (QuotientAddGroup.eq_zero_iff _).2 (B_right S h hx y.2))

lemma part1 [GradedRing 𝒜] (r : ℤ) :
      ∃ (μ : ∀ a c e : ℤ, a + c = e → E S r a →+ E S r c →+ E S r e)
        (δ : ∀ a b : ℤ, a + r = b → E S r a →+ E S r b)
        (σ : ∀ a : ℤ, E S r a →+ E S r a),
        (∀ a c e h (x : Z S r a) (y : Z S r c), ∃ hxy : (x : A) * y ∈ Z S r e,
          μ a c e h (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) = QuotientAddGroup.mk ⟨x * y, hxy⟩) ∧
        (∀ a b h (x : Z S r a), ∃ hx : S.D x ∈ Z S r b,
          δ a b h (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨S.D x, hx⟩) ∧
        (∀ a (x : Z S r a), ∃ hx : S.ε x ∈ Z S r a,
          σ a (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨S.ε x, hx⟩) ∧
        (∀ a b c h h' (ξ : E S r a), δ b c h' (δ a b h ξ) = 0) ∧
        (∀ a c e a' c' e' (h : a + c = e) (ha : a + r = a') (hc : c + r = c') (he : e + r = e')
          (h1 : a' + c = e') (h2 : a + c' = e') (ξ : E S r a) (η : E S r c),
          δ e e' he (μ a c e h ξ η) = μ a' c e' h1 (δ a a' ha ξ) η + μ a c' e' h2 (σ a ξ) (δ c c' hc η)) := by
  refine ⟨mulE S r, fun a b h => desc S.D (fun _ => Z_D S h) (fun _ => B_D S h),
    fun a => desc (S.ε : A →+ A) (fun _ => Z_e S) (fun _ => B_e S),
    fun a c e h x y => ⟨Z_mul S h x.2 y.2, rfl⟩, fun a b h x => ⟨Z_D S h x.2, rfl⟩,
    fun a x => ⟨Z_e S x.2, rfl⟩, ?_, ?_⟩
  · intro a b c h h' ξ
    induction ξ using QuotientAddGroup.induction_on with | _ x =>
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    change S.D (S.D (x : A)) ∈ B S r c
    rw [D_D]; exact zero_mem _
  · intro a c e a' c' e' h ha hc he h1 h2 ξ η
    induction ξ using QuotientAddGroup.induction_on with | _ x =>
    induction η using QuotientAddGroup.induction_on with | _ y =>
    exact congrArg QuotientAddGroup.mk (Subtype.ext (D_mul S (x : A) y))

lemma split {p : ℕ} {z : A} (hz : z ∈ Fil 𝒜 (-p)) : ∃ u ∈ 𝒜 p, ∃ v ∈ Fil 𝒜 (-(p : ℤ) + 1), u + v = z := by
  have : Fil 𝒜 (-p) ≤ 𝒜 p ⊔ Fil 𝒜 (-(p : ℤ) + 1) := fil_le fun i hi x hx => by
    rcases (show i = p ∨ (i : ℤ) ≤ -(-(p : ℤ) + 1) by omega) with rfl | h
    · exact AddSubgroup.mem_sup_left hx
    · exact AddSubgroup.mem_sup_right (fil_of h hx)
  exact AddSubgroup.mem_sup.1 (this hz)

lemma disj [GradedRing 𝒜] {p : ℕ} {z : A} (h1 : z ∈ 𝒜 p) (h2 : z ∈ Fil 𝒜 (-(p : ℤ) + 1)) : z = 0 := by
  have : Fil 𝒜 (-(p : ℤ) + 1) ≤ (GradedRing.proj 𝒜 p).ker := fil_le fun i hi x hx => by
    rw [AddMonoidHom.mem_ker, GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 hx (by omega)
  have h3 := this h2
  rw [AddMonoidHom.mem_ker, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 h1] at h3
  exact h3

lemma Z0 {a : ℤ} {x : A} (hx : x ∈ Fil 𝒜 a) : x ∈ Z S (1 - 1) a :=
  (mem_Z S).2 ⟨hx, by simpa using D_fil S hx⟩

lemma part2 [GradedRing 𝒜] (p : ℕ) : ∃ e : Hdb S p ≃+ E S 1 (-p), ∀ x : dbClosed S p,
    ∃ hx : (x : A) ∈ Z S 1 (-p), e (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨x, hx⟩ := by
  have hZ : ∀ x ∈ dbClosed S p, x ∈ Z S 1 (-p) := fun x hx => by
    have h0 : S.db x = 0 := hx.2
    exact (mem_Z S).2 ⟨fil_of (by omega) hx.1, by
      rw [D_apply, h0, zero_add]; exact iX_fil S (by omega) hx.1⟩
  have hB : ∀ x ∈ (𝒜 p).map S.db, x ∈ B S 1 (-p) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ Fil 𝒜 (-(p : ℤ) - 1 + 1) := fil_of (by omega) hu
    exact (mem_B S).2 ⟨u, Z0 S hu', -S.iX u, Z0 S (neg_mem (iX_fil S (by omega) hu)), by
      rw [D_apply]; abel⟩
  let f : Hdb S p →+ E S 1 (-p) := desc (AddMonoidHom.id A) hZ hB
  have hf (x : dbClosed S p) : f (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨x, hZ x x.2⟩ := rfl
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩,
    fun x => ⟨hZ x x.2, rfl⟩⟩
  · induction c using QuotientAddGroup.induction_on with | _ x =>
    rw [hf] at hc
    obtain ⟨u, hu, v, hv, h⟩ := (mem_B S).1 ((QuotientAddGroup.eq_zero_iff (N := (B S 1 (-p)).addSubgroupOf (Z S 1 (-p))) ⟨(x : A), hZ x x.2⟩).1 hc)
    replace h : S.D u + v = (x : A) := h
    have hu1 : u ∈ Fil 𝒜 (-(p : ℤ)) := by have := hu.1; rwa [sub_add_cancel] at this
    obtain ⟨u0, hu0, u1, hu1', rfl⟩ := split hu1
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    refine ⟨u0, hu0, ?_⟩
    have hdiff : (x : A) - S.db u0 = 0 := by
      refine disj (p := p) (𝒜 := 𝒜) (sub_mem x.2.1 (S.db_mem p u0 hu0)) ?_
      have : (x : A) - S.db u0 = S.iX u0 + S.D u1 + v := by
        rw [← h, map_add, D_apply S u0]; abel
      rw [this]
      exact add_mem (add_mem (iX_fil S (by omega) hu0) (D_fil S hu1')) hv.1
    exact (sub_eq_zero.1 hdiff).symm
  · induction c using QuotientAddGroup.induction_on with | _ z =>
    obtain ⟨z0, h0, z1, h1, h⟩ := split z.2.1
    have hz : S.D z ∈ Fil 𝒜 (-(p : ℤ) + 1) := z.2.2
    have hdb : S.db z0 = 0 := by
      refine disj (p := p) (𝒜 := 𝒜) (S.db_mem p z0 h0) ?_
      have : S.db z0 = S.D z - S.iX z0 - S.D z1 := by
        rw [← h, map_add, D_apply S z0]; abel
      rw [this]
      exact sub_mem (sub_mem hz (iX_fil S (by omega) h0)) (D_fil S h1)
    refine ⟨QuotientAddGroup.mk ⟨z0, h0, hdb⟩, ?_⟩
    rw [hf]
    refine QuotientAddGroup.eq.2 ?_
    change -z0 + (z : A) ∈ B S 1 (-p)
    rw [← h, neg_add_cancel_left]
    exact (mem_B S).2 ⟨0, zero_mem _, z1, Z0 S h1, by simp⟩

end P347266

theorem OMA.solution : type_of% @OMA.S_mo_347266_c2.main := by
  intro A _ 𝒜 _ S
  exact ⟨fun r _ => P347266.part1 S r, P347266.part2 S⟩
