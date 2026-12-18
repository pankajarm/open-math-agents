import OMAStatements.S_mo_167498

namespace OMA_mo_167498

open OMA.S_mo_167498

-- Part 1: Global Artin homomorphism on the idele group

private lemma listProd_append {G : Type} [CommGroup G] (l1 l2 : List G) :
    listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons a l1 ih => simp [listProd, ih, mul_assoc]

private lemma listProd_one {G : Type} [CommGroup G] (l : List G) (h : ∀ x ∈ l, x = 1) :
    listProd l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listProd]
    rw [h a (by simp), one_mul]
    exact ih (fun x hx => h x (by simp [hx]))

private lemma listProd_map_mul {α G : Type} [CommGroup G] (l : List α) (f g : α → G) :
    listProd (l.map (fun x => f x * g x)) = listProd (l.map f) * listProd (l.map g) := by
  induction l with
  | nil => simp [listProd]
  | cons a l ih =>
    simp only [List.map, listProd, ih]
    rw [mul_assoc, ← mul_assoc (g a), mul_comm (g a) (listProd (l.map f)), mul_assoc, ← mul_assoc]

private lemma listProd_map_inv {α G : Type} [CommGroup G] (l : List α) (f : α → G) :
    listProd (l.map (fun x => (f x)⁻¹)) = (listProd (l.map f))⁻¹ := by
  induction l with
  | nil =>
    simp only [List.map, listProd]
    have h1 : (1 : G)⁻¹ = 1 := by
      have h := mul_inv_cancel (1 : G); rw [one_mul] at h; exact h
    rw [h1]
  | cons a l ih =>
    simp only [List.map, listProd, ih, mul_inv_rev, mul_comm]

private lemma listProd_map_hom {α G H : Type} [CommGroup G] [CommGroup H]
    (φ : G → H) (hφ : IsGroupHom φ) (l : List α) (f : α → G) :
    φ (listProd (l.map f)) = listProd (l.map (fun x => φ (f x))) := by
  induction l with
  | nil => exact hφ.1
  | cons a l ih =>
    simp only [List.map, listProd, hφ.2, ih]

private def listDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then listDedup l else a :: listDedup l

private lemma mem_listDedup {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ listDedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [listDedup]
  | cons a l ih =>
    simp only [listDedup]
    by_cases h : a ∈ l
    · simp only [h, ite_true, ih, List.mem_cons]
      exact ⟨fun hx => Or.inr hx, fun hx => by rcases hx with rfl | hx; exact h; exact hx⟩
    · simp only [h, ite_false, List.mem_cons, ih]

private lemma nodup_listDedup {α : Type} [DecidableEq α] (l : List α) :
    (listDedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [listDedup]
    by_cases h : a ∈ l
    · simp [h, ih]
    · rw [if_neg h, List.nodup_cons]
      exact ⟨fun hm => h ((mem_listDedup l a).mp hm), ih⟩

private lemma listProd_map_erase {α G : Type} [DecidableEq α] [CommGroup G]
    (l : List α) (hl : l.Nodup) (a : α) (ha : a ∈ l) (f : α → G) :
    listProd (l.map f) = f a * listProd ((l.erase a).map f) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.nodup_cons] at hl
    by_cases hba : b = a
    · subst hba
      simp [listProd]
    · have ha' : a ∈ l := by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | h
        · exact absurd rfl hba
        · exact h
      have hbeq : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.map, listProd]
      rw [ih hl.2 ha', ← mul_assoc, mul_comm (f b) (f a), mul_assoc]

private lemma not_mem_erase_of_nodup {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {a : α} :
    a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.nodup_cons] at hl
    by_cases hba : b = a
    · subst hba
      simp [hl.1]
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.mem_cons]
      intro h; rcases h with rfl | h
      · exact hba rfl
      · exact ih hl.2 h

private lemma listProd_map_eq_of_support {α G : Type} [DecidableEq α] [CommGroup G]
    (S1 S2 : List α) (h1 : S1.Nodup) (h2 : S2.Nodup) (f : α → G)
    (hf1 : ∀ x, x ∉ S1 → f x = 1) (hf2 : ∀ x, x ∉ S2 → f x = 1) :
    listProd (S1.map f) = listProd (S2.map f) := by
  induction S1 generalizing S2 f with
  | nil =>
    simp only [List.map, listProd]
    symm
    apply listProd_one
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact hf1 x (by simp)
  | cons a S1 ih =>
    simp only [List.nodup_cons] at h1
    by_cases ha2 : a ∈ S2
    · rw [List.map, listProd, listProd_map_erase S2 h2 a ha2 f]
      congr 1
      let f' : α → G := fun x => if x = a then 1 else f x
      have hmap1 : S1.map f = S1.map f' := by
        apply List.map_congr_left; intro x hx
        have hxa : x ≠ a := fun h => h1.1 (h ▸ hx)
        simp [f', hxa]
      have hmap2 : (S2.erase a).map f = (S2.erase a).map f' := by
        apply List.map_congr_left; intro x hx
        have hxa : x ≠ a := fun h => not_mem_erase_of_nodup h2 (h ▸ hx)
        simp [f', hxa]
      rw [hmap1, hmap2]
      apply ih (S2.erase a) h1.2 (h2.erase a) f'
      · intro x hx
        by_cases hxa : x = a
        · simp [f', hxa]
        · simp only [f', hxa, ite_false]
          exact hf1 x (by simp [hxa, hx])
      · intro x hx
        by_cases hxa : x = a
        · simp [f', hxa]
        · simp only [f', hxa, ite_false]
          exact hf2 x (fun h => hx ((List.mem_erase_of_ne hxa).mpr h))
    · simp only [List.map, listProd, hf2 a ha2, one_mul]
      apply ih S2 h1.2 h2 f
      · intro x hx
        by_cases hxa : x = a
        · rw [hxa]; exact hf2 a ha2
        · exact hf1 x (by simp [hxa, hx])
      · exact hf2

private lemma idele_ext {V : Type} {K : V → Type} [∀ v, CommGroup (K v)]
    {U : ∀ v, UnitSubgroup (K v)} {x y : Idele K U} (h : ∀ v, x.val v = y.val v) : x = y := by
  cases x; cases y; congr; exact funext h

private lemma isGroupHom_inv {G H : Type} [CommGroup G] [CommGroup H]
    {f : G → H} (hf : IsGroupHom f) (a : G) : f a⁻¹ = (f a)⁻¹ := by
  have h1 : f a * f a⁻¹ = 1 := by rw [← hf.2, mul_inv_cancel, hf.1]
  have h2 := congrArg (fun z => (f a)⁻¹ * z) h1
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
  exact h2

private lemma part1 (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
    (U : ∀ v, UnitSubgroup (K v)) (G : Type) [CommGroup G]
    (ψ : ∀ v : V, K v → G)
    (hψ : ∀ v, IsGroupHom (ψ v)) (hunram : IsUnramifiedAE U ψ) :
    ∃ ψK : Idele K U → G,
      (ψK ideleOne = 1 ∧
       (∀ x y : Idele K U, ψK (ideleMul x y) = ψK x * ψK y) ∧
       (∀ x : Idele K U, ψK (ideleInv x) = (ψK x)⁻¹) ∧
       (∀ (v : V) (a : K v), ψK (embedLocal v a) = ψ v a) ∧
       (∀ (S : List V) (x : Idele K U),
          S.Nodup →
          (∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) →
          ψK x = listProd (S.map (fun v => ψ v (x.val v))))) ∧
      ∀ ψK' : Idele K U → G,
        (ψK' ideleOne = 1 ∧
         (∀ x y : Idele K U, ψK' (ideleMul x y) = ψK' x * ψK' y) ∧
         (∀ (v : V) (a : K v), ψK' (embedLocal v a) = ψ v a) ∧
         (∀ x : Idele K U, (∀ v, (U v).mem (x.val v) → ψ v (x.val v) = 1) →
           (∀ v, (U v).mem (x.val v)) → ψK' x = 1)) →
        ∀ x : Idele K U, ψK' x = ψK x := by
  let Sψ : List V := Classical.choose hunram
  have hSψ : ∀ v, v ∉ Sψ → ∀ u, (U v).mem u → ψ v u = 1 := Classical.choose_spec hunram
  let ψK : Idele K U → G := fun x =>
    let Sx : List V := Classical.choose x.fin_support
    listProd ((listDedup (Sψ ++ Sx)).map (fun v => ψ v (x.val v)))
  have hψK_eq : ∀ (S : List V) (x : Idele K U),
      S.Nodup → (∀ v, v ∉ S → ψ v (x.val v) = 1) →
      ψK x = listProd (S.map (fun v => ψ v (x.val v))) := by
    intro S x hS hsupp
    let Sx : List V := Classical.choose x.fin_support
    have hSx : ∀ v, v ∉ Sx → (U v).mem (x.val v) := Classical.choose_spec x.fin_support
    apply listProd_map_eq_of_support (listDedup (Sψ ++ Sx)) S (nodup_listDedup _) hS
    · intro v hv
      rw [mem_listDedup, List.mem_append] at hv
      have h1 : v ∉ Sψ := fun h => hv (Or.inl h)
      have h2 : v ∉ Sx := fun h => hv (Or.inr h)
      exact hSψ v h1 (x.val v) (hSx v h2)
    · exact hsupp
  have hψK_one : ψK ideleOne = 1 := by
    rw [hψK_eq [] ideleOne List.nodup_nil (fun v _ => (hψ v).1)]
    rfl
  have hψK_mul : ∀ x y : Idele K U, ψK (ideleMul x y) = ψK x * ψK y := by
    intro x y
    rcases x.fin_support with ⟨Sx, hSx⟩
    rcases y.fin_support with ⟨Sy, hSy⟩
    let S := listDedup (Sψ ++ Sx ++ Sy)
    have hSn : S.Nodup := nodup_listDedup _
    have h1 : ∀ v, v ∉ S → ψ v (x.val v) = 1 := fun v hv => by
      simp only [S, mem_listDedup, List.mem_append] at hv
      exact hSψ v (fun h => hv (Or.inl (Or.inl h))) (x.val v) (hSx v (fun h => hv (Or.inl (Or.inr h))))
    have h2 : ∀ v, v ∉ S → ψ v (y.val v) = 1 := fun v hv => by
      simp only [S, mem_listDedup, List.mem_append] at hv
      exact hSψ v (fun h => hv (Or.inl (Or.inl h))) (y.val v) (hSy v (fun h => hv (Or.inr h)))
    have h12 : ∀ v, v ∉ S → ψ v ((ideleMul x y).val v) = 1 := fun v hv => by
      simp only [ideleMul, (hψ v).2, h1 v hv, h2 v hv, mul_one]
    rw [hψK_eq S (ideleMul x y) hSn h12, hψK_eq S x hSn h1, hψK_eq S y hSn h2, ← listProd_map_mul]
    congr 1; apply List.map_congr_left; intro v _; exact (hψ v).2 (x.val v) (y.val v)
  have hψK_inv : ∀ x : Idele K U, ψK (ideleInv x) = (ψK x)⁻¹ := by
    intro x
    have h1 : ψK x * ψK (ideleInv x) = 1 := by
      rw [← hψK_mul]
      have heq : ideleMul x (ideleInv x) = ideleOne := idele_ext (fun v => mul_inv_cancel (x.val v))
      rw [heq, hψK_one]
    have h2 := congrArg (fun z => (ψK x)⁻¹ * z) h1
    rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
    exact h2
  have hψK_embed : ∀ (v : V) (a : K v), ψK (embedLocal v a) = ψ v a := by
    intro v a
    rw [hψK_eq [v] (embedLocal v a) (by simp) (fun w hw => by
      have hne : w ≠ v := fun h => hw (by simp [h])
      simp [embedLocal, hne, (hψ w).1])]
    simp [listProd, embedLocal]
  have hψK_supp : ∀ (S : List V) (x : Idele K U), S.Nodup →
      (∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) →
      ψK x = listProd (S.map (fun v => ψ v (x.val v))) := by
    intro S x hS h
    exact hψK_eq S x hS (fun v hv => (h v hv).2 (x.val v) (h v hv).1)
  refine ⟨ψK, ⟨hψK_one, hψK_mul, hψK_inv, hψK_embed, hψK_supp⟩, ?_⟩
  intro ψK' ⟨h1', hmul', hembed', hunit'⟩ x
  rcases x.fin_support with ⟨Sx, hSx⟩
  let S := listDedup (Sψ ++ Sx)
  have hSn : S.Nodup := nodup_listDedup _
  -- Decompose x = (∏_{v ∈ S} embedLocal v (x.val v)) * x_rest where x_rest has val = 1 on S and x.val outside S!
  let xRest : Idele K U :=
    { val := fun v => if v ∈ S then 1 else x.val v
      fin_support := ⟨[], fun v _ => by
        by_cases hv : v ∈ S
        · simp [hv, (U v).one_mem]
        · simp only [hv, ite_false]
          simp only [S, mem_listDedup, List.mem_append] at hv
          exact hSx v (fun h => hv (Or.inr h))⟩ }
  have hxRest_unit : ∀ v, (U v).mem (xRest.val v) := fun v => by
    by_cases hv : v ∈ S
    · simp [xRest, hv, (U v).one_mem]
    · simp only [xRest, hv, ite_false]
      simp only [S, mem_listDedup, List.mem_append] at hv
      exact hSx v (fun h => hv (Or.inr h))
  have hxRest_triv : ∀ v, (U v).mem (xRest.val v) → ψ v (xRest.val v) = 1 := fun v _ => by
    by_cases hv : v ∈ S
    · simp [xRest, hv, (hψ v).1]
    · simp only [xRest, hv, ite_false]
      simp only [S, mem_listDedup, List.mem_append] at hv
      exact hSψ v (fun h => hv (Or.inl h)) (x.val v) (hSx v (fun h => hv (Or.inr h)))
  -- Prove by induction on any Nodup list T that multiplying embedLocal over T gives listProd!
  have hprod : ∀ (T : List V) (y z : Idele K U), T.Nodup →
      (∀ v ∈ T, y.val v = 1) →
      (∀ v, z.val v = if v ∈ T then x.val v else y.val v) →
      ψK' z = listProd (T.map (fun v => ψ v (x.val v))) * ψK' y := by
    intro T
    induction T with
    | nil =>
      intro y z _ _ hz
      have heq : z = y := idele_ext (fun v => by simpa using hz v)
      simp only [heq, List.map, listProd, one_mul]
    | cons a T ih =>
      intro y z hT hy hz
      simp only [List.nodup_cons] at hT
      let zT : Idele K U :=
        { val := fun v => if v ∈ T then x.val v else y.val v
          fin_support := by
            rcases y.fin_support with ⟨Sy, hSy⟩
            exact ⟨T ++ Sy, fun v hv => by
              have h1 : v ∉ T := fun h => hv (List.mem_append_left Sy h)
              have h2 : v ∉ Sy := fun h => hv (List.mem_append_right T h)
              simp [h1, hSy v h2]⟩ }
      have heq : z = ideleMul (embedLocal a (x.val a)) zT := by
        apply idele_ext; intro v
        rw [hz v]
        by_cases hva : v = a
        · subst hva
          have hya : y.val v = 1 := hy v (by simp)
          simp [ideleMul, embedLocal, zT, hT.1, hya]
        · simp [ideleMul, embedLocal, zT, hva]
      rw [heq, hmul', hembed', ih y zT hT.2 (fun v hv => hy v (by simp [hv])) (fun _ => rfl),
        List.map, listProd, mul_assoc]
  have hres := hprod S xRest x hSn (fun v hv => by simp [xRest, hv])
    (fun v => by by_cases hv : v ∈ S <;> simp [xRest, hv])
  rw [hunit' xRest hxRest_triv hxRest_unit, mul_one] at hres
  rw [hres, hψK_eq S x hSn (fun v hv => by
    simp only [S, mem_listDedup, List.mem_append] at hv
    exact hSψ v (fun h => hv (Or.inl h)) (x.val v) (hSx v (fun h => hv (Or.inr h))))]

-- Part 2: Density in profinite inverse system

private def buildIdele {V : Type} [DecidableEq V] {K : V → Type} [∀ v, CommGroup (K v)]
    {U : ∀ v, UnitSubgroup (K v)} : List (Sigma K) → Idele K U
  | [] => ideleOne
  | p :: ps => ideleMul (embedLocal p.1 p.2) (buildIdele ps)

private lemma part2 (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
    (U : ∀ v, UnitSubgroup (K v)) (I : Type) (sys : ProfiniteSystem I)
    (ψ : ∀ (i : I) (v : V), K v → sys.G i)
    (hψ : ∀ i v, @IsGroupHom (K v) (sys.G i) _ (sys.instG i) (ψ i v))
    (hunram : ∀ i, @IsUnramifiedAE V K _ U (sys.G i) (sys.instG i) (ψ i))
    (hcompat : ∀ {i j : I} (h : sys.le i j) (v : V) (a : K v), sys.proj h (ψ j v a) = ψ i v a)
    (hsurj : ∀ (i : I) (g : sys.G i), ∃ lim : ProfiniteLim sys, lim.val i = g) :
    ∃ ψ_ab : Idele K U → ProfiniteLim sys,
      (∀ i v a, (ψ_ab (embedLocal v a)).val i = ψ i v a) ∧
      (IsDenseInProfinite (fun g => ∃ x : Idele K U, ψ_ab x = g) ↔
       ∀ (i : I) (g : sys.G i),
         @InGeneratedByLocalImages V K _ (sys.G i) (sys.instG i) (ψ i) g) := by
  let ψK : ∀ i : I, Idele K U → sys.G i := fun i =>
    @Classical.choose _ _ (@part1 V _ K _ U (sys.G i) (sys.instG i) (ψ i) (hψ i) (hunram i))
  have hψK : ∀ i : I,
      (ψK i ideleOne = (@One.one _ (sys.instG i).toOne) ∧
       (∀ x y, ψK i (ideleMul x y) = (@Mul.mul _ (sys.instG i).toMul (ψK i x) (ψK i y))) ∧
       (∀ x, ψK i (ideleInv x) = (@Inv.inv _ (sys.instG i).toInv (ψK i x))) ∧
       (∀ v a, ψK i (embedLocal v a) = ψ i v a) ∧
       (∀ (S : List V) (x : Idele K U), S.Nodup →
         (∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ i v u = (@One.one _ (sys.instG i).toOne)) →
         ψK i x = @listProd (sys.G i) (sys.instG i) (S.map (fun v => ψ i v (x.val v))))) := fun i =>
    (@Classical.choose_spec _ _ (@part1 V _ K _ U (sys.G i) (sys.instG i) (ψ i) (hψ i) (hunram i))).1
  have hψK_compat : ∀ {i j : I} (h : sys.le i j) (x : Idele K U),
      sys.proj h (ψK j x) = ψK i x := by
    intro i j h x
    let _ : CommGroup (sys.G i) := sys.instG i
    let _ : CommGroup (sys.G j) := sys.instG j
    rcases hunram i with ⟨Si, hSi⟩
    rcases hunram j with ⟨Sj, hSj⟩
    rcases x.fin_support with ⟨Sx, hSx⟩
    let S := listDedup (Si ++ Sj ++ Sx)
    have hSn : S.Nodup := nodup_listDedup _
    have hcond_i : ∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ i v u = 1 := fun v hv => by
      simp only [S, mem_listDedup, List.mem_append] at hv
      exact ⟨hSx v (fun h => hv (Or.inr h)), hSi v (fun h => hv (Or.inl (Or.inl h)))⟩
    have hcond_j : ∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ j v u = 1 := fun v hv => by
      simp only [S, mem_listDedup, List.mem_append] at hv
      exact ⟨hSx v (fun h => hv (Or.inr h)), hSj v (fun h => hv (Or.inl (Or.inr h)))⟩
    rw [(hψK j).2.2.2.2 S x hSn hcond_j, (hψK i).2.2.2.2 S x hSn hcond_i,
        listProd_map_hom (sys.proj h) (sys.proj_hom h)]
    congr 1; apply List.map_congr_left; intro v _; exact hcompat h v (x.val v)
  let ψ_ab : Idele K U → ProfiniteLim sys := fun x =>
    { val := fun i => ψK i x
      compat := fun h => hψK_compat h x }
  refine ⟨ψ_ab, fun i v a => (hψK i).2.2.2.1 v a, ?_⟩
  constructor
  · intro hdense i g
    let _ : CommGroup (sys.G i) := sys.instG i
    obtain ⟨lim, hlim⟩ := hsurj i g
    obtain ⟨h, ⟨x, rfl⟩, hval⟩ := hdense lim i
    rcases hunram i with ⟨Si, hSi⟩
    rcases x.fin_support with ⟨Sx, hSx⟩
    let S := listDedup (Si ++ Sx)
    have hSn : S.Nodup := nodup_listDedup _
    have hcond : ∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ i v u = 1 := fun v hv => by
      simp only [S, mem_listDedup, List.mem_append] at hv
      exact ⟨hSx v (fun h => hv (Or.inr h)), hSi v (fun h => hv (Or.inl h))⟩
    refine ⟨S.map (fun v => ⟨v, x.val v⟩), ?_⟩
    rw [List.map_map]
    change listProd (S.map (fun v => ψ i v (x.val v))) = g
    rw [← (hψK i).2.2.2.2 S x hSn hcond]
    exact hval.trans hlim
  · intro hgen lim i
    let _ : CommGroup (sys.G i) := sys.instG i
    obtain ⟨l, hl⟩ := hgen i (lim.val i)
    have hbuild : ∀ l : List (Sigma K), ψK i (buildIdele (U := U) l) = listProd (l.map (fun p => ψ i p.1 p.2)) := by
      intro l
      induction l with
      | nil => exact (hψK i).1
      | cons p ps ih =>
        simp only [buildIdele, List.map, listProd]
        rw [(hψK i).2.1, (hψK i).2.2.2.1, ih]
        rfl
    refine ⟨ψ_ab (buildIdele (U := U) l), ⟨buildIdele (U := U) l, rfl⟩, ?_⟩
    exact (hbuild l).trans hl

-- Part 3: Local-twist obstruction

private lemma part3 (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
    (U : ∀ v, UnitSubgroup (K v)) (G : Type) [CommGroup G]
    (K_glob : Type) (diag : K_glob → Idele K U)
    (ψ : ∀ v : V, K v → G) (ψK : Idele K U → G)
    (hψ : ∀ v, IsGroupHom (ψ v)) (hunram : IsUnramifiedAE U ψ)
    (hψK : ψK ideleOne = 1 ∧
      (∀ x y : Idele K U, ψK (ideleMul x y) = ψK x * ψK y) ∧
      (∀ (v : V) (a : K v), ψK (embedLocal v a) = ψ v a) ∧
      (∀ (S : List V) (x : Idele K U),
        S.Nodup →
        (∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) →
        ψK x = listProd (S.map (fun v => ψ v (x.val v)))))
    (hrec : ∀ x : K_glob, ψK (diag x) = 1)
    (v₀ : V) (α α_inv : G → G) (x₀ : K_glob)
    (hα : IsGroupHom α) (_hα_inv : IsGroupHom α_inv)
    (hinv1 : ∀ g : G, α_inv (α g) = g) (_hinv2 : ∀ g : G, α (α_inv g) = g)
    (hne : α (ψ v₀ ((diag x₀).val v₀)) ≠ ψ v₀ ((diag x₀).val v₀)) :
    ∃ (ψ' : ∀ v : V, K v → G) (ψK' : Idele K U → G),
      (∀ v, IsGroupHom (ψ' v)) ∧
      IsUnramifiedAE U ψ' ∧
      (∀ v (a : K v), ψ' v a = 1 ↔ ψ v a = 1) ∧
      (∀ v, (∀ u, (U v).mem u → ψ' v u = 1) ↔ (∀ u, (U v).mem u → ψ v u = 1)) ∧
      (∀ (v : V) (a : K v), ψK' (embedLocal v a) = ψ' v a) ∧
      (∀ x y : Idele K U, ψK' (ideleMul x y) = ψK' x * ψK' y) ∧
      ψK' (diag x₀) ≠ 1 := by
  let ψ' : ∀ v : V, K v → G := fun v a => if v = v₀ then α (ψ v a) else ψ v a
  let ψK' : Idele K U → G := fun x => ψK x * (ψ v₀ (x.val v₀))⁻¹ * α (ψ v₀ (x.val v₀))
  have hker : ∀ v (a : K v), ψ' v a = 1 ↔ ψ v a = 1 := by
    intro v a
    simp only [ψ']
    by_cases hv : v = v₀
    · simp only [hv, ite_true]
      constructor
      · intro h
        have := congrArg α_inv h
        rw [hinv1, _hα_inv.1] at this
        exact this
      · intro h; rw [h, hα.1]
    · simp [hv]
  refine ⟨ψ', ψK', ?_, ?_, hker, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = v₀
    · exact ⟨by simp [ψ', hv, (hψ v).1, hα.1], fun a b => by simp [ψ', hv, (hψ v).2, hα.2]⟩
    · exact ⟨by simp [ψ', hv, (hψ v).1], fun a b => by simp [ψ', hv, (hψ v).2]⟩
  · rcases hunram with ⟨S, hS⟩
    refine ⟨S, fun v hv u hu => (hker v u).mpr (hS v hv u hu)⟩
  · intro v
    exact ⟨fun h u hu => (hker v u).mp (h u hu), fun h u hu => (hker v u).mpr (h u hu)⟩
  · intro v a
    simp only [ψK', hψK.2.2.1, ψ']
    by_cases hv : v = v₀
    · subst hv
      simp [embedLocal, mul_inv_cancel]
    · have hne' : v₀ ≠ v := Ne.symm hv
      have h1inv : (1 : G)⁻¹ = 1 := by
        have h := mul_inv_cancel (1 : G); rw [one_mul] at h; exact h
      simp [embedLocal, hv, hne', (hψ v₀).1, hα.1, h1inv]
  · intro x y
    simp only [ψK']
    rw [hψK.2.1]
    simp only [ideleMul, (hψ v₀).2, hα.2, mul_inv_rev, mul_assoc]
    have mlc : ∀ a b c : G, a * (b * c) = b * (a * c) := fun a b c => by
      rw [← mul_assoc, mul_comm a b, mul_assoc]
    rw [mlc (ψK y) (ψ v₀ (y.val v₀))⁻¹,
        mlc (ψK y) (ψ v₀ (x.val v₀))⁻¹,
        mlc (ψK y) (α (ψ v₀ (x.val v₀))),
        mlc (ψ v₀ (y.val v₀))⁻¹ (ψ v₀ (x.val v₀))⁻¹,
        mlc (ψ v₀ (y.val v₀))⁻¹ (α (ψ v₀ (x.val v₀))),
        mlc (ψ v₀ (y.val v₀))⁻¹ (ψK y)]
  · intro h1
    simp only [ψK', hrec x₀, one_mul] at h1
    have h2 := congrArg (fun z => ψ v₀ ((diag x₀).val v₀) * z) h1
    rw [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at h2
    exact hne h2

-- Part 4: Polynomial irreducible factorization over any Field k

section PolyFact

variable {k : Type} [Field k] [DecidableEq k]

omit [DecidableEq k] in
private lemma f_one_ne_zero : (1 : k) ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne k
  intro h
  apply hxy
  rw [← one_mul x, ← one_mul y, h, zero_mul, zero_mul]

omit [DecidableEq k] in
private lemma f_inv_ne_zero {c : k} (hc : c ≠ 0) : c⁻¹ ≠ 0 :=
  fun h => f_one_ne_zero (by rw [← mul_inv_cancel₀ hc, h, mul_zero])

omit [DecidableEq k] in
private lemma f_mul_ne_zero {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => hb (by rw [← one_mul b, ← mul_inv_cancel₀ ha, mul_comm a a⁻¹, mul_assoc, h, mul_zero])

private lemma polyTrim_idem (p : Poly k) : polyTrim (polyTrim p) = polyTrim p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [polyTrim]
    by_cases h : polyTrim l = [] ∧ a = 0
    · simp [h, polyTrim]
    · simp [h, polyTrim, ih]

private lemma polyTrim_ne_nil_last (p : Poly k) (h : polyTrim p ≠ []) :
    polyLead p ≠ 0 := by
  induction p with
  | nil => exact absurd rfl h
  | cons a l ih =>
    simp only [polyTrim] at h
    by_cases h0 : polyTrim l = [] ∧ a = 0
    · simp [h0] at h
    · simp only [polyLead, polyTrim, h0, ite_false, List.reverse_cons]
      cases hl : polyTrim l with
      | nil =>
        have ha : a ≠ 0 := fun ha0 => h0 ⟨hl, ha0⟩
        simp [ha]
      | cons b bs =>
        have hlne : polyTrim l ≠ [] := by rw [hl]; exact List.cons_ne_nil _ _
        have hih := ih hlne
        simp only [polyLead, hl] at hih
        cases hrev : (b :: bs).reverse with
        | nil =>
          have := congrArg List.length hrev
          simp at this
        | cons c cs =>
          rw [hrev] at hih
          simp [hih]

private lemma polyTrim_scale_zero (p : Poly k) : polyTrim (polyScale (0 : k) p) = [] := by
  induction p with
  | nil => rfl
  | cons a l ih => simp [polyScale, polyTrim, ih]

private lemma polyTrim_scale_ne_zero (c : k) (hc : c ≠ 0) (p : Poly k) :
    polyTrim (polyScale c p) = polyScale c (polyTrim p) := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [polyScale, polyTrim, ih]
    by_cases h : polyTrim l = [] ∧ a = 0
    · simp [h, polyScale]
    · have h' : ¬ (polyScale c (polyTrim l) = [] ∧ c * a = 0) := by
        rintro ⟨hs, hca⟩
        apply h
        constructor
        · cases hl : polyTrim l with
          | nil => rfl
          | cons b bs => rw [hl] at hs; simp [polyScale] at hs
        · rw [← one_mul a, ← mul_inv_cancel₀ hc, mul_comm c c⁻¹, mul_assoc, hca, mul_zero]
      simp [h, h', polyScale]

omit [DecidableEq k] in
private lemma length_polyScale (c : k) (p : Poly k) : (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyScale, ih]

private lemma polyDeg_scale (c : k) (hc : c ≠ 0) (p : Poly k) :
    polyDeg (polyScale c p) = polyDeg p := by
  simp only [polyDeg, polyTrim_scale_ne_zero c hc p, length_polyScale]

omit [DecidableEq k] in
private lemma polyScale_one (p : Poly k) : polyScale (1 : k) p = p := by
  induction p with
  | nil => rfl
  | cons a l ih => simp [polyScale, ih]

omit [DecidableEq k] in
private lemma polyScale_mul (c d : k) (p : Poly k) :
    polyScale c (polyScale d p) = polyScale (c * d) p := by
  induction p with
  | nil => rfl
  | cons a l ih => simp [polyScale, ih, mul_assoc]

omit [DecidableEq k] in
private lemma polyScale_add (c : k) (p q : Poly k) :
    polyScale c (polyAdd p q) = polyAdd (polyScale c p) (polyScale c q) := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyScale]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyScale]
    | cons b q => simp [polyAdd, polyScale, mul_add, ih]

omit [DecidableEq k] in
private lemma polyScale_mul_left (c : k) (p q : Poly k) :
    polyMul (polyScale c p) q = polyScale c (polyMul p q) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyScale, polyMul, ih, polyScale_add, polyScale_mul]
    simp

omit [DecidableEq k] in
private lemma polyScale_mul_right (c : k) (p q : Poly k) :
    polyMul p (polyScale c q) = polyScale c (polyMul p q) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul, ih, polyScale_add, polyScale_mul]
    rw [mul_comm a c]
    simp [polyScale]

omit [DecidableEq k] in
private lemma polyAdd_nil_right (p : Poly k) : polyAdd p [] = p := by
  cases p <;> rfl

-- Coefficient-level view of Poly k to prove polyDeg_mul and polyTrim_mul cleanly!
private def polyCoeff : Poly k → Nat → k
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => polyCoeff l n

private lemma polyCoeff_trim (p : Poly k) (n : Nat) : polyCoeff (polyTrim p) n = polyCoeff p n := by
  induction p generalizing n with
  | nil => rfl
  | cons a l ih =>
    simp only [polyTrim]
    by_cases h : polyTrim l = [] ∧ a = 0
    · simp only [h]
      cases n with
      | zero => simp [polyCoeff]
      | succ n =>
        simp only [polyCoeff]
        rw [← ih n, h.1]; rfl
    · simp only [h, ite_false]
      cases n with
      | zero => rfl
      | succ n => exact ih n

private lemma polyTrim_eq_nil_of_coeff_zero (p : Poly k) (h : ∀ n, polyCoeff p n = 0) :
    polyTrim p = [] := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    have ha0 : a = 0 := h 0
    simp [polyTrim, ha0, ih (fun n => h (n + 1))]

private lemma polyTrim_eq_iff_coeff (p q : Poly k) :
    polyTrim p = polyTrim q ↔ ∀ n, polyCoeff p n = polyCoeff q n := by
  constructor
  · intro h n
    rw [← polyCoeff_trim p n, ← polyCoeff_trim q n, h]
  · intro h
    have htr : ∀ a b : Poly k, polyTrim a = a → polyTrim b = b → (∀ n, polyCoeff a n = polyCoeff b n) → a = b := by
      intro a
      induction a with
      | nil =>
        intro b _ hb hcoeff
        have hb0 : polyTrim b = [] := polyTrim_eq_nil_of_coeff_zero b (fun n => (hcoeff n).symm)
        rw [← hb, hb0]
      | cons x xs ih =>
        intro b ha hb hcoeff
        cases b with
        | nil =>
          have ha0 : polyTrim (x :: xs) = [] := polyTrim_eq_nil_of_coeff_zero (x :: xs) hcoeff
          rw [← ha, ha0]
        | cons y ys =>
          have hxy : x = y := hcoeff 0
          have hxs_t : polyTrim xs = xs := by
            simp only [polyTrim] at ha
            by_cases h0 : polyTrim xs = [] ∧ x = 0
            · simp [h0] at ha
            · simp only [h0, ite_false] at ha
              exact (List.cons.inj ha).2
          have hys_t : polyTrim ys = ys := by
            simp only [polyTrim] at hb
            by_cases h0 : polyTrim ys = [] ∧ y = 0
            · simp [h0] at hb
            · simp only [h0, ite_false] at hb
              exact (List.cons.inj hb).2
          rw [hxy, ih ys hxs_t hys_t (fun n => hcoeff (n + 1))]
    exact htr (polyTrim p) (polyTrim q) (polyTrim_idem p) (polyTrim_idem q)
      (fun n => by rw [polyCoeff_trim, polyCoeff_trim]; exact h n)

omit [DecidableEq k] in
private lemma polyCoeff_scale (c : k) (p : Poly k) (n : Nat) :
    polyCoeff (polyScale c p) n = c * polyCoeff p n := by
  induction p generalizing n with
  | nil => simp [polyScale, polyCoeff]
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

omit [DecidableEq k] in
private lemma polyCoeff_add (p q : Poly k) (n : Nat) :
    polyCoeff (polyAdd p q) n = polyCoeff p n + polyCoeff q n := by
  induction p generalizing q n with
  | nil => simp [polyAdd, polyCoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b q =>
      cases n with
      | zero => rfl
      | succ n => exact ih q n

private def sumNatK : Nat → (Nat → k) → k
  | 0, _ => 0
  | n + 1, f => sumNatK n f + f n

omit [DecidableEq k] in
private lemma sumNatK_zero (n : Nat) (f : Nat → k) (hf : ∀ i, i < n → f i = 0) :
    sumNatK n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatK, ih (fun i hi => hf i (by omega)), hf n (by omega), add_zero]

omit [DecidableEq k] in
private lemma sumNatK_congr (n : Nat) (f g : Nat → k) (h : ∀ i, i < n → f i = g i) :
    sumNatK n f = sumNatK n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatK, ih (fun i hi => h i (by omega)), h n (by omega)]

omit [DecidableEq k] in
private lemma sumNatK_succ_zero (n : Nat) (f : Nat → k) :
    sumNatK (n + 1) f = f 0 + sumNatK n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNatK]
  | succ n ih =>
    rw [sumNatK, ih, add_assoc]
    rfl

omit [DecidableEq k] in
private lemma sumNatK_single (n i₀ : Nat) (hi₀ : i₀ < n) (f : Nat → k)
    (h0 : ∀ i, i < n → i ≠ i₀ → f i = 0) :
    sumNatK n f = f i₀ := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumNatK]
    by_cases h : i₀ = n
    · subst h
      rw [sumNatK_zero i₀ f (fun i hi => h0 i (by omega) (by omega)), zero_add]
    · rw [ih (by omega) (fun i hi hne => h0 i (by omega) hne), h0 n (by omega) (Ne.symm h), add_zero]

omit [DecidableEq k] in
private lemma polyCoeff_mul (p q : Poly k) (n : Nat) :
    polyCoeff (polyMul p q) n = sumNatK (n + 1) (fun i => polyCoeff p i * polyCoeff q (n - i)) := by
  induction p generalizing n with
  | nil =>
    simp only [polyMul, polyCoeff]
    symm
    exact sumNatK_zero (n + 1) _ (fun i _ => by simp)
  | cons a p ih =>
    simp only [polyMul, polyCoeff_add, polyCoeff_scale]
    cases n with
    | zero =>
      simp [polyCoeff, sumNatK]
    | succ n =>
      rw [sumNatK_succ_zero (n + 1)]
      simp only [polyCoeff, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [ih n]

private lemma polyCoeff_of_gt_deg (p : Poly k) (n : Nat) (h : polyDeg p < n) :
    polyCoeff p n = 0 := by
  rw [← polyCoeff_trim]
  have hlen : ∀ (l : Poly k) (m : Nat), l.length ≤ m → polyCoeff l m = 0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro m hle
      cases m with
      | zero => simp at hle
      | succ m => exact ih m (by simp only [List.length_cons] at hle; omega)
  apply hlen
  simp only [polyDeg] at h
  omega

private lemma polyCoeff_deg_eq_lead (p : Poly k) (h : polyTrim p ≠ []) :
    polyCoeff p (polyDeg p) = polyLead p := by
  rw [← polyCoeff_trim]
  have haux : ∀ l : Poly k, l ≠ [] → polyCoeff l (l.length - 1) = match l.reverse with | [] => 0 | a :: _ => a := by
    intro l hl
    induction l with
    | nil => exact absurd rfl hl
    | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b bs =>
        have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
        have hih := ih hne
        simp only [List.length_cons, Nat.add_sub_cancel, polyCoeff] at hih ⊢
        cases hrev : (b :: bs).reverse with
        | nil =>
          have := congrArg List.length hrev; simp at this
        | cons c cs =>
          rw [hrev] at hih
          rw [List.reverse_cons, hrev]
          exact hih
  exact haux (polyTrim p) h

private lemma polyTrim_mul_ne_nil (a b : Poly k) (ha : polyTrim a ≠ []) (hb : polyTrim b ≠ []) :
    polyTrim (polyMul a b) ≠ [] ∧ polyDeg (polyMul a b) = polyDeg a + polyDeg b := by
  have hlead_a : polyCoeff a (polyDeg a) ≠ 0 := by
    rw [polyCoeff_deg_eq_lead a ha]; exact polyTrim_ne_nil_last a ha
  have hlead_b : polyCoeff b (polyDeg b) ≠ 0 := by
    rw [polyCoeff_deg_eq_lead b hb]; exact polyTrim_ne_nil_last b hb
  have hcoeff_top : polyCoeff (polyMul a b) (polyDeg a + polyDeg b) =
      polyCoeff a (polyDeg a) * polyCoeff b (polyDeg b) := by
    rw [polyCoeff_mul]
    have h1 := sumNatK_single (polyDeg a + polyDeg b + 1) (polyDeg a) (by omega)
      (fun i => polyCoeff a i * polyCoeff b (polyDeg a + polyDeg b - i))
      (fun i _ hne => by
        by_cases hgt : polyDeg a < i
        · rw [polyCoeff_of_gt_deg a i hgt, zero_mul]
        · have hgtb : polyDeg b < polyDeg a + polyDeg b - i := by omega
          rw [polyCoeff_of_gt_deg b _ hgtb, mul_zero])
    rw [h1, Nat.add_sub_cancel_left]
  have htop_ne : polyCoeff (polyMul a b) (polyDeg a + polyDeg b) ≠ 0 := by
    rw [hcoeff_top]; exact f_mul_ne_zero hlead_a hlead_b
  have hne : polyTrim (polyMul a b) ≠ [] := by
    intro heq
    have := polyCoeff_trim (polyMul a b) (polyDeg a + polyDeg b)
    rw [heq] at this
    exact htop_ne this.symm
  have hzero_above : ∀ n, polyDeg a + polyDeg b < n → polyCoeff (polyMul a b) n = 0 := by
    intro n hn
    rw [polyCoeff_mul]
    apply sumNatK_zero
    intro i _
    by_cases hgt : polyDeg a < i
    · rw [polyCoeff_of_gt_deg a i hgt, zero_mul]
    · have hgtb : polyDeg b < n - i := by omega
      rw [polyCoeff_of_gt_deg b _ hgtb, mul_zero]
  refine ⟨hne, ?_⟩
  by_cases hlt : polyDeg (polyMul a b) < polyDeg a + polyDeg b
  · exact absurd (polyCoeff_of_gt_deg (polyMul a b) (polyDeg a + polyDeg b) hlt) htop_ne
  · by_cases hgt : polyDeg a + polyDeg b < polyDeg (polyMul a b)
    · exfalso
      have h1 := hzero_above (polyDeg (polyMul a b)) hgt
      rw [polyCoeff_deg_eq_lead _ hne] at h1
      exact polyTrim_ne_nil_last _ hne h1
    · omega

private lemma polyTrim_mul_congr (a1 a2 b1 b2 : Poly k)
    (ha : polyTrim a1 = polyTrim a2) (hb : polyTrim b1 = polyTrim b2) :
    polyTrim (polyMul a1 b1) = polyTrim (polyMul a2 b2) := by
  rw [polyTrim_eq_iff_coeff] at ha hb ⊢
  intro n
  rw [polyCoeff_mul, polyCoeff_mul]
  apply sumNatK_congr
  intro i _
  rw [ha i, hb (n - i)]

private lemma polyTrim_mul_one (p : Poly k) : polyTrim (polyMul p [1]) = polyTrim p := by
  rw [polyTrim_eq_iff_coeff]
  intro n
  rw [polyCoeff_mul]
  have h1 := sumNatK_single (n + 1) n (by omega)
    (fun i => polyCoeff p i * polyCoeff ([1] : Poly k) (n - i))
    (fun i hi hne => by
      have hpos : 0 < n - i := by omega
      cases h : n - i with
      | zero => omega
      | succ m => simp [polyCoeff])
  rw [h1, Nat.sub_self]
  simp [polyCoeff]

private lemma polyTrim_mul_assoc (a b c : Poly k) :
    polyTrim (polyMul (polyMul a b) c) = polyTrim (polyMul a (polyMul b c)) := by
  rw [polyTrim_eq_iff_coeff]
  have haux : ∀ x y z : Poly k, ∀ n, polyCoeff (polyMul (polyMul x y) z) n = polyCoeff (polyMul x (polyMul y z)) n := by
    intro x
    induction x with
    | nil => intro y z n; simp [polyMul, polyCoeff]
    | cons r x ih =>
      intro y z n
      have hmul_add : ∀ u v w : Poly k, ∀ m,
          polyCoeff (polyMul (polyAdd u v) w) m = polyCoeff (polyMul u w) m + polyCoeff (polyMul v w) m := by
        intro u v w m
        rw [polyCoeff_mul, polyCoeff_mul, polyCoeff_mul]
        have hsum_add : ∀ t (f g : Nat → k), sumNatK t (fun i => f i + g i) = sumNatK t f + sumNatK t g := by
          intro t f g
          induction t with
          | zero => simp [sumNatK]
          | succ t iht => simp only [sumNatK, iht]; rw [add_assoc, ← add_assoc (sumNatK t g), add_comm (sumNatK t g), add_assoc, ← add_assoc]
        rw [← hsum_add]
        apply sumNatK_congr; intro i _
        rw [polyCoeff_add, add_mul]
      simp only [polyMul, hmul_add, polyCoeff_add, polyScale_mul_left, polyCoeff_scale]
      congr 1
      cases n with
      | zero => simp [polyCoeff]
      | succ n =>
        simp only [zero_mul, zero_add]
        have h1 : ∀ u : Poly k, polyCoeff (0 :: u) (n + 1) = polyCoeff u n := fun _ => rfl
        rw [h1, ih y z n]
        rfl
  exact haux a b c

private lemma polyTrim_prod_append (l1 l2 : List (Poly k)) :
    polyTrim (polyProd (l1 ++ l2)) = polyTrim (polyMul (polyProd l1) (polyProd l2)) := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, polyProd]
    rw [polyTrim_eq_iff_coeff]
    intro n
    simp only [polyMul, polyScale_one, polyCoeff_add]
    cases n <;> simp [polyCoeff]
  | cons p l1 ih =>
    simp only [List.cons_append, polyProd]
    rw [polyTrim_mul_congr p p _ _ rfl ih, ← polyTrim_mul_assoc]

private lemma polyTrim_prod_ne_nil (ps : List (Poly k)) (h : ∀ p ∈ ps, polyIsMonic p) :
    polyTrim (polyProd ps) ≠ [] ∧ polyDeg (polyProd ps) = natListSum (ps.map polyDeg) := by
  induction ps with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp [polyProd, polyTrim, f_one_ne_zero]
    · simp [polyProd, polyDeg, polyTrim, natListSum, f_one_ne_zero]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    have hmul := polyTrim_mul_ne_nil p (polyProd ps) hp.1 hps.1
    refine ⟨hmul.1, ?_⟩
    simp only [polyProd, List.map, natListSum, hmul.2, hps.2]

private lemma poly_factorization (f : Poly k) (hf : polyTrim f ≠ []) :
    ∃ (c : k) (ps : List (Poly k)),
      c ≠ 0 ∧ (∀ p ∈ ps, polyIsMonic p ∧ polyIsIrred p) ∧
      polyTrim f = polyTrim (polyScale c (polyProd ps)) ∧
      natListSum (ps.map polyDeg) = polyDeg f := by
  -- Strong induction on polyDeg f
  suffices ∀ d : Nat, ∀ f : Poly k, polyTrim f ≠ [] → polyDeg f ≤ d →
      ∃ (c : k) (ps : List (Poly k)),
        c ≠ 0 ∧ (∀ p ∈ ps, polyIsMonic p ∧ polyIsIrred p) ∧
        polyTrim f = polyTrim (polyScale c (polyProd ps)) ∧
        natListSum (ps.map polyDeg) = polyDeg f by
    exact this (polyDeg f) f hf (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro f hf hdeg
    have hlen : (polyTrim f).length = 1 := by
      simp only [polyDeg] at hdeg
      cases htr : polyTrim f with
      | nil => exact absurd htr hf
      | cons a l =>
        rw [htr] at hdeg
        simp only [List.length_cons, Nat.add_sub_cancel] at hdeg
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hl]
    cases htr : polyTrim f with
    | nil => exact absurd htr hf
    | cons c l =>
      rw [htr] at hlen
      simp only [List.length_cons] at hlen
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl
      have hc : c ≠ 0 := by
        have h1 := polyTrim_ne_nil_last f hf
        simp [polyLead, htr] at h1
        exact h1
      refine ⟨c, [], hc, fun _ h => by simp at h, ?_, ?_⟩
      · simp [polyProd, polyScale, polyTrim, hc]
      · simp [natListSum, polyDeg, htr]
  | succ d ih =>
    intro f hf hdeg
    by_cases hdeg0 : polyDeg f = 0
    · exact ih f hf (by omega)
    · by_cases hirr : polyIsIrred f
      · let c := polyLead f
        have hc : c ≠ 0 := polyTrim_ne_nil_last f hf
        let p := polyScale c⁻¹ (polyTrim f)
        have hp_trim : polyTrim p = p := by
          simp only [p]
          rw [polyTrim_scale_ne_zero c⁻¹ (f_inv_ne_zero hc), polyTrim_idem]
        have hp_monic : polyIsMonic p := by
          refine ⟨?_, ?_⟩
          · rw [hp_trim]
            intro hnil
            have := congrArg List.length hnil
            simp only [p, length_polyScale, List.length_nil] at this
            exact hf (List.eq_nil_of_length_eq_zero this)
          · have h1 := polyCoeff_deg_eq_lead p (by rw [hp_trim]; intro hnil; have := congrArg List.length hnil; simp [p, length_polyScale] at this; exact hf this)
            rw [← h1, polyDeg_scale c⁻¹ (f_inv_ne_zero hc), polyDeg, polyTrim_idem]
            change polyCoeff (polyScale c⁻¹ (polyTrim f)) (polyDeg f) = 1
            rw [polyCoeff_scale, polyCoeff_trim, polyCoeff_deg_eq_lead f hf, mul_comm c⁻¹, mul_inv_cancel₀ hc]
        have hp_irred : polyIsIrred p := by
          refine ⟨by rw [polyDeg_scale c⁻¹ (f_inv_ne_zero hc), polyDeg, polyTrim_idem]; change 1 ≤ polyDeg f; omega, ?_⟩
          intro a b hab
          have hab' : polyTrim (polyMul (polyScale c a) b) = polyTrim f := by
            rw [polyScale_mul_left, polyTrim_scale_ne_zero c hc, hab, hp_trim]
            simp only [p, polyScale_mul, mul_inv_cancel₀ hc, polyScale_one]
          rcases hirr.2 (polyScale c a) b hab' with ha0 | hb0
          · left; rw [← polyDeg_scale c hc a]; exact ha0
          · right; exact hb0
        refine ⟨c, [p], hc, fun q hq => by simp at hq; rw [hq]; exact ⟨hp_monic, hp_irred⟩, ?_, ?_⟩
        · simp only [polyProd]
          rw [polyTrim_scale_ne_zero c hc, polyTrim_mul_one, hp_trim]
          simp only [p, polyScale_mul, mul_inv_cancel₀ hc, polyScale_one]
        · simp only [List.map, natListSum, Nat.add_zero]
          rw [polyDeg_scale c⁻¹ (f_inv_ne_zero hc)]
          simp only [polyDeg, polyTrim_idem]
      · -- f is reducible of degree ≥ 1: split into a * b with deg a ≥ 1, deg b ≥ 1
        have hnot : ¬ (∀ a b : Poly k, polyTrim (polyMul a b) = polyTrim f → polyDeg a = 0 ∨ polyDeg b = 0) :=
          fun hall => hirr ⟨by omega, hall⟩
        have hex : ∃ a b : Poly k, polyTrim (polyMul a b) = polyTrim f ∧ 0 < polyDeg a ∧ 0 < polyDeg b := by
          by_cases h1 : ∃ a b : Poly k, polyTrim (polyMul a b) = polyTrim f ∧ 0 < polyDeg a ∧ 0 < polyDeg b
          · exact h1
          · exfalso; apply hnot; intro a b hab
            by_cases ha0 : polyDeg a = 0
            · exact Or.inl ha0
            · by_cases hb0 : polyDeg b = 0
              · exact Or.inr hb0
              · exact absurd ⟨a, b, hab, by omega, by omega⟩ h1
        obtain ⟨a, b, hab, ha_pos, hb_pos⟩ := hex
        have ha_ne : polyTrim a ≠ [] := by
          intro h; simp [polyDeg, h] at ha_pos
        have hb_ne : polyTrim b ≠ [] := by
          intro h; simp [polyDeg, h] at hb_pos
        have hdeg_ab : polyDeg a + polyDeg b = polyDeg f := by
          have := (polyTrim_mul_ne_nil a b ha_ne hb_ne).2
          have hdeg_eq : polyDeg (polyMul a b) = polyDeg f := by simp [polyDeg, hab]
          omega
        obtain ⟨ca, psa, hca, hpsa_ok, hfa, hda⟩ := ih a ha_ne (by omega)
        obtain ⟨cb, psb, hcb, hpsb_ok, hfb, hdb⟩ := ih b hb_ne (by omega)
        refine ⟨ca * cb, psa ++ psb, f_mul_ne_zero hca hcb, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact hpsa_ok p h1
          · exact hpsb_ok p h2
        · rw [← hab, polyTrim_mul_congr a _ b _ hfa hfb, polyScale_mul_left, polyScale_mul_right,
              polyScale_mul,
              polyTrim_scale_ne_zero (ca * cb) (f_mul_ne_zero hca hcb),
              polyTrim_scale_ne_zero (ca * cb) (f_mul_ne_zero hca hcb),
              polyTrim_prod_append]
        · have hsum_app : ∀ l1 l2 : List Nat, natListSum (l1 ++ l2) = natListSum l1 + natListSum l2 := by
            intro l1 l2
            induction l1 with
            | nil => simp [natListSum]
            | cons x l1 ihl => simp [natListSum, ihl, Nat.add_assoc]
          rw [List.map_append, hsum_app, hda, hdb, hdeg_ab]

private lemma part4 (k : Type) [Field k] [DecidableEq k] :
    (∀ f : Poly k, polyTrim f ≠ [] →
      ∃ (c : k) (ps : List (Poly k)),
        c ≠ 0 ∧ (∀ p ∈ ps, polyIsMonic p ∧ polyIsIrred p) ∧
        polyTrim f = polyTrim (polyScale c (polyProd ps)) ∧
        natListSum (ps.map polyDeg) = polyDeg f) ∧
    (∀ (f g : Poly k) (cf cg : k) (psf psg : List (Poly k)),
      cf ≠ 0 → cg ≠ 0 →
      (∀ p ∈ psf, polyIsMonic p ∧ polyIsIrred p) →
      (∀ q ∈ psg, polyIsMonic q ∧ polyIsIrred q) →
      polyTrim f = polyTrim (polyScale cf (polyProd psf)) →
      polyTrim g = polyTrim (polyScale cg (polyProd psg)) →
      ((natListSum (psf.map polyDeg) : Int) - (natListSum (psg.map polyDeg) : Int)) +
        ((polyDeg g : Int) - (polyDeg f : Int)) = 0) ∧
    (polyIsMonic ([0, 1] : Poly k) ∧ polyIsIrred ([0, 1] : Poly k) ∧
     polyDeg ([0, 1] : Poly k) = 1 ∧
     ((polyDeg ([0, 1] : Poly k) : Int) - ((polyDeg ([1] : Poly k) : Int) - (polyDeg ([0, 1] : Poly k) : Int)) = 2) ∧
     ∀ m : Nat, 3 ≤ m → 2 % m ≠ 0) := by
  refine ⟨poly_factorization, ?_, ?_⟩
  · intro f g cf cg psf psg hcf hcg hpsf hpsg hf hg
    have hdf : polyDeg f = natListSum (psf.map polyDeg) := by
      have h1 : polyDeg f = polyDeg (polyScale cf (polyProd psf)) := by simp [polyDeg, hf]
      rw [h1, polyDeg_scale cf hcf, (polyTrim_prod_ne_nil psf (fun p hp => (hpsf p hp).1)).2]
    have hdg : polyDeg g = natListSum (psg.map polyDeg) := by
      have h1 : polyDeg g = polyDeg (polyScale cg (polyProd psg)) := by simp [polyDeg, hg]
      rw [h1, polyDeg_scale cg hcg, (polyTrim_prod_ne_nil psg (fun q hq => (hpsg q hq).1)).2]
    omega
  · have h10 : (1 : k) ≠ 0 := f_one_ne_zero
    have htr01 : polyTrim ([0, 1] : Poly k) = [0, 1] := by
      simp [polyTrim, h10]
    have htr1 : polyTrim ([1] : Poly k) = [1] := by
      simp [polyTrim, h10]
    have hdeg01 : polyDeg ([0, 1] : Poly k) = 1 := by simp [polyDeg, htr01]
    have hdeg1 : polyDeg ([1] : Poly k) = 0 := by simp [polyDeg, htr1]
    refine ⟨⟨by rw [htr01]; exact List.cons_ne_nil _ _, by simp [polyLead, htr01]⟩,
            ⟨by omega, fun a b hab => ?_⟩, hdeg01, by rw [hdeg01, hdeg1]; omega,
            fun m hm => by rw [Nat.mod_eq_of_lt (by omega)]; decide⟩
    have ha_ne : polyTrim a ≠ [] := by
      intro ha
      have h0 : polyTrim (polyMul a b) = [] := by
        rw [polyTrim_mul_congr a [] b b ha rfl]; rfl
      rw [h0, htr01] at hab
      exact List.cons_ne_nil _ _ hab.symm
    have hb_ne : polyTrim b ≠ [] := by
      intro hb
      have h0 : polyTrim (polyMul a b) = [] := by
        rw [polyTrim_mul_congr a a b [] rfl hb]
        exact polyTrim_eq_nil_of_coeff_zero _ (fun n => by
          rw [polyCoeff_mul]; exact sumNatK_zero (n + 1) _ (fun i _ => by simp [polyCoeff]))
      rw [h0, htr01] at hab
      exact List.cons_ne_nil _ _ hab.symm
    have hdeg_ab := (polyTrim_mul_ne_nil a b ha_ne hb_ne).2
    have h1 : polyDeg (polyMul a b) = 1 := by simp [polyDeg, hab, htr01]
    omega

end PolyFact

-- Part 5: Constant-field profinite Artin map Z -> Z_hat

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private lemma natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [natFact]; exact Nat.mul_pos (Nat.succ_pos n) ih

private lemma dvd_natFact {d k : Nat} (hd : 0 < d) (hdk : d ≤ k) : d ∣ natFact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [natFact]
    by_cases h : d = k + 1
    · subst h; exact Nat.dvd_mul_right (k + 1) (natFact k)
    · rcases ih (by omega) with ⟨q, hq⟩
      exact ⟨(k + 1) * q, by rw [hq, Nat.mul_left_comm]⟩

private def sumFact : Nat → Nat
  | 0 => 0
  | n + 1 => sumFact n + natFact (n + 1)

private lemma sumFact_mod_eq {d m : Nat} (hd : 0 < d) (hdm : d ≤ m) :
    sumFact m % d = sumFact d % d := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : d = m + 1
    · subst h; rfl
    · rw [sumFact, Nat.add_mod, ih (by omega)]
      have hdvd : d ∣ natFact (m + 1) := dvd_natFact hd (by omega)
      rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]

private lemma sumFact_lt_fact (n : Nat) (hn : 2 ≤ n) : sumFact (n - 1) < natFact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h2 : n = 1
    · subst h2; decide
    · have hih := ih (by omega)
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      cases n with
      | zero => omega
      | succ k =>
        have hsub' : k + 1 - 1 = k := by omega
        rw [hsub'] at hih
        have hsf : sumFact (k + 1) = sumFact k + natFact (k + 1) := rfl
        have hnf : natFact (k + 1 + 1) = (k + 2) * natFact (k + 1) := rfl
        have hge2 : 2 ≤ k + 2 := by omega
        have hmul : 2 * natFact (k + 1) ≤ (k + 2) * natFact (k + 1) :=
          Nat.mul_le_mul_right _ hge2
        omega

private def omegaZHat : ZHat where
  val := fun m _ => sumFact m % m
  lt_mod := fun m hm => Nat.mod_lt _ hm
  compat := fun d m hd _ hdm => by
    rw [Nat.mod_mod_of_dvd _ hdm]
    have hle : d ≤ m := Nat.le_of_dvd (by omega) hdm
    exact sumFact_mod_eq hd hle

private lemma zHat_ext {x y : ZHat} (h : ∀ m (hm : 0 < m), x.val m hm = y.val m hm) : x = y := by
  cases x; cases y; congr; funext m hm; exact h m hm

private lemma part5 :
    (∀ a b : Int, zToZHat (a + b) = zHatAdd (zToZHat a) (zToZHat b)) ∧
    (∀ a b : Int, zToZHat a = zToZHat b → a = b) ∧
    (∀ (x : ZHat) (m : Nat) (hm : 0 < m), ∃ n : Int, (zToZHat n).val m hm = x.val m hm) ∧
    (∃ ω : ZHat, ∀ n : Int, zToZHat n ≠ ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    apply zHat_ext; intro m hm
    simp only [zToZHat, zHatAdd]
    have hm' : (0 : Int) < (m : Int) := by omega
    have ha_nn : 0 ≤ a % (m : Int) := Int.emod_nonneg a (Int.ne_of_gt hm')
    have hb_nn : 0 ≤ b % (m : Int) := Int.emod_nonneg b (Int.ne_of_gt hm')
    have hab_nn : 0 ≤ (a + b) % (m : Int) := Int.emod_nonneg (a + b) (Int.ne_of_gt hm')
    have hcast : (((a + b) % (m : Int)).toNat : Int) = ((((a % (m : Int)).toNat + (b % (m : Int)).toNat) % m : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hab_nn, Int.natCast_emod, Int.natCast_add,
          Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn, Int.add_emod]
    exact Int.ofNat.inj hcast
  · intro a b hab
    let m := a.natAbs + b.natAbs + 1
    have hm : 0 < m := by omega
    have hv := congrArg (fun z : ZHat => z.val m hm) hab
    simp only [zToZHat] at hv
    have hm' : (0 : Int) < (m : Int) := by omega
    have ha_nn : 0 ≤ a % (m : Int) := Int.emod_nonneg a (Int.ne_of_gt hm')
    have hb_nn : 0 ≤ b % (m : Int) := Int.emod_nonneg b (Int.ne_of_gt hm')
    have heq : a % (m : Int) = b % (m : Int) := by
      have := congrArg (Nat.cast (R := Int)) hv
      rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn] at this
      exact this
    have hdiv : (m : Int) ∣ (a - b) := by
      have : (a - b) % (m : Int) = 0 := by rw [Int.sub_emod, heq, Int.sub_self, Int.zero_emod]
      exact Int.dvd_of_emod_eq_zero this
    rcases hdiv with ⟨q, hq⟩
    have habs : (a - b).natAbs < m := by omega
    by_cases hq0 : q = 0
    · subst hq0; omega
    · exfalso
      have h1 : m ≤ (a - b).natAbs := by
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
        have hq1 : 1 ≤ q.natAbs := by omega
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * q.natAbs := Nat.mul_le_mul_left m hq1
      omega
  · intro x m hm
    refine ⟨(x.val m hm : Int), ?_⟩
    simp only [zToZHat]
    have hlt := x.lt_mod m hm
    have : ((x.val m hm : Int) % (m : Int)) = (x.val m hm : Int) := by
      exact_mod_cast Nat.mod_eq_of_lt hlt
    rw [this]; rfl
  · refine ⟨omegaZHat, fun n heq => ?_⟩
    let k := n.natAbs + 2
    let m := natFact (k + 1)
    have hm : 0 < m := natFact_pos (k + 1)
    have hv := congrArg (fun z : ZHat => z.val m hm) heq
    simp only [zToZHat, omegaZHat] at hv
    -- Show sumFact m % m = sumFact k
    have hmod_sf : sumFact m % m = sumFact k := by
      have hle : k + 1 ≤ m := by
        have hge : ∀ t, t ≤ natFact t := by
          intro t; induction t with
          | zero => omega
          | succ t ih =>
            simp only [natFact]
            have hp := natFact_pos t
            calc t + 1 = (t + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (t + 1) * natFact t := Nat.mul_le_mul_left _ hp
        exact hge (k + 1)
      have h1 : sumFact m % m = sumFact k % m := by
        have haux : ∀ r, k ≤ r → sumFact r % m = sumFact k % m := by
          intro r hr
          induction r with
          | zero => omega
          | succ r ih =>
            by_cases h : k = r + 1
            · rw [← h]
            · rw [sumFact, Nat.add_mod, ih (by omega)]
              have hdvd : m ∣ natFact (r + 1) := by
                have hfdvd : ∀ a b, a ≤ b → natFact a ∣ natFact b := by
                  intro a b hab
                  induction b with
                  | zero =>
                    have ha0 : a = 0 := by omega
                    subst ha0
                    exact Nat.dvd_refl 1
                  | succ b ihb =>
                    by_cases he : a = b + 1
                    · subst he; exact Nat.dvd_refl _
                    · rcases ihb (by omega) with ⟨q, hq⟩
                      exact ⟨(b + 1) * q, by simp only [natFact]; rw [hq, Nat.mul_left_comm]⟩
                exact hfdvd (k + 1) (r + 1) (by omega)
              rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]
        exact haux m (by omega)
      rw [h1]
      exact Nat.mod_eq_of_lt (sumFact_lt_fact (k + 1) (by omega))
    rw [hmod_sf] at hv
    have hsf_gt : n.natAbs < sumFact k := by
      have hge : ∀ t, t ≤ sumFact t := by
        intro t; induction t with
        | zero => omega
        | succ t ih =>
          simp only [sumFact]
          have hp := natFact_pos (t + 1)
          omega
      have := hge k
      omega
    have hsf_lt : sumFact k + n.natAbs < m := by
      have h1 : sumFact k < natFact (k + 1) := sumFact_lt_fact (k + 1) (by omega)
      -- In fact sumFact k < natFact (k + 1) and m = natFact (k + 1) = (k + 1) * natFact k ≥ 3 * natFact k!
      have h2 : sumFact (k - 1) < natFact k := sumFact_lt_fact k (by omega)
      have h3 : sumFact k < 2 * natFact k := by
        cases hk : k with
        | zero => omega
        | succ j =>
          simp only [sumFact]
          rw [hk] at h2
          simp only [Nat.add_sub_cancel] at h2
          omega
      have h4 : n.natAbs < natFact k := by
        have hge : ∀ t, t ≤ natFact t := by
          intro t; induction t with
          | zero => omega
          | succ t ih =>
            simp only [natFact]
            have hp := natFact_pos t
            calc t + 1 = (t + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (t + 1) * natFact t := Nat.mul_le_mul_left _ hp
        have := hge k
        omega
      have h5 : 3 * natFact k ≤ m := by
        simp only [m, natFact]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    cases n with
    | ofNat a =>
      have habs : (Int.ofNat a).natAbs = a := rfl
      rw [habs] at hsf_gt hsf_lt
      have hmod : ((Int.ofNat a) % (m : Int)).toNat = a := by
        have : Int.ofNat a % (m : Int) = Int.ofNat (a % m) := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]
        rfl
      rw [hmod] at hv
      omega
    | negSucc a =>
      have hmod : ((Int.negSucc a) % (m : Int)).toNat = m - (a + 1) := by
        have hm' : (0 : Int) < (m : Int) := by omega
        have h1 : Int.negSucc a = (m : Int) * (-1) + ((m - (a + 1) : Nat) : Int) := by omega
        have h2 : Int.negSucc a % (m : Int) = ((m - (a + 1) : Nat) : Int) := by
          rw [h1, Int.mul_add_emod_self_left]
          exact_mod_cast Nat.mod_eq_of_lt (by omega : m - (a + 1) < m)
        rw [h2]; rfl
      rw [hmod] at hv
      omega

end OMA_mo_167498

theorem OMA.solution : type_of% @OMA.S_mo_167498.main :=
  ⟨OMA_mo_167498.part1, OMA_mo_167498.part2, OMA_mo_167498.part3,
   OMA_mo_167498.part4, OMA_mo_167498.part5⟩

