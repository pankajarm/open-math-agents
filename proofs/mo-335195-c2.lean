import OMAStatements.S_mo_335195_c2
open OMA.S_mo_335195_c2
namespace FuchsianSystems

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (A : ℕ → Module.End ℂ V) (k : ℕ)

private lemma nonsing (i : ℕ) :
    (¬ (A 0).HasEigenvalue (i : ℂ)) ↔ Function.Injective (block A i) := by
  rw [Module.End.hasEigenvalue_iff, not_ne_iff, Module.End.eigenspace_def, LinearMap.ker_eq_bot]
  rfl

private noncomputable def expand (B : ℕ → V → V) (p : Jet k V) (q : ℕ → V) (n : ℕ) : V :=
  if h : n < k then p ⟨n,h⟩
  else B n (q (n-k) - ∑ j : Fin n, A (n-j.val) (expand B p q j.val))
termination_by n
decreasing_by exact j.isLt

private lemma zeros (n : ℕ) (inj : ∀ m < n, k ≤ m → Function.Injective (block A m))
    (f : ℕ → V) (hf : cut k f = 0)
    (hg : ∀ i, k + i < n → high k (formalD A f) i = 0) :
    ∀ m < n, f m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h : m < k
    · exact congrFun hf ⟨m,h⟩
    have he := hg (m-k) (by omega)
    change formalD A f (k + (m-k)) = 0 at he
    rw [show k + (m-k) = m by omega] at he
    have hz : ∑ j : Fin m, A (m-j.val) (f j.val) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [ih _ j.isLt (j.isLt.trans hm), map_zero]
    apply inj m hm (by omega)
    rw [map_zero]
    change block A m (f m) + ∑ j : Fin m, A (m-j.val) (f j.val) = 0 at he
    rwa [hz, add_zero] at he

private lemma concat :
    Function.Bijective ((cut (V := V) k).prod (high k)) := by
  constructor
  · intro f g h
    funext m
    by_cases e : m < k
    · exact congrFun (congrArg Prod.fst h) ⟨m,e⟩
    · have he := congrFun (congrArg Prod.snd h) (m-k)
      change f (k + (m-k)) = g (k + (m-k)) at he
      rwa [show k + (m-k) = m by omega] at he
  · rintro ⟨p,q⟩
    refine ⟨fun m => if h : m < k then p ⟨m,h⟩ else q (m-k), Prod.ext ?_ ?_⟩
    · funext i
      change (if h : i.val < k then p ⟨i.val,h⟩ else q (i.val-k)) = p i
      rw [dif_pos i.isLt]
    · funext i
      change (if h : k + i < k then p ⟨k+i,h⟩ else q (k+i-k)) = q i
      rw [dif_neg (by omega), show k + i - k = i by omega]

variable [FiniteDimensional ℂ V]

private lemma criterion : splitAt A k ↔ ∀ n : ℕ, k ≤ n → ¬ (A 0).HasEigenvalue (n : ℂ) := by
  simp_rw [nonsing]
  constructor
  · rintro ⟨u,v,hu,_,_⟩ n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      apply LinearMap.injective_iff_surjective.mpr
      intro w
      let q : ℕ → V := fun i => if k+i = n then w else 0
      obtain ⟨f, hf⟩ := u.surjective (0,q)
      rw [hu] at hf
      have hi : high k (formalD A f) = q := congrArg Prod.snd hf
      have below := zeros A k n ih f (congrArg Prod.fst hf) (by
        intro i h
        rw [hi]
        exact if_neg (ne_of_lt h))
      have hz : ∑ j : Fin n, A (n-j.val) (f j.val) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [below _ j.isLt, map_zero]
      have he := congrFun hi (n-k)
      change formalD A f (k+(n-k)) = (if k + (n-k) = n then w else 0) at he
      rw [show k+(n-k) = n by omega, if_pos rfl] at he
      change block A n (f n) + ∑ j : Fin n, A (n-j.val) (f j.val) = w at he
      exact ⟨f n, by rwa [hz, add_zero] at he⟩
  · intro inj
    let U := (cut k).prod ((high k).comp (formalD A))
    have bij : Function.Bijective U := by
      constructor
      · apply LinearMap.ker_eq_bot.mp
        rw [LinearMap.ker_eq_bot']
        intro f hf
        funext m
        exact zeros A k (m+1) (fun j _ => inj j) f (congrArg Prod.fst hf)
          (fun i _ => congrFun (congrArg Prod.snd hf) i) m (Nat.lt_succ_self m)
      · rintro ⟨p,q⟩
        let B : ℕ → V → V := fun i =>
          if h : k ≤ i then Function.surjInv (LinearMap.injective_iff_surjective.mp (inj i h))
          else id
        let f := expand A k B p q
        refine ⟨f, Prod.ext ?_ ?_⟩
        · funext i
          change expand A k B p q i.val = p i
          rw [expand, dif_pos i.isLt]
        · funext i
          let w := ∑ j : Fin (k+i), A (k+i-j.val) (f j.val)
          change block A (k+i) (expand A k B p q (k+i)) + w = q i
          have he : expand A k B p q (k+i) = B (k+i) (q i - w) := by
            rw [expand, dif_neg (by omega), show k+i-k = i by omega]
          rw [he]
          have hB : ∀ u, block A (k+i) (B (k+i) u) = u := by
            intro u
            dsimp only [B]
            rw [dif_pos (by omega)]
            exact Function.surjInv_eq _ _
          rw [hB, sub_add_cancel]
    refine ⟨LinearEquiv.ofBijective U bij, LinearEquiv.ofBijective _ (concat k),
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end FuchsianSystems

open FuchsianSystems

theorem OMA.solution : type_of% @OMA.S_mo_335195_c2.main := by
  intro V _ _ _ A
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, ?_, fun k => criterion A k, ?_⟩
  · intro x hx
    refine ⟨fun n => x (n+1) ⟨n,by omega⟩, ?_, ?_⟩
    · intro k
      funext i
      exact (congrFun (hx (i.val+1) k i.isLt) ⟨i.val, by omega⟩).symm
    · intro f hf
      funext i
      exact congrFun (hf (i+1)) ⟨i,by omega⟩
  · obtain ⟨b,hb⟩ := ((A 0).finite_hasEigenvalue.preimage
      (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective.injOn).bddAbove
    refine ⟨b+1, fun k hk => (criterion A k).mpr ?_⟩
    intro n hn he
    have : n ≤ b := hb (show (n : ℂ) ∈ {z | (A 0).HasEigenvalue z} from he)
    omega
