import OMAStatements.S_mo_163524
import Mathlib

namespace OMA_H_S
open OMA.S_mo_163524 Cardinal

def hist (p : ℕ) (σ : List ℕ → ℕ) (b : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => hist p σ b n ++ [if n % 2 = p then σ (hist p σ b n) else b (n/2)]

def play (p : ℕ) (σ : List ℕ → ℕ) (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = p then σ (hist p σ b n) else b (n/2)

lemma map_play (p σ b) (n : ℕ) : (List.range n).map (play p σ b) = hist p σ b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ih]
    rfl

lemma play_I (σ b n) : play 0 σ b (2*n) = σ ((List.range (2*n)).map (play 0 σ b)) := by
  rw [map_play]; unfold play; rw [if_pos (by omega)]
lemma play_I' (σ b n) : play 0 σ b (2*n+1) = b n := by
  unfold play; rw [if_neg (by omega)]; congr 1; omega
lemma play_II (σ b n) : play 1 σ b (2*n+1) = σ ((List.range (2*n+1)).map (play 1 σ b)) := by
  rw [map_play]; unfold play; rw [if_pos (by omega)]
lemma play_II' (σ b n) : play 1 σ b (2*n) = b n := by
  unfold play; rw [if_neg (by omega)]; congr 1; omega

def dec (m : ℕ) : List ℕ × ℕ × ℕ := Denumerable.ofNat _ m
def blk (m c : ℕ) : List ℕ := (dec m).1 ++ [if c = 0 then (dec m).2.1 else (dec m).2.1 + (dec m).2.2 + 1]
def cat (x : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => cat x n ++ blk (x (2*n)) (x (2*n+1))
def real (x : ℕ → ℕ) (n : ℕ) : ℕ := (cat x (n+1)).getD n 0

lemma len (x) (n : ℕ) : n ≤ (cat x n).length := by
  induction n with
  | zero => simp
  | succ n ih => simp [cat, blk]; omega
lemma cat_pre (x) {m n : ℕ} (h : m ≤ n) : cat x m <+: cat x n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)
lemma real_eq (x) (n k : ℕ) (h : k < (cat x n).length) : (cat x n)[k]? = some (real x k) := by
  have hk : k < (cat x (k+1)).length := len x (k+1)
  have a := (cat_pre x (le_max_left n (k+1))).getElem h
  have b := (cat_pre x (le_max_right n (k+1))).getElem hk
  unfold real
  rw [List.getD_eq_getElem _ _ hk, List.getElem?_eq_getElem h, a, b]
lemma cat_congr (x x' : ℕ → ℕ) (n : ℕ) (h : ∀ i < 2*n, x i = x' i) : cat x n = cat x' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cat]
    rw [ih (fun i hi => h i (by omega)), h (2*n) (by omega), h (2*n+1) (by omega)]
lemma cont_nat {X : Type} [TopologicalSpace X] (F : X → ℕ → ℕ) (c : X → ℕ → ℕ) (hc : Continuous c)
    (h : ∀ n, ∃ N, ∀ x x', (∀ i < N, c x i = c x' i) → F x n = F x' n) : Continuous F := by
  apply continuous_pi
  intro n
  obtain ⟨N, hN⟩ := h n
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have : ∀ᶠ x' in nhds x, ∀ i ∈ Finset.range N, c x' i = c x i := by
    rw [Filter.eventually_all_finset]
    intro i _
    have := ((continuous_apply i).comp hc).tendsto x
    rw [nhds_discrete ℕ] at this
    exact Filter.tendsto_pure.1 this
  filter_upwards [this] with x' hx'
  exact hN _ _ (fun i hi => hx' i (Finset.mem_range.2 hi))
lemma real_cont : Continuous real := by
  refine cont_nat _ id continuous_id (fun n => ⟨2*(n+1), fun x x' h => ?_⟩)
  unfold real
  rw [cat_congr x x' (n+1) h]

lemma hist_congr (p σ b b') (n : ℕ) (h : ∀ i < n, b (i/2) = b' (i/2)) : hist p σ b n = hist p σ b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hist]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

lemma perfect (A : Set (ℕ → ℕ)) (h : Determined (real ⁻¹' A)) : A.Countable ∨ HasPerfectSubset A := by
  classical
  rcases h with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · right
    let b : (ℕ → Bool) → ℕ → ℕ := fun z n => if z n then 1 else 0
    refine ⟨fun z => real (play 0 σ (b z)), ?_, ?_, fun z => hσ _ (play_I σ (b z))⟩
    · apply real_cont.comp
      refine cont_nat _ (fun z => b z) ?_ (fun n => ⟨n+1, fun z z' hz => ?_⟩)
      · exact continuous_pi fun n =>
          (continuous_of_discreteTopology (f := fun c : Bool => if c then 1 else 0)).comp (continuous_apply n)
      · unfold play
        rw [hist_congr 0 σ (b z) (b z') n (fun i hi => hz _ (by omega)), hz (n/2) (by omega)]
    · intro z z' he
      by_contra hne
      have hex : ∃ k, z k ≠ z' k := Function.ne_iff.1 hne
      let k := Nat.find hex
      have hk : z k ≠ z' k := Nat.find_spec hex
      have hlt : ∀ i < k, z i = z' i := fun i hi => by
        have := Nat.find_min hex hi
        simpa using this
      have hh : ∀ n ≤ 2*k+1, hist 0 σ (b z) n = hist 0 σ (b z') n := by
        intro n hn
        induction n with
        | zero => rfl
        | succ n ih =>
          simp only [hist]
          rw [ih (by omega)]
          split_ifs with h0
          · rfl
          · simp only [b]; rw [hlt (n/2) (by omega)]
      have hp : ∀ n < 2*k+1, play 0 σ (b z) n = play 0 σ (b z') n := by
        intro n hn
        have := hh (n+1) (by omega)
        simp only [hist] at this
        have := (List.append_inj' this rfl).2
        simpa [play] using this
      have h1 := cat_congr _ _ k (fun i hi => hp i (by omega))
      have h2 := hp (2*k) (by omega)
      have key : cat (play 0 σ (b z)) (k+1) = cat (play 0 σ (b z')) (k+1) := by
        have l : (cat (play 0 σ (b z)) (k+1)).length = (cat (play 0 σ (b z')) (k+1)).length := by
          simp only [cat, List.length_append, h1, h2, blk, List.length_singleton]
        apply List.ext_getElem? 
        intro i
        by_cases hi : i < (cat (play 0 σ (b z)) (k+1)).length
        · rw [real_eq _ _ _ hi, real_eq _ _ _ (l ▸ hi)]
          exact congrArg some (congrFun he i)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simp only [cat] at key
      rw [h1, h2, play_I', play_I'] at key
      have := List.append_cancel_left key
      simp only [blk] at this
      have := List.append_cancel_left this
      simp only [b] at this
      revert this hk
      cases z k <;> cases z' k <;> simp <;> omega
  · left
    let pl : List ℕ → ℕ → ℕ := fun q => play 1 τ (fun n => q.getD n 0)
    let Good : (ℕ → ℕ) → List ℕ × ℕ → Prop := fun y q =>
      ∀ i (hi : i < (cat (pl q.1) q.2).length), (cat (pl q.1) q.2)[i] = y i
    have ext : ∀ (q q' : List ℕ) (n : ℕ), (∀ i < n, q.getD i 0 = q'.getD i 0) → ∀ i < 2*n, pl q i = pl q' i := by
      intro q q' n h i hi
      have hh : ∀ m ≤ 2*n, hist 1 τ (fun n => q.getD n 0) m = hist 1 τ (fun n => q'.getD n 0) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [hist]
          rw [ih (by omega), h (m/2) (by omega)]
      simp only [pl, play]
      rw [hh i (by omega), h (i/2) (by omega)]
    have maxi : ∀ y ∈ A, ∃ q : List ℕ, Good y (q, q.length) ∧ ∀ m, ¬ Good y (q ++ [m], q.length+1) := by
      intro y hy
      by_contra hc
      push Not at hc
      have g0 : Good y ([], 0) := fun i hi => by simp [cat] at hi
      choose nx hnx using hc
      let Q : ℕ → {q : List ℕ // Good y (q, q.length)} := fun n => Nat.rec ⟨[], g0⟩
        (fun _ q => ⟨q.1 ++ [nx q.1 q.2], by simpa using hnx q.1 q.2⟩) n
      have Qs : ∀ n, (Q (n+1)).1 = (Q n).1 ++ [nx (Q n).1 (Q n).2] := fun n => rfl
      have Ql : ∀ n, (Q n).1.length = n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [Qs]; simp [ih]
      let mv : ℕ → ℕ := fun n => (Q (n+1)).1.getD n 0
      have stab : ∀ n i, i < n → (Q n).1.getD i 0 = mv i := by
        intro n i hi
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases h : i < n
          · rw [← ih h, Qs, List.getD_append _ _ _ _ (by rw [Ql]; exact h)]
          · have : i = n := by omega
            subst this; rfl
      apply hτ (play 1 τ mv) (play_II τ mv)
      have : real (play 1 τ mv) = y := by
        funext k
        have hg : Good y ((Q (k+1)).1, k+1) := by
          have h := (Q (k+1)).2
          have l := Ql (k+1)
          generalize Q (k+1) = z at h l ⊢
          rw [l] at h; exact h
        have e : cat (pl (Q (k+1)).1) (k+1) = cat (play 1 τ mv) (k+1) := by
          apply cat_congr
          intro i hi
          have hh : ∀ m ≤ 2*(k+1), hist 1 τ (fun n => (Q (k+1)).1.getD n 0) m = hist 1 τ mv m := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ih =>
              simp only [hist]
              rw [ih (by omega), stab (k+1) (m/2) (by omega)]
          simp only [pl, play]
          rw [hh i (by omega), stab (k+1) (i/2) (by omega)]
        have hk : k < (cat (play 1 τ mv) (k+1)).length := len _ (k+1)
        have := hg k (e ▸ hk)
        simp only [e] at this
        unfold real
        rw [List.getD_eq_getElem _ _ hk, this]
      show real (play 1 τ mv) ∈ A
      rw [this]; exact hy
    choose! F hF using maxi
    refine Set.countable_iff_exists_injOn.2 ?_
    obtain ⟨e, he⟩ := Countable.exists_injective_nat (List ℕ)
    refine ⟨fun y => e (F y), fun y hy y' hy' h => ?_⟩
    have hq : F y = F y' := he h
    obtain ⟨g, mx⟩ := hF y hy
    obtain ⟨g', mx'⟩ := hF y' hy'
    rw [← hq] at g' mx'
    generalize F y = q at g mx g' mx'
    funext k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      set s := cat (pl q) q.length with hs
      by_cases hk : k < s.length
      · rw [← g k hk, ← g' k hk]
      · by_contra hne
        let w := (List.range (k - s.length)).map (fun j => y (s.length + j))
        have main : ∀ (a d : ℕ), (y k = a ∧ y' k = a + d + 1) ∨ (y' k = a ∧ y k = a + d + 1) → False := by
          intro a d had
          let m : ℕ := Encodable.encode (w, a, d)
          have dm : dec m = (w, a, d) := by
            have := Denumerable.ofNat_encode (w, a, d)
            exact this
          have c1 : cat (pl (q ++ [m])) q.length = s := by
            apply cat_congr
            apply ext
            intro i hi
            rw [List.getD_append _ _ _ _ hi]
          have m1 : pl (q ++ [m]) (2*q.length) = m := by
            simp only [pl]; rw [play_II']
            simp
          have c2 : cat (pl (q ++ [m])) (q.length+1) = s ++ (w ++ [if pl (q ++ [m]) (2*q.length+1) = 0 then a else a+d+1]) := by
            simp only [cat]
            rw [c1, m1]
            simp only [blk, dm]
          set v := (if pl (q ++ [m]) (2*q.length+1) = 0 then a else a+d+1) with hv
          have gd : ∀ z : ℕ → ℕ, (∀ i < k, z i = y i) → Good z (q, q.length) → z k = v → Good z (q ++ [m], q.length+1) := by
            intro z hz gz zk i hi
            simp only [c2] at hi ⊢
            have wl : w.length = k - s.length := by simp [w]
            by_cases h1 : i < s.length
            · rw [List.getElem_append_left h1]; exact gz i h1
            · rw [List.getElem_append_right (by omega)]
              by_cases h2 : i - s.length < w.length
              · rw [List.getElem_append_left h2]
                simp only [w, List.getElem_map, List.getElem_range]
                rw [hz i (by omega)]; congr 1; omega
              · simp only [List.length_append, List.length_singleton] at hi
                have : i = k := by omega
                rw [List.getElem_append_right (by omega)]
                simp [this, zk]
          have hz' : ∀ i < k, y' i = y i := fun i hi => (ih i hi).symm
          have hv2 : v = a ∨ v = a+d+1 := by
            rw [hv]; split_ifs <;> simp
          rcases had with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv2 with h3 | h3
          · exact mx m (gd y (fun _ _ => rfl) g (by omega))
          · exact mx' m (gd y' hz' g' (by omega))
          · exact mx' m (gd y' hz' g' (by omega))
          · exact mx m (gd y (fun _ _ => rfl) g (by omega))
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact main (y k) (y' k - y k - 1) (Or.inl ⟨rfl, by omega⟩)
        · exact main (y' k) (y k - y' k - 1) (Or.inr ⟨rfl, by omega⟩)

lemma plays_card (p : ℕ) (σ : List ℕ → ℕ) (b' : (ℕ → ℕ) → ℕ → ℕ) (hb : Function.Injective (fun b => play p σ b))
    (s : Set (ℕ → ℕ)) (hs : #s < #(ℕ → ℕ)) : ∃ b, play p σ b ∉ s := by
  by_contra h
  push Not at h
  have : #(ℕ → ℕ) ≤ #s := Cardinal.mk_le_of_injective (f := fun b => (⟨play p σ b, h b⟩ : s))
    (fun a c e => hb (Subtype.ext_iff.1 e))
  exact absurd (this.trans_lt hs) (lt_irrefl _)

lemma undet : ∃ B : Set (ℕ → ℕ), ¬ Determined B := by
  classical
  have hc : #(List ℕ → ℕ) = #(ℕ → ℕ) := Cardinal.mk_congr (Equiv.arrowCongr (Denumerable.eqv (List ℕ)) (Equiv.refl _))
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq (List ℕ → ℕ)
  have inj0 : ∀ σ, Function.Injective (fun b => play 0 σ b) := by
    intro σ a c e
    funext n
    have := congrFun e (2*n+1)
    simpa only [play_I'] using this
  have inj1 : ∀ σ, Function.Injective (fun b => play 1 σ b) := by
    intro σ a c e
    funext n
    have := congrFun e (2*n)
    simpa only [play_II'] using this
  have small : ∀ i (F : {j // r j i} → (ℕ → ℕ) × (ℕ → ℕ)) (x : ℕ → ℕ),
      #(Set.range (fun j => (F j).1) ∪ Set.range (fun j => (F j).2) ∪ {x} : Set (ℕ → ℕ)) < #(ℕ → ℕ) := by
    intro i F x
    have h1 : #{j // r j i} < #(ℕ → ℕ) := by
      rw [← hc]
      have := Cardinal.card_typein_lt (r := r) i hr
      simpa using this
    have inf : ℵ₀ ≤ #(ℕ → ℕ) := Cardinal.infinite_iff.1 inferInstance
    refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt inf ((Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt inf (Cardinal.mk_range_le.trans_lt h1) (Cardinal.mk_range_le.trans_lt h1))) ?_)
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le inf
  have step : ∀ i (F : ∀ j, r j i → (ℕ → ℕ) × (ℕ → ℕ)), ∃ z : (ℕ → ℕ) × (ℕ → ℕ),
      (∃ b, z.1 = play 1 i b) ∧ (∃ b, z.2 = play 0 i b) ∧ z.1 ≠ z.2 ∧
      (∀ j h, z.1 ≠ (F j h).2) ∧ (∀ j h, z.2 ≠ (F j h).1) := by
    intro i F
    let G : {j // r j i} → (ℕ → ℕ) × (ℕ → ℕ) := fun j => F j.1 j.2
    obtain ⟨b, hb⟩ := plays_card 1 i id (inj1 i) _ (small i G (fun _ => 0))
    obtain ⟨c, hc'⟩ := plays_card 0 i id (inj0 i) _ (small i G (play 1 i b))
    refine ⟨(play 1 i b, play 0 i c), ⟨b, rfl⟩, ⟨c, rfl⟩, ?_, ?_, ?_⟩
    · intro e; exact hc' (Or.inr e.symm)
    · intro j h e; exact hb (Or.inl (Or.inr ⟨⟨j, h⟩, e.symm⟩))
    · intro j h e; exact hc' (Or.inl (Or.inl ⟨⟨j, h⟩, e.symm⟩))
  have wf : WellFounded r := wo.wf
  let Z : (List ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ) := wf.fix (fun i F => Classical.choose (step i F))
  have hZ : ∀ i, Z i = Classical.choose (step i (fun j _ => Z j)) := fun i => wf.fix_eq _ i
  have sp := fun i => Classical.choose_spec (step i (fun j _ => Z j))
  simp only [← hZ] at sp
  have disj : ∀ i j, (Z i).1 ≠ (Z j).2 := by
    intro i j
    rcases @trichotomous _ r _ i j with h | h | h
    · exact fun e => (sp j).2.2.2.2 i h e.symm
    · subst h; exact (sp i).2.2.1
    · exact (sp i).2.2.2.1 j h
  refine ⟨Set.range (fun i => (Z i).1), ?_⟩
  rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
  · obtain ⟨b, hb⟩ := (sp σ).2.1
    have : (Z σ).2 ∈ Set.range (fun i => (Z i).1) := by
      rw [hb]; exact hσ _ (play_I σ b)
    obtain ⟨i, hi⟩ := this
    exact disj i σ hi
  · obtain ⟨b, hb⟩ := (sp τ).1
    apply hτ (play 1 τ b) (play_II τ b)
    rw [← hb]; exact ⟨τ, rfl⟩

lemma part1 (G : Set (Set (ℕ → ℕ)))
    (hG : ∀ A ∈ G, ∀ f : (ℕ → ℕ) → (ℕ → ℕ), Continuous f → f ⁻¹' A ∈ G)
    (hd : ∀ A ∈ G, Determined A) :
    (∀ A ∈ G, A.Countable ∨ HasPerfectSubset A) ∧
      ∀ S : Set (ℕ → ℕ), (∀ A ⊆ S, A ∈ G) → S.Countable := by
  have h1 : ∀ A ∈ G, A.Countable ∨ HasPerfectSubset A :=
    fun A hA => perfect A (hd _ (hG A hA real real_cont))
  refine ⟨h1, fun S hS => ?_⟩
  rcases h1 S (hS S subset_rfl) with h | ⟨f, fc, fi, fm⟩
  · exact h
  exfalso
  obtain ⟨g, gc, gi⟩ : ∃ g : (ℕ → ℕ) → (ℕ → Bool), Continuous g ∧ Function.Injective g := by
    refine ⟨fun x n => decide (x n.unpair.1 = n.unpair.2), ?_, ?_⟩
    · exact continuous_pi fun n =>
        (continuous_of_discreteTopology (f := fun c : ℕ => decide (c = n.unpair.2))).comp (continuous_apply _)
    · intro x y e
      funext k
      have := congrFun e (Nat.pair k (x k))
      simp only [Nat.unpair_pair, decide_true] at this
      exact (of_decide_eq_true this.symm).symm
  obtain ⟨B, hB⟩ := undet
  apply hB
  have hi : Function.Injective (f ∘ g) := fi.comp gi
  have := hG _ (hS ((f ∘ g) '' B) (by rintro _ ⟨x, _, rfl⟩; exact fm _)) (f ∘ g) (fc.comp gc)
  rw [hi.preimage_image] at this
  exact hd _ this

end OMA_H_S

open OMA.S_mo_163524 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_163524.main := by
  have pre : ∀ I : Type, ∀ A, InfBorel I A → ∀ f : (ℕ → ℕ) → (ℕ → ℕ), Continuous f →
      InfBorel I (f ⁻¹' A) := by
    intro I A h f hf
    induction h with
    | opn hU => exact .opn (hU.preimage hf)
    | compl _ ih => rw [Set.preimage_compl]; exact .compl ih
    | union _ ih => rw [Set.preimage_iUnion]; exact .union ih
  refine ⟨OMA_H_S.part1, pre, ?_, ?_⟩
  · intro I hI A h
    letI : MeasurableSpace (ℕ → ℕ) := borel _
    haveI : BorelSpace (ℕ → ℕ) := ⟨rfl⟩
    induction h with
    | opn hU => exact hU.measurableSet
    | compl _ ih => exact ih.compl
    | union _ ih => exact MeasurableSet.iUnion ih
  · intro I _ _ hI
    by_contra hc
    push Not at hc
    have h1 : ℵ_ 1 ≤ #(ℕ → ℕ) := by
      have : #(ℕ → ℕ) = 𝔠 := by simp
      rw [this]; exact Cardinal.aleph_one_le_continuum
    obtain ⟨S, hS⟩ := Cardinal.le_mk_iff_exists_set.1 h1
    have hI1 : ℵ_ 1 ≤ #I := by
      rw [← Cardinal.succ_aleph0]
      exact Order.succ_le_of_lt (by rwa [Cardinal.aleph0_lt_mk_iff])
    have := (OMA_H_S.part1 {A | InfBorel I A} (fun A h f hf => pre I A h f hf) hc).2 S (by
      intro A hA
      obtain ⟨e⟩ : Nonempty (A ↪ I) :=
        (Cardinal.le_def _ _).1 ((Cardinal.mk_le_mk_of_subset hA).trans (hS.le.trans hI1))
      have : A = ⋃ i, {y | ∃ a : A, e a = i ∧ y = a.1} := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        constructor
        · exact fun h => ⟨e ⟨y, h⟩, ⟨y, h⟩, rfl, rfl⟩
        · rintro ⟨_, a, _, rfl⟩; exact a.2
      show InfBorel I A
      rw [this]
      refine .union (fun i => ?_)
      have sub : Set.Subsingleton {y | ∃ a : A, e a = i ∧ y = a.1} := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [e.injective (ha.trans hb.symm)]
      have := InfBorel.compl (InfBorel.opn (I := I) sub.finite.isClosed.isOpen_compl)
      rwa [compl_compl] at this)
    have := this.le_aleph0
    rw [hS] at this
    exact absurd this (not_le.2 Cardinal.aleph0_lt_aleph_one)
