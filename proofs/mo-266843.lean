import OMAStatements.S_mo_266843
import Mathlib

-- Credit: @pankajarm

namespace OMA.X209w6A

theorem foldl_scale {A : Type} (addA mulA : A → A → A) (lam : A)
    (hassoc : ∀ a b c, mulA (mulA a b) c = mulA a (mulA b c))
    (hcomm : ∀ a b, mulA a b = mulA b a)
    (hdistr : ∀ a b c, mulA a (addA b c) = addA (mulA a b) (mulA a c))
    (f g : ℕ → A) (k : ℕ) (l : List ℕ) (acc : A) :
    mulA lam (l.foldl (fun acc j => addA acc (mulA (f j) (g (k - j)))) acc) =
      l.foldl (fun acc j => addA acc (mulA (f j) (mulA lam (g (k - j))))) (mulA lam acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl]
    rw [ih, hdistr, ← hassoc (f a) lam, hcomm (f a) lam, hassoc]

theorem cross {A : Type} (zeroA oneA : A) (mulA : A → A → A)
    (hassoc : ∀ a b c, mulA (mulA a b) c = mulA a (mulA b c))
    (hcomm : ∀ a b, mulA a b = mulA b a)
    (hone : ∀ a, mulA a oneA = a)
    (hmul0 : ∀ a, mulA a zeroA = zeroA)
    (a b x y : A) (h1 : mulA a x = oneA) (h2 : mulA a y = zeroA)
    (h3 : mulA b x = zeroA) (h4 : mulA b y = oneA) : oneA = zeroA := by
  have e1 : mulA (mulA a x) (mulA b y) = oneA := by rw [h1, h4, hone]
  have e2 : mulA (mulA a y) (mulA b x) = zeroA := by rw [h2, h3, hmul0]
  have e3 : mulA (mulA a x) (mulA b y) = mulA (mulA a y) (mulA b x) := by
    rw [hassoc, hassoc, ← hassoc x b y, hcomm x b, hcomm y (mulA b x)]
  rw [← e1, e3, e2]

end OMA.X209w6A

open OMA.X209w6A in
theorem OMA.solution : type_of% @OMA.S_mo_266843.main := by
  refine ⟨?_, ?_⟩
  · intro R R₁ R₂ D LD oneR₂ oneD addR mulR addR₁ mulR₁ addR₂ mulR₂ addD mulD addLD smulLD
      π₁ π₂ ρ₁ ρ₂ φ₀ ψ₀ φInf ψInf m2assoc m2one m2distr dassoc done smadd smmul p1add p1mul
      p2add p2mul hρ₁_add hρ₁_mul hρ₂_add hρ₂_mul hcompat hglue hinj hlift hφ₀_add hφ₀_smul
      hψφ0 hφψ0 hφInf_add hφInf_smul hψφI hφψI
    intro Pushforward addPF smulPF
    have ψ0add : ∀ a b, ψ₀ (addD a b) = addLD (ψ₀ a) (ψ₀ b) := by
      intro a b
      conv_rhs => rw [← hψφ0 (addLD (ψ₀ a) (ψ₀ b))]
      rw [hφ₀_add, hφψ0, hφψ0]
    have ψ0smul : ∀ a b, ψ₀ (mulD a b) = smulLD a (ψ₀ b) := by
      intro a b
      conv_rhs => rw [← hψφ0 (smulLD a (ψ₀ b))]
      rw [hφ₀_smul, hφψ0]
    have ψIsmul : ∀ a b, ψInf (mulD a b) = smulLD a (ψInf b) := by
      intro a b
      conv_rhs => rw [← hψφI (smulLD a (ψInf b))]
      rw [hφInf_smul, hφψI]
    have hσ : ∀ d, φInf (ψ₀ d) = mulD d (φInf (ψ₀ oneD)) := by
      intro d
      conv_lhs => rw [← done d]
      rw [ψ0smul, hφInf_smul]
    have hτ : ∀ d, φ₀ (ψInf d) = mulD d (φ₀ (ψInf oneD)) := by
      intro d
      conv_lhs => rw [← done d]
      rw [ψIsmul, hφ₀_smul]
    have huw : mulD (φInf (ψ₀ oneD)) (φ₀ (ψInf oneD)) = oneD := by
      rw [← hτ, hψφI, hφψ0]
    have hwu : mulD (φ₀ (ψInf oneD)) (φInf (ψ₀ oneD)) = oneD := by
      rw [← hσ, hψφ0, hφψI]
    obtain ⟨v, vinv, hvv, hvv', hv, hvinv⟩ := hlift _ _ huw hwu
    refine ⟨fun r => ⟨(π₁ r, mulR₂ (π₂ r) v, ψ₀ (ρ₁ (π₁ r))), (hφψ0 _).symm, ?_⟩, ?_, ?_, ?_, ?_⟩
    · show ρ₂ (mulR₂ (π₂ r) v) = φInf (ψ₀ (ρ₁ (π₁ r)))
      rw [hρ₂_mul, hv, hσ (ρ₁ (π₁ r)), hcompat]
    · intro r r'
      apply Subtype.ext
      show (π₁ (addR r r'), mulR₂ (π₂ (addR r r')) v, ψ₀ (ρ₁ (π₁ (addR r r')))) =
        (addR₁ (π₁ r) (π₁ r'), addR₂ (mulR₂ (π₂ r) v) (mulR₂ (π₂ r') v),
          addLD (ψ₀ (ρ₁ (π₁ r))) (ψ₀ (ρ₁ (π₁ r'))))
      rw [p1add, p2add, m2distr, hρ₁_add, ψ0add]
    · intro r r'
      apply Subtype.ext
      show (π₁ (mulR r r'), mulR₂ (π₂ (mulR r r')) v, ψ₀ (ρ₁ (π₁ (mulR r r')))) =
        (mulR₁ (π₁ r) (π₁ r'), mulR₂ (π₂ r) (mulR₂ (π₂ r') v),
          smulLD (ρ₁ (π₁ r)) (ψ₀ (ρ₁ (π₁ r'))))
      rw [p1mul, p2mul, m2assoc, hρ₁_mul, ψ0smul]
    · intro r r' h
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨h1, h2, -⟩ := h'
      apply hinj r r' h1
      have := congrArg (fun z => mulR₂ z vinv) h2
      simp only [m2assoc, hvv, m2one] at this
      exact this
    · rintro ⟨⟨s1, s2, sE⟩, hs1, hs2⟩
      change ρ₁ s1 = φ₀ sE at hs1
      change ρ₂ s2 = φInf sE at hs2
      have hE : sE = ψ₀ (ρ₁ s1) := by rw [hs1, hψφ0]
      have hc : ρ₁ s1 = ρ₂ (mulR₂ s2 vinv) := by
        rw [hρ₂_mul, hs2, hvinv, hE, hσ (ρ₁ s1), dassoc, huw, done]
      obtain ⟨r, hr1, hr2⟩ := hglue _ _ hc
      refine ⟨r, Subtype.ext ?_⟩
      show (π₁ r, mulR₂ (π₂ r) v, ψ₀ (ρ₁ (π₁ r))) = (s1, s2, sE)
      rw [hr1, hr2, m2assoc, hvv', m2one, ← hE]
  · intro A zeroA oneA addA mulA lam lamInv hadd0 hassoc hcomm hone hmul0 hdistr hlam
    intro FinSupp Raw IsPoly addSeq mulPoly mulBranch addRaw mulR smulU1 smulU2 addPair smulPair
      coeffU1 coeffU2 Glues
    have hzm : ∀ a, mulA zeroA a = zeroA := fun a => by rw [hcomm, hmul0]
    have hcancel : ∀ a, mulA lamInv (mulA lam a) = a := by
      intro a; rw [← hassoc, hcomm lamInv lam, hlam, hcomm, hone]
    have hcancel' : ∀ a, mulA lam (mulA lamInv a) = a := by
      intro a; rw [← hassoc, hlam, hcomm, hone]
    have hlam0 : ∀ a, zeroA = mulA lam a → a = zeroA := by
      intro a h; rw [← hcancel a, ← h, hmul0]
    have fs0 : FinSupp (fun _ => zeroA) := ⟨0, fun _ _ => rfl⟩
    have fsδ : FinSupp (fun k => if k = 0 then oneA else zeroA) :=
      ⟨1, fun k hk => show (if k = 0 then oneA else zeroA) = zeroA from if_neg (by omega)⟩
    have fsδ' : ∀ a, FinSupp (fun k => if k = 0 then a else zeroA) :=
      fun a => ⟨1, fun k hk => show (if k = 0 then a else zeroA) = zeroA from if_neg (by omega)⟩
    have c1zero : ∀ p : Raw, p.1 = zeroA → (∀ k, p.2.2 k = zeroA) → ∀ m, coeffU1 p m = zeroA := by
      intro p h1 h2 m
      rcases m with (_ | k) | k
      exacts [h1, h2 k, rfl]
    have c2zero : ∀ p : Raw, p.1 = zeroA → (∀ k, p.2.2 k = zeroA) → ∀ m, coeffU2 p m = zeroA := by
      intro p h1 h2 m
      rcases m with (_ | k) | k
      exacts [h1, rfl, h2 k]
    have cross' := cross zeroA oneA mulA hassoc hcomm hone hmul0
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun r => ((mulA lam r.1, fun k => mulA lam (r.2.1 k), fun _ => zeroA),
        (r.1, r.2.2, fun _ => zeroA)), ?_, ?_, ?_, ?_, ?_⟩
      · rintro r ⟨⟨N, hN⟩, hg⟩
        refine ⟨⟨⟨N, fun k hk => by show mulA lam (r.2.1 k) = zeroA; rw [hN k hk, hmul0]⟩, fs0⟩,
          ⟨hg, fs0⟩, ?_⟩
        intro m
        rcases m with (_ | k) | k
        · rfl
        · exact (hmul0 lam).symm
        · exact (hmul0 lam).symm
      · intro r₁ r₂
        show ((mulA lam (addA r₁.1 r₂.1), fun k => mulA lam (addA (r₁.2.1 k) (r₂.2.1 k)),
            fun _ => zeroA), (addA r₁.1 r₂.1, fun k => addA (r₁.2.2 k) (r₂.2.2 k), fun _ => zeroA)) =
          ((addA (mulA lam r₁.1) (mulA lam r₂.1),
            fun k => addA (mulA lam (r₁.2.1 k)) (mulA lam (r₂.2.1 k)),
            fun _ => addA zeroA zeroA),
            (addA r₁.1 r₂.1, fun k => addA (r₁.2.2 k) (r₂.2.2 k), fun _ => addA zeroA zeroA))
        simp only [hdistr, hadd0]
      · intro r₁ r₂
        show ((mulA lam (mulA r₁.1 r₂.1), fun k => mulA lam (mulBranch r₁.1 r₁.2.1 r₂.1 r₂.2.1 k),
            fun _ => zeroA), (mulA r₁.1 r₂.1, mulBranch r₁.1 r₁.2.2 r₂.1 r₂.2.2, fun _ => zeroA)) =
          ((mulA r₁.1 (mulA lam r₂.1),
            mulBranch r₁.1 r₁.2.1 (mulA lam r₂.1) (fun k => mulA lam (r₂.2.1 k)),
            fun _ => mulA r₁.1 zeroA),
            (mulA r₁.1 r₂.1, mulBranch r₁.1 r₁.2.2 r₂.1 r₂.2.2, fun _ => mulA r₁.1 zeroA))
        have hsw : ∀ a b, mulA lam (mulA a b) = mulA a (mulA lam b) := by
          intro a b; rw [← hassoc, hcomm lam a, hassoc]
        have hsw' : ∀ a b, mulA lam (mulA a b) = mulA (mulA lam a) b := by
          intro a b; rw [← hassoc]
        have hbr : (fun k => mulA lam (mulBranch r₁.1 r₁.2.1 r₂.1 r₂.2.1 k)) =
            mulBranch r₁.1 r₁.2.1 (mulA lam r₂.1) (fun k => mulA lam (r₂.2.1 k)) := by
          funext k
          cases k with
          | zero =>
            show mulA lam (addA (mulA r₁.1 (r₂.2.1 0)) (mulA r₂.1 (r₁.2.1 0))) =
              addA (mulA r₁.1 (mulA lam (r₂.2.1 0))) (mulA (mulA lam r₂.1) (r₁.2.1 0))
            rw [hdistr, hsw, hsw']
          | succ m =>
            show mulA lam (addA (addA (mulA r₁.1 (r₂.2.1 (m + 1))) (mulA r₂.1 (r₁.2.1 (m + 1))))
                ((List.range (m + 1)).foldl
                  (fun acc j => addA acc (mulA (r₁.2.1 j) (r₂.2.1 (m - j)))) zeroA)) =
              addA (addA (mulA r₁.1 (mulA lam (r₂.2.1 (m + 1))))
                (mulA (mulA lam r₂.1) (r₁.2.1 (m + 1))))
                ((List.range (m + 1)).foldl
                  (fun acc j => addA acc (mulA (r₁.2.1 j) (mulA lam (r₂.2.1 (m - j))))) zeroA)
            rw [hdistr, hdistr, hsw, hsw', foldl_scale addA mulA lam hassoc hcomm hdistr, hmul0]
        rw [hbr, hsw, hmul0]
      · intro r₁ r₂ h
        have h2 := congrArg (fun z => z.1.2.1) h
        have h4 := congrArg (fun z => z.2.1) h
        have h5 := congrArg (fun z => z.2.2.1) h
        refine Prod.ext h4 (Prod.ext ?_ h5)
        funext k
        have := congrFun h2 k
        simp only at this
        rw [← hcancel (r₁.2.1 k), this, hcancel]
      · rintro ⟨⟨a, f, h⟩, ⟨c, g, h'⟩⟩ ⟨hf, -⟩ ⟨hg, -⟩ hgl
        have e0 : a = mulA lam c := hgl 0
        have eh : ∀ k, h k = zeroA := fun k => (hgl (Int.ofNat (k + 1))).trans (hmul0 lam)
        have eh' : ∀ k, h' k = zeroA := fun k => hlam0 _ (hgl (Int.negSucc k))
        refine ⟨(c, fun k => mulA lamInv (f k), g), ⟨?_, hg⟩, ?_⟩
        · obtain ⟨N, hN⟩ := hf
          exact ⟨N, fun k hk => by show mulA lamInv (f k) = zeroA; rw [show f k = zeroA from hN k hk, hmul0]⟩
        · show ((mulA lam c, fun k => mulA lam (mulA lamInv (f k)), fun _ => zeroA),
            (c, g, fun _ => zeroA)) = ((a, f, h), (c, g, h'))
          simp only [hcancel', e0]
          refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext rfl (Prod.ext rfl ?_))
          · funext k; exact (eh k).symm
          · funext k; exact (eh' k).symm
    · rintro hne ⟨e, -, -, hge, he⟩
      have e10 : e.1.1 = zeroA := (hge 0).trans (hmul0 lam)
      have e20 : e.2.1 = zeroA := hlam0 _ (hge (Int.negSucc 0))
      obtain ⟨r, -, hr⟩ := he ((zeroA, fun k => if k = 0 then oneA else zeroA, fun _ => zeroA),
        (zeroA, fun _ => zeroA, fun _ => zeroA)) ⟨fsδ, fs0⟩ ⟨fs0, fs0⟩ (by
          intro m
          rw [c1zero _ rfl (fun _ => rfl), c2zero _ rfl (fun _ => rfl), hmul0])
      obtain ⟨r', -, hr'⟩ := he ((zeroA, fun _ => zeroA, fun _ => zeroA),
        (zeroA, fun k => if k = 0 then oneA else zeroA, fun _ => zeroA)) ⟨fs0, fs0⟩ ⟨fsδ, fs0⟩ (by
          intro m
          rw [c1zero _ rfl (fun _ => rfl), c2zero _ rfl (fun _ => rfl), hmul0])
      have a1 := congrFun (congrArg (fun z => z.1.2.1) hr) 0
      have a2 := congrFun (congrArg (fun z => z.2.2.1) hr) 0
      have a3 := congrFun (congrArg (fun z => z.1.2.1) hr') 0
      have a4 := congrFun (congrArg (fun z => z.2.2.1) hr') 0
      change addA (mulA r.1 (e.1.2.1 0)) (mulA e.1.1 (r.2.1 0)) = oneA at a1
      change addA (mulA r.1 (e.2.2.1 0)) (mulA e.2.1 (r.2.2 0)) = zeroA at a2
      change addA (mulA r'.1 (e.1.2.1 0)) (mulA e.1.1 (r'.2.1 0)) = zeroA at a3
      change addA (mulA r'.1 (e.2.2.1 0)) (mulA e.2.1 (r'.2.2 0)) = oneA at a4
      rw [e10, hzm, hadd0] at a1 a3
      rw [e20, hzm, hadd0] at a2 a4
      exact hne (cross' _ _ _ _ a1 a2 a3 a4)
    · rintro hne ⟨e, -, -, -, he⟩
      obtain ⟨r, -, hr⟩ := he ((zeroA, fun _ => zeroA, fun k => if k = 0 then lam else zeroA),
        (oneA, fun _ => zeroA, fun _ => zeroA)) ⟨fs0, fsδ' lam⟩ ⟨fs0, fs0⟩ (by
          intro m
          have hA : coeffU1 (zeroA, fun _ => zeroA, fun k => if k = 0 then lam else zeroA) m =
              if m = 1 then lam else zeroA := by
            rcases m with (_ | k) | k
            · rfl
            · show (if k = 0 then lam else zeroA) = _
              by_cases hk : k = 0
              · subst hk; rfl
              · rw [if_neg hk, if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)]
            · exact (if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)).symm
          have hB : ∀ n, coeffU2 (oneA, fun _ => zeroA, fun _ => zeroA) n =
              if n = 0 then oneA else zeroA := by
            intro n
            rcases n with (_ | k) | k
            · rfl
            · exact (if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)).symm
            · exact (if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)).symm
          rw [hA, hB]
          by_cases hm : m = 1
          · rw [if_pos hm, if_pos (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega), hone]
          · rw [if_neg hm, if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega), hmul0])
      obtain ⟨r', -, hr'⟩ := he ((lam, fun _ => zeroA, fun _ => zeroA),
        (zeroA, fun _ => zeroA, fun k => if k = 0 then oneA else zeroA)) ⟨fs0, fs0⟩ ⟨fs0, fsδ⟩ (by
          intro m
          have hA : coeffU1 (lam, fun _ => zeroA, fun _ => zeroA) m =
              if m = 0 then lam else zeroA := by
            rcases m with (_ | k) | k
            · rfl
            · exact (if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)).symm
            · exact (if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)).symm
          have hB : ∀ n, coeffU2 (zeroA, fun _ => zeroA, fun k => if k = 0 then oneA else zeroA) n =
              if n = -1 then oneA else zeroA := by
            intro n
            rcases n with (_ | k) | k
            · exact (if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)).symm
            · exact (if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)).symm
            · show (if k = 0 then oneA else zeroA) = _
              by_cases hk : k = 0
              · subst hk; rfl
              · rw [if_neg hk, if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega)]
          rw [hA, hB]
          by_cases hm : m = 0
          · rw [if_pos hm, if_pos (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega), hone]
          · rw [if_neg hm, if_neg (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega), hmul0])
      have a1 := congrArg (fun z => z.2.1) hr
      have a2 := congrFun (congrArg (fun z => z.2.2.2) hr) 0
      have a3 := congrArg (fun z => z.2.1) hr'
      have a4 := congrFun (congrArg (fun z => z.2.2.2) hr') 0
      change mulA r.1 e.2.1 = oneA at a1
      change mulA r.1 (e.2.2.2 0) = zeroA at a2
      change mulA r'.1 e.2.1 = zeroA at a3
      change mulA r'.1 (e.2.2.2 0) = oneA at a4
      exact hne (cross' _ _ _ _ a1 a2 a3 a4)
