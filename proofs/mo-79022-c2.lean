import OMAStatements.S_mo_79022_c2
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

open OMA.S_mo_79022_c2
namespace BorelVerma
noncomputable section
private lemma vec_ind {P : V → Prop} (x : V) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ n (a : ℂ), P (a • v n)) : P x := by
  refine Finsupp.induction_linear x zero add ?_
  intro n a
  simpa [v, Finsupp.smul_single] using smul n a

private lemma col (f : ℕ → V) (n : ℕ) :
    Finsupp.linearCombination ℂ f (v n) = f n := by
  simp [v, Finsupp.linearCombination_single]

variable (m : ℤ)
private lemma fV (n : ℕ) : F (v n) = v (n+1) := col _ _
private lemma eV (n : ℕ) : E m (v (n+1)) = c m n • v n := col _ _
private lemma e0 : E m (v 0) = 0 := col _ _
private lemma hV (n : ℕ) : H m (v n) = (w m n : ℂ) • v n := col _ _
private lemma aV (a : ℂ) (n : ℕ) : A m a (v n) = a^(w m n) • v n := col _ _
private lemma u0 (b : ℂ) : U m b (v 0) = v 0 := col _ _
private lemma he (x : V) : H m (E m x) = E m (H m x) + (2:ℂ) • E m x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; module
  | smul n a =>
    cases n with
    | zero => simp [hV,e0]
    | succ n => simp only [map_smul,hV,eV,w]; push_cast; module

private lemma hf (x : V) : H m (F x) = F (H m x) - (2:ℂ) • F x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; module
  | smul n a => simp only [map_smul,hV,fV,w]; push_cast; module

private lemma ef (x : V) : E m (F x) = F (E m x) + H m x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; module
  | smul n a =>
    cases n with
    | zero => simp [hV,eV,fV,e0,c,w]
    | succ n => simp only [map_smul,hV,fV,eV,c,w]; push_cast; module

private lemma uf (b : ℂ) (x : V) : U m b (F x) =
    F (U m b x) + b • H m (U m b x) - b^2 • E m (U m b x) := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; module
  | smul n a =>
    simp only [map_smul,fV,U,col,orbit]
    module

private lemma ueh (b : ℂ) (n : ℕ) :
    U m b (E m (v n)) = E m (U m b (v n)) ∧
    U m b (H m (v n)) = H m (U m b (v n)) - (2*b) • E m (U m b (v n)) := by
  induction n with
  | zero => simp [e0,u0,hV]
  | succ n ih =>
    obtain ⟨i,j⟩ := ih
    rw [← fV n, ef, hf]
    simp only [map_add,map_sub,map_smul,uf,i,j,ef,hf,he]
    constructor <;> module

private lemma ue (b : ℂ) (x : V) : U m b (E m x) = E m (U m b x) := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n a => simp only [map_smul,(ueh m b n).1]

private lemma uh (b : ℂ) (x : V) : U m b (H m x) =
    H m (U m b x) - (2*b) • E m (U m b x) := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; module
  | smul n a => simp only [map_smul,(ueh m b n).2]; module

private lemma uId (x : V) : U m 0 x = x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n a =>
    rw [map_smul]
    congr 1
    induction n with
    | zero => exact u0 _ _
    | succ n ih => rw [← fV,uf,ih]; simp

private lemma uMul (b t : ℂ) (x : V) : U m b (U m t x) = U m (b+t) x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n a =>
    simp only [map_smul]
    congr 1
    induction n with
    | zero => simp only [u0]
    | succ n ih =>
      rw [← fV]
      simp only [map_add,map_sub,map_smul,uf,uh,ue,ih]
      module

private lemma aId (x : V) : A m 1 x = x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n a => simp [aV]

private lemma aMul (a d : ℂ) (x : V) : A m a (A m d x) = A m (a*d) x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n r => simp only [map_smul,aV,mul_zpow]; module

private lemma step (a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    a^(w m n) = a^2 * a^(w m (n+1)) := by
  rw [show w m n = (2:ℤ) + w m (n+1) by unfold w; omega, zpow_add₀ ha]
  norm_num

private lemma af (a : ℂ) (ha : a ≠ 0) (x : V) :
    a^2 • A m a (F x) = F (A m a x) := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | smul n r =>
    simp only [map_smul,aV,fV]
    rw [step m a ha n]
    module

private lemma ae (a : ℂ) (ha : a ≠ 0) (x : V) :
    A m a (E m x) = a^2 • E m (A m a x) := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | smul n r =>
    cases n with
    | zero => simp [aV,e0]
    | succ n =>
      simp only [map_smul,aV,eV]
      rw [step m a ha n]
      module

private lemma ah (a : ℂ) (x : V) : A m a (H m x) = H m (A m a x) := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n r => simp only [map_smul,aV,hV]; module

private lemma au (a b : ℂ) (ha : a ≠ 0) (x : V) :
    A m a (U m b x) = U m (a^2*b) (A m a x) := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n r =>
    simp only [map_smul]
    congr 1
    induction n with
    | zero => simp only [u0,aV,map_smul]
    | succ n ih =>
      apply (smul_right_injective V (pow_ne_zero 2 ha))
      dsimp only
      rw [← fV,← map_smul (U m (a^2*b)),af m a ha]
      simp only [uf,map_sub,map_add,map_smul,ah,ae m a ha,smul_sub,smul_add,af m a ha,ih]
      module

private lemma du (n : ℕ) (l : V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun b => l (U m b (v n))) (l (E m (v n))) 0 := by
  induction n generalizing l with
  | zero =>
    simpa only [u0,e0,map_zero] using hasDerivAt_const (0:ℂ) (l (v 0))
  | succ n ih =>
    have h := (ih (l.comp F)).fun_add ((hasDerivAt_id' (0:ℂ)).fun_mul (ih (l.comp (H m))))
    have d := h.fun_sub (((hasDerivAt_id' (0:ℂ)).fun_mul (hasDerivAt_id' (0:ℂ))).fun_mul
      (ih (l.comp (E m))))
    rw [← fV]
    simpa only [LinearMap.comp_apply,uId,uf,ef,map_add,map_sub,map_smul,
      smul_eq_mul,sq,mul_zero,zero_mul,one_mul,add_zero,sub_zero] using d

private lemma derivs (x : V) (l : V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun b => l (U m b x)) (l (E m x)) 0 ∧
    HasDerivAt (fun a => l (A m a x)) (l (H m x)) 1 := by
  induction x using vec_ind with
  | zero => simp [hasDerivAt_const]
  | add x y hx hy =>
    simpa only [map_add] using And.intro (hx.1.fun_add hy.1) (hx.2.fun_add hy.2)
  | smul n r =>
    have d := (hasDerivAt_zpow (w m n) (1:ℂ) (Or.inl one_ne_zero)).mul_const (l (v n))
    constructor
    · simpa only [map_smul,smul_eq_mul] using (du m n l).const_mul r
    · simpa only [map_smul,smul_eq_mul,aV,hV,one_zpow,mul_one] using d.const_mul r

private lemma compat : Compatible m :=
  ⟨fun x => ⟨he m x,hf m x,ef m x⟩, fun x => ⟨uId m x, aId m x⟩,
   fun a d b t ha _ x => ⟨aMul m a d x,uMul m b t x,au m a b ha x,uf m b x,
      ue m b x,uh m b x,ae m a ha x,af m a ha x,ah m a x⟩,derivs m⟩

private def L : Op := Finsupp.linearCombination ℂ (fun
  | 0 => 0
  | n+1 => v n)
private def R (m : ℤ) : Op := Finsupp.linearCombination ℂ (fun n => (c m n)⁻¹ • v (n+1))
private lemma lV (n : ℕ) : L (v (n+1)) = v n := col _ _
private lemma rV (n : ℕ) : R m (v n) = (c m n)⁻¹ • v (n+1) := col _ _
private lemma lf (x : V) : L (F x) = x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n r => simp only [map_smul,fV,lV]

private lemma f_iff (x : V) : F x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← lf x,h,map_zero]
  · rintro rfl; exact map_zero _

private lemma coeff0 (x : V) : F x 0 = 0 := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | smul n r => rw [map_smul,fV]; simp [v]

private lemma pos (h : 0 ≤ m) : E m (F (v m.toNat)) = 0 ∧ F (v m.toNat) ≠ 0 := by
  have hnat : (m.toNat : ℂ) = (m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg h
  constructor
  · simp [fV,eV,c,hnat]
  · rw [ne_eq,f_iff]; simp [v]

private lemma cn (h : m < 0) (n : ℕ) : c m n ≠ 0 := by
  unfold c
  apply mul_ne_zero
  · exact_mod_cast Nat.succ_ne_zero n
  · apply sub_ne_zero.mpr
    exact_mod_cast (show m ≠ (n:ℤ) by omega)

private lemma er (h : m < 0) (x : V) : E m (R m x) = x := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul n r => simp only [map_smul,rV,eV,inv_smul_smul₀ (cn m h n)]

private lemma re (h : m < 0) (x : V) : R m (E m x) = x - x 0 • v 0 := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,hx,hy,Finsupp.add_apply]
    module
  | smul n r =>
    cases n with
    | zero =>
      have h0 : (r • v 0) 0 = r := by simp [v]
      simp [h0,e0]
    | succ n =>
      have h0 : (r • v (n+1)) 0 = 0 := by simp [v]
      simp only [map_smul,eV,rV,smul_inv_smul₀ (cn m h n),h0,zero_smul,sub_zero]

private lemma fl (x : V) : F (L x) = x - x 0 • v 0 := by
  induction x using vec_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,Finsupp.add_apply]; module
  | smul n r =>
    cases n with
    | zero =>
      have h0 : (r • v 0) 0 = r := by simp [v]
      have hl : L (v 0) = 0 := col _ _
      simp [h0,hl]
    | succ n =>
      have h0 : (r • v (n+1)) 0 = 0 := by simp [v]
      simp only [map_smul,lV,fV,h0,zero_smul,sub_zero]

private lemma neg (h : m < 0) (x : V) : E m (F x) = 0 ↔ x = 0 := by
  constructor
  · intro g
    have p := re m h (F x)
    rw [g,map_zero,coeff0,zero_smul,sub_zero] at p
    exact (f_iff x).mp p.symm
  · rintro rfl; simp

private lemma harm (h : m < 0) (x : V) (g : F (E m x) = 0) : x = x 0 • v 0 := by
  have p := re m h x
  rw [(f_iff _).mp g,map_zero] at p
  exact sub_eq_zero.mp p.symm

end
end BorelVerma

open BorelVerma

theorem OMA.solution : type_of% @OMA.S_mo_79022_c2.main := by
  intro m
  refine ⟨compat m, ?_, pos m, ?_⟩
  · intro s hs
    simp only [map_smul,smul_eq_zero,hs,false_or,f_iff]
    refine ⟨fun _ e => e, ?_⟩
    constructor
    · intro hf
      by_contra! hn
      obtain ⟨e,f⟩ := pos m hn
      exact f ((f_iff _).mpr (hf _ e))
    · intro h x
      exact (neg m h x).mp
  intro h x
  refine ⟨f_iff _, ?_, (neg m h x).trans (f_iff x).symm, neg m h x, ?_, ?_⟩
  · refine ⟨fun g => ⟨_,harm m h x g⟩,?_⟩
    rintro ⟨a,rfl⟩
    simp [e0]
  · refine ⟨x 0 • v 0, ⟨by simp [e0], L x, (fl x).symm⟩,?_⟩
    rintro y ⟨hy,z,hz⟩
    have e := congrArg (fun u : V => u 0) hz
    change (x-y) 0 = F z 0 at e
    rw [Finsupp.sub_apply,coeff0,sub_eq_zero] at e
    rw [e]
    exact harm m h y hy
  · exact ⟨0, ⟨by simp,R m x,by rw [sub_zero,er m h]⟩,fun y g => (neg m h y).mp g.1⟩
