import OMAStatements.S_mo_315406
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.X315
open OMA.S_mo_315406
open OMA.S_mo_315406.Word

variable {A B C : Type}

theorem lin_gen [AddCommGroup B] (f : A → B) (x : A) : lin f (gen x) = f x := by
  simp [lin, gen]

theorem hom_ext_gen [AddCommGroup B] {f g : Chains A →+ B}
    (h : ∀ x, f (gen x) = g (gen x)) : f = g := by
  apply Finsupp.addHom_ext
  intro x n
  have : Finsupp.single x n = n • gen x := by simp [gen]
  rw [this, map_zsmul, map_zsmul, h]

theorem eq_on_gen [AddCommGroup B] (f g : Chains A →+ B)
    (h : ∀ x, f (gen x) = g (gen x)) (z : Chains A) : f z = g z := by
  rw [hom_ext_gen h]

theorem send_gen (f : A → B) (x : A) : send f (gen x) = gen (f x) := lin_gen _ _

theorem total_gen (d : Chains B →+ Chains B) (t : Word A B) : total d (gen t) = face d t :=
  lin_gen _ _

theorem total_pt (d : Chains B →+ Chains B) (a : A) (b : B) :
    total d (gen (pt a b)) = inc a (d (gen b)) := by
  rw [total_gen]; rfl

theorem total_push (d : Chains B →+ Chains B) (a : A) (t : Word A B) :
    total d (gen (push a t)) = gen t - cone a (total d (gen t)) - inc a (dropV (gen t)) := by
  rw [total_gen, total_gen]; rfl

theorem cone_gen (a : A) (t : Word A B) : cone a (gen t) = gen (push a t) := send_gen _ _
theorem inc_gen (a : A) (b : B) : inc a (gen b) = gen (pt a b) := send_gen _ _
theorem dropV_pt (a : A) (b : B) : dropV (gen (pt a b)) = gen b := lin_gen _ _
theorem dropV_push (a : A) (t : Word A B) : dropV (gen (push a t)) = 0 := lin_gen _ _

theorem total_cone (d : Chains B →+ Chains B) (a : A) (y : Chains (Word A B)) :
    total d (cone a y) = y - cone a (total d y) - inc a (dropV y) := by
  have := eq_on_gen ((total d).comp (cone a))
    (AddMonoidHom.id _ - (cone a).comp (total d) - (inc a).comp dropV) (fun t => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
        cone_gen, total_push]) y
  simpa using this

theorem total_inc (d : Chains B →+ Chains B) (a : A) (c : Chains B) :
    total d (inc a c) = inc a (d c) := by
  have := eq_on_gen ((total d).comp (inc a)) ((inc a).comp d) (fun b => by
      simp only [AddMonoidHom.comp_apply, inc_gen, total_pt]) c
  simpa using this

theorem dropV_inc (a : A) (c : Chains B) : dropV (inc a c) = c := by
  have := eq_on_gen ((dropV).comp (inc a)) (AddMonoidHom.id _) (fun b => by
      simp only [AddMonoidHom.comp_apply, inc_gen, dropV_pt, AddMonoidHom.id_apply]) c
  simpa using this

theorem dropV_cone (a : A) (c : Chains (Word A B)) : dropV (cone a c) = 0 := by
  have := eq_on_gen ((dropV).comp (cone a)) 0 (fun b => by
      simp only [AddMonoidHom.comp_apply, cone_gen, dropV_push, AddMonoidHom.zero_apply]) c
  simpa using this

theorem dropV_total (d : Chains B →+ Chains B) (y : Chains (Word A B)) :
    dropV (total d y) = d (dropV y) := by
  have := eq_on_gen ((dropV).comp (total d)) (d.comp dropV) (fun t => by
      cases t with
      | pt a b => simp only [AddMonoidHom.comp_apply, total_pt, dropV_inc, dropV_pt]
      | push a t => simp only [AddMonoidHom.comp_apply, total_push, map_sub, dropV_cone,
          dropV_inc, dropV_push, map_zero, sub_zero, sub_self]) y
  simpa using this

theorem total_total (d : Chains B →+ Chains B) (hd : ∀ x, d (d x) = 0) (y : Chains (Word A B)) :
    total d (total d y) = 0 := by
  have := eq_on_gen ((total d).comp (total d)) 0 (fun t => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
      induction t with
      | pt a b => rw [total_pt, total_inc, hd, map_zero]
      | push a t ih =>
        rw [total_push, map_sub, map_sub, total_cone, total_inc, ih, dropV_total, map_zero]
        abel) y
  simpa using this

/-- relabel compatibility. -/
theorem send_relabel_inc (f : A → A) (g : B → B) (a : A) (c : Chains B) :
    send (relabel f g) (inc a c) = inc (f a) (send g c) := by
  have := eq_on_gen ((send (relabel f g)).comp (inc a)) ((inc (f a)).comp (send g)) (fun b => by
      simp only [AddMonoidHom.comp_apply, inc_gen, send_gen]; rfl) c
  simpa using this

theorem send_relabel_cone (f : A → A) (g : B → B) (a : A) (c : Chains (Word A B)) :
    send (relabel f g) (cone a c) = cone (f a) (send (relabel f g) c) := by
  have := eq_on_gen ((send (relabel f g)).comp (cone a))
    ((cone (f a)).comp (send (relabel f g))) (fun b => by
      simp only [AddMonoidHom.comp_apply, cone_gen, send_gen]; rfl) c
  simpa using this

theorem dropV_send_relabel (f : A → A) (g : B → B) (c : Chains (Word A B)) :
    dropV (send (relabel f g) c) = send g (dropV c) := by
  have := eq_on_gen ((dropV).comp (send (relabel f g))) ((send g).comp dropV) (fun t => by
      cases t with
      | pt a b =>
        simp only [AddMonoidHom.comp_apply, send_gen, dropV_pt]
        exact dropV_pt (f a) (g b)
      | push a t =>
        simp only [AddMonoidHom.comp_apply, send_gen, dropV_push, map_zero]
        exact dropV_push _ _) c
  simpa using this

theorem total_send_relabel (d : Chains B →+ Chains B) (f : A → A) (g : B → B)
    (hd : ∀ y, d (send g y) = send g (d y)) (y : Chains (Word A B)) :
    total d (send (relabel f g) y) = send (relabel f g) (total d y) := by
  have := eq_on_gen ((total d).comp (send (relabel f g))) ((send (relabel f g)).comp (total d))
    (fun t => by
      simp only [AddMonoidHom.comp_apply]
      induction t with
      | pt a b =>
        rw [send_gen, total_pt, send_relabel_inc, ← hd, send_gen]
        exact total_pt d (f a) (g b)
      | push a t ih =>
        rw [send_gen, total_push, map_sub, map_sub, send_relabel_cone, send_relabel_inc,
          ← ih, ← dropV_send_relabel, send_gen]
        exact total_push d (f a) (relabel f g t)) y
  simpa using this


theorem gen_mem_spanZ {P : A → Prop} {x : A} (h : P x) : gen x ∈ spanZ P :=
  AddSubgroup.subset_closure ⟨x, h, rfl⟩

theorem map_mem_spanZ (f : Chains A →+ Chains B) (P : B → Prop)
    (h : ∀ x, f (gen x) ∈ spanZ P) (z : Chains A) : f z ∈ spanZ P := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single a n =>
    have : Finsupp.single a n = n • gen a := by simp [gen]
    rw [this, map_zsmul]; exact AddSubgroup.zsmul_mem _ (h a) n

theorem map_spanZ_le {Y : Type} [AddCommGroup Y] (f : Chains A →+ Y) (P : A → Prop)
    (S : AddSubgroup Y) (h : ∀ x, P x → f (gen x) ∈ S) : ∀ z ∈ spanZ P, f z ∈ S := by
  intro z hz
  have : spanZ P ≤ S.comap f := by
    rw [spanZ, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩; exact h x hx
  exact this hz

theorem spanZ_mono {P P' : A → Prop} (h : ∀ x, P x → P' x) : spanZ P ≤ spanZ P' := by
  intro z hz
  exact map_spanZ_le (AddMonoidHom.id _) P _ (fun x hx => gen_mem_spanZ (h x hx)) z hz

@[simp] theorem col_pt (a : A) (b : B) : col (pt a b) = 0 := rfl
@[simp] theorem col_push (a : A) (t : Word A B) : col (push a t) = col t + 1 := rfl
@[simp] theorem lastB_pt (a : A) (b : B) : lastB (pt a b) = b := rfl
@[simp] theorem lastB_push (a : A) (t : Word A B) : lastB (push a t) = lastB t := rfl
@[simp] theorem degree_eq (x : Basis A B) : degree x = col x + col (lastB x) := rfl
@[simp] theorem relabel_pt (f : A → A) (g : B → B) (a : A) (b : B) :
    relabel f g (pt a b) = pt (f a) (g b) := rfl
@[simp] theorem relabel_push (f : A → A) (g : B → B) (a : A) (t : Word A B) :
    relabel f g (push a t) = push (f a) (relabel f g t) := rfl

@[simp] theorem col_relabel (f : A → A) (g : B → B) (t : Word A B) :
    col (relabel f g t) = col t := by
  induction t with
  | pt a b => rfl
  | push a t ih => simp [ih]

@[simp] theorem lastB_relabel (f : A → A) (g : B → B) (t : Word A B) :
    lastB (relabel f g t) = g (lastB t) := by
  induction t with
  | pt a b => rfl
  | push a t ih => simp [ih]

theorem relabel_relabel (f f' : A → A) (g g' : B → B) (t : Word A B) :
    relabel f g (relabel f' g' t) = relabel (fun a => f (f' a)) (fun b => g (g' b)) t := by
  induction t with
  | pt a b => rfl
  | push a t ih => simp [ih]

theorem relabel_congr {f f' : A → A} {g g' : B → B} (hf : ∀ a, f a = f' a) (hg : ∀ b, g b = g' b)
    (t : Word A B) : relabel f g t = relabel f' g' t := by
  have h1 : f = f' := funext hf
  have h2 : g = g' := funext hg
  subst h1; subst h2; rfl

theorem relabel_id' {f : A → A} {g : B → B} (hf : ∀ a, f a = a) (hg : ∀ b, g b = b)
    (t : Word A B) : relabel f g t = t := by
  induction t with
  | pt a b => simp [hf, hg]
  | push a t ih => simp [hf, ih]

theorem relabel_mul_free {G : Type} [Group G] (g : G) (t : Word G B)
    (h : relabel (g * ·) id t = t) : g = 1 := by
  cases t with
  | pt a b =>
    simp only [relabel_pt, pt.injEq] at h
    exact mul_eq_right.mp h.1
  | push a t =>
    simp only [relabel_push, push.injEq] at h
    exact mul_eq_right.mp h.1

theorem total0_deg (x : Word A B) :
    total (0 : Chains B →+ Chains B) (gen x) ∈ spanZ (fun y => col y + 1 = col x) := by
  induction x with
  | pt a b => rw [total_pt]; simp
  | push a t ih =>
    rw [total_push]
    refine sub_mem (sub_mem (gen_mem_spanZ (by simp)) ?_) ?_
    · exact map_spanZ_le (cone a) _ _ (fun y hy => by
        rw [cone_gen]; exact gen_mem_spanZ (by simp [hy])) _ ih
    · cases t with
      | pt a' b => rw [dropV_pt, inc_gen]; exact gen_mem_spanZ (by simp)
      | push a' t => rw [dropV_push, map_zero]; exact zero_mem _

theorem total_deg {C : Type} (d : Chains (Word C Unit) →+ Chains (Word C Unit))
    (hd : ∀ b, d (gen b) ∈ spanZ (fun y => col y + 1 = col b)) (x : Basis A C) :
    total d (gen x) ∈ spanZ (fun y : Basis A C => degree y + 1 = degree x ∧ col y ≤ col x) := by
  induction x with
  | pt a b =>
    rw [total_pt]
    exact map_spanZ_le (inc a) _ _ (fun y hy => by
      rw [inc_gen]; exact gen_mem_spanZ (by simp [hy])) _ (hd b)
  | push a t ih =>
    rw [total_push]
    refine sub_mem (sub_mem (gen_mem_spanZ (by simp; omega)) ?_) ?_
    · exact map_spanZ_le (cone a) _ _ (fun y hy => by
        rw [cone_gen]; exact gen_mem_spanZ (by simp at hy ⊢; omega)) _ ih
    · cases t with
      | pt a' b => rw [dropV_pt, inc_gen]; exact gen_mem_spanZ (by simp; omega)
      | push a' t => rw [dropV_push, map_zero]; exact zero_mem _

/-! tensorBar is the total differential. -/
theorem pairWord_front (t : Word A B) : pairWord (lastB t) (front t) = t := by
  induction t with
  | pt a b => rfl
  | push a t ih => exact congrArg (push a) ih

theorem send_pairWord_cone (b : B) (a : A) (c : Chains (Word A Unit)) :
    send (pairWord b) (cone a c) = cone a (send (pairWord b) c) := by
  have := eq_on_gen ((send (pairWord b)).comp (cone a)) ((cone a).comp (send (pairWord b)))
    (fun w => by simp only [AddMonoidHom.comp_apply, cone_gen, send_gen]; rfl) c
  simpa using this

theorem send_pairWord_push (a : A) (w : Word A Unit) (c : Chains B) :
    send (fun b => pairWord b (push a w)) c = cone a (send (fun b => pairWord b w) c) := by
  have := eq_on_gen (send (fun b => pairWord b (push a w)))
    ((cone a).comp (send (fun b => pairWord b w)))
    (fun w => by simp only [AddMonoidHom.comp_apply, cone_gen, send_gen]; rfl) c
  simpa using this

theorem send_pairWord_pt (a : A) (c : Chains B) :
    send (fun b => pairWord b (pt a ())) c = inc a c := rfl

theorem tensorBar_gen {Q G : Type} (x : Basis Q G) :
    tensorBar Q G (gen x) = send (pairWord (lastB x)) (barD Q (gen (front x))) +
    ((-1 : ℤ) ^ col x) • send (fun b => pairWord b (front x)) (barD G (gen (lastB x))) :=
  lin_gen _ _

theorem tensorBar_eq (Q G : Type) : tensorBar Q G = total (barD G) := by
  apply hom_ext_gen
  intro x
  induction x with
  | pt a b =>
    rw [tensorBar_gen, total_pt]
    simp only [front, barD, total_pt, col_pt, pow_zero, one_smul, lastB_pt]
    rw [AddMonoidHom.zero_apply, map_zero, map_zero, zero_add]; rfl
  | push a t ih =>
    rw [tensorBar_gen, total_push, ← ih, tensorBar_gen]
    simp only [front, barD, total_push, map_sub, col_push, lastB_push, send_pairWord_cone,
      send_pairWord_push, pow_succ, mul_neg, mul_one, neg_smul, smul_neg]
    rw [send_gen, pairWord_front]
    have hinc : send (pairWord (lastB t)) (inc a (dropV (gen (front t)))) = inc a (dropV (gen t)) := by
      cases t with
      | pt a' b => simp only [front, dropV_pt, inc_gen, send_gen]; rfl
      | push a' t => simp only [front, dropV_push, map_zero]
    rw [hinc]
    have : ((-1 : ℤ) ^ col t) • cone a (send (fun b => pairWord b (front t)) ((total 0) (gen (lastB t)))) =
      cone a (((-1 : ℤ) ^ col t) • send (fun b => pairWord b (front t)) ((total 0) (gen (lastB t)))) := by
      rw [map_zsmul]
    rw [this, map_add]
    abel


section grp
variable {K G Q : Type} [Group K] [Group G] [Group Q]

theorem barD_barD (x : Chains (Word G Unit)) : barD G (barD G x) = 0 :=
  total_total 0 (fun _ => rfl) x

theorem barD_send_relabel (f : G → G) (y : Chains (Word G Unit)) :
    barD G (send (relabel f id) y) = send (relabel f id) (barD G y) :=
  total_send_relabel 0 f id (fun y => by simp) y

theorem dropV_barD (x : Chains (Word G Unit)) : dropV (barD G x) = 0 := by
  rw [barD, dropV_total]; rfl

theorem dropV_spanZ_pos (n : ℕ) (x : Chains (Word A B)) (hx : x ∈ spanZ (fun t => col t = n + 1)) :
    dropV x = 0 := by
  have := map_spanZ_le dropV _ ⊥ (fun t ht => by
    cases t with
    | pt a b => simp at ht
    | push a t => rw [dropV_push]; exact zero_mem _) x hx
  simpa using this

theorem restricted_proof (ι : K →* G) (hι : Function.Injective ι) : Restricted ι := by
  refine ⟨fun k x h => ?_, fun k x => barD_send_relabel _ x, barD_barD, fun x => total0_deg x,
    dropV_barD, fun z => ⟨inc 1 z, map_mem_spanZ (inc 1) _ (fun u => by
      rw [inc_gen]; exact gen_mem_spanZ (by simp)) z, dropV_inc _ _⟩, ?_⟩
  · have h1 := relabel_mul_free (ι k) x h
    exact hι (h1.trans (map_one ι).symm)
  · intro n x hx hd h0
    refine ⟨cone 1 x, map_spanZ_le (cone 1) _ _ (fun t ht => by
      rw [cone_gen]; exact gen_mem_spanZ (by simp [ht])) x hx, ?_⟩
    have hdx : dropV x = 0 := by
      cases n with
      | zero => exact h0 rfl
      | succ n => exact dropV_spanZ_pos n x hx
    have := total_cone (0 : Chains Unit →+ Chains Unit) (1 : G) x
    rw [barD, this, ← barD, hd, hdx]; simp

theorem translate_eq (π : G →* Q) (g : G) (x : Basis Q G) :
    translate π g x = relabel (π g * ·) (relabel (g * ·) id) x := rfl

@[simp] theorem col_translate (π : G →* Q) (g : G) (x : Basis Q G) :
    col (translate π g x) = col x := col_relabel _ _ _
@[simp] theorem lastB_translate (π : G →* Q) (g : G) (x : Basis Q G) :
    lastB (translate π g x) = relabel (g * ·) id (lastB x) := lastB_relabel _ _ _
@[simp] theorem degree_translate (π : G →* Q) (g : G) (x : Basis Q G) :
    degree (translate π g x) = degree x := by simp

theorem act_gen (π : G →* Q) (g : G) (x : Basis Q G) : act π g (gen x) = gen (translate π g x) :=
  send_gen _ _

theorem tensorBar_act (π : G →* Q) (g : G) (z : Chains (Basis Q G)) :
    tensorBar Q G (act π g z) = act π g (tensorBar Q G z) := by
  rw [tensorBar_eq]
  exact total_send_relabel _ _ _ (fun y => barD_send_relabel _ y) z

theorem tensorBar_tensorBar (z : Chains (Basis Q G)) : tensorBar Q G (tensorBar Q G z) = 0 := by
  rw [tensorBar_eq]; exact total_total _ barD_barD z

theorem tensorBar_piece (n k : ℕ) (z : Chains (Basis Q G)) (hz : z ∈ piece Q G (n+1) k) :
    tensorBar Q G z ∈ piece Q G n k := by
  refine map_spanZ_le _ _ _ (fun x hx => ?_) z hz
  rw [tensorBar_eq]
  refine spanZ_mono (fun y hy => ?_) (total_deg _ (fun b => total0_deg b) x)
  constructor <;> omega

theorem tensorBar_piece0 (k : ℕ) (z : Chains (Basis Q G)) (hz : z ∈ piece Q G 0 k) :
    tensorBar Q G z = 0 := by
  have := map_spanZ_le (tensorBar Q G) _ ⊥ (fun x hx => by
    rw [tensorBar_eq]
    cases x with
    | push a t => simp at hx
    | pt a b =>
      cases b with
      | push g t => simp at hx
      | pt g u => rw [total_pt, barD, total_pt]; simp) z hz
  simpa using this

theorem aug_gen (x : Basis Q G) : aug Q G (gen x) =
    match x with
    | pt _ (pt _ _) => 1
    | _ => 0 := by
  cases x with
  | push a t => simp [aug, dropV_push]
  | pt a b =>
    cases b with
    | push g t => simp [aug, dropV_pt, dropV_push]
    | pt g u => simp [aug, dropV_pt, lin_gen]

theorem aug_tensorBar (z : Chains (Basis Q G)) : aug Q G (tensorBar Q G z) = 0 := by
  simp only [aug, AddMonoidHom.comp_apply, tensorBar_eq, dropV_total]
  rw [barD, dropV_total]; simp

theorem chainsUnit_zero (w : Chains Unit) (h : lin (fun _ : Unit => (1 : ℤ)) w = 0) : w = 0 := by
  have hw : w = (w ()) • gen () := by
    refine Finsupp.ext (fun u => ?_)
    cases u; simp [gen]
  rw [hw, map_zsmul, lin_gen] at h
  simp at h
  rw [hw, h, zero_smul]

theorem tensorBar_exact (n : ℕ) (z : Chains (Basis Q G)) (hz : z ∈ piece Q G n n)
    (hd : tensorBar Q G z = 0) (h0 : n = 0 → aug Q G z = 0) :
    ∃ y ∈ piece Q G (n+1) (n+1), tensorBar Q G y = z := by
  let H : Chains (Basis Q G) →+ Chains (Basis Q G) :=
    cone 1 + (inc 1).comp ((cone (1 : G)).comp dropV)
  refine ⟨H z, map_spanZ_le H _ _ (fun x hx => ?_) z hz, ?_⟩
  · simp only [H, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, cone_gen]
    refine add_mem (gen_mem_spanZ (by simp at hx ⊢; omega)) ?_
    cases x with
    | pt a b => rw [dropV_pt, cone_gen, inc_gen]; exact gen_mem_spanZ (by simp at hx ⊢; omega)
    | push a t => rw [dropV_push]; simp
  · have hdd : dropV (dropV z) = 0 := by
      cases n with
      | zero => exact chainsUnit_zero _ (h0 rfl)
      | succ n =>
        have := map_spanZ_le (dropV.comp (dropV : Chains (Basis Q G) →+ _)) _ ⊥ (fun x hx => by
          cases x with
          | push a t => simp [dropV_push]
          | pt a b =>
            cases b with
            | push g t => simp [dropV_pt, dropV_push]
            | pt g u => simp at hx) z hz
        simpa using this
    rw [tensorBar_eq] at hd ⊢
    have h1 : barD G (dropV z) = 0 := by rw [← dropV_total, hd, map_zero]
    simp only [H, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, total_cone, total_inc,
      hd, map_zero, sub_zero]
    rw [barD, total_cone, ← barD, h1, hdd]; simp

end grp


section B
variable {K G Q : Type} [Group K] [Group G] [Group Q]

theorem act_mul (π : G →* Q) (g h : G) (z : Chains (Basis Q G)) :
    act π (g * h) z = act π g (act π h z) := by
  have := eq_on_gen (act π (g * h)) ((act π g).comp (act π h)) (fun x => by
    simp only [AddMonoidHom.comp_apply, act_gen, translate_eq, relabel_relabel]
    congr 1
    refine relabel_congr (fun a => by simp [mul_assoc]) (fun b => ?_) x
    exact relabel_congr (fun a => by simp [mul_assoc]) (fun _ => rfl) b) z
  simpa using this

theorem resolution_proof (π : G →* Q) :
    Resolution π (tensorBar Q G) (aug Q G) (piece Q G) := by
  refine ⟨fun x => ?_, fun g h x => ?_, fun g x hx => ?_, fun n k => rfl,
    fun n k l hkl => spanZ_mono (fun x hx => ⟨hx.1, hx.2.trans hkl⟩), fun n k hnk => ?_,
    fun n k g z hz => ?_, fun n k => ?_, tensorBar_tensorBar, tensorBar_act π,
    fun n k z hz => tensorBar_piece n k z hz, fun z hz => tensorBar_piece0 0 z hz,
    fun g z => ?_, fun a => ?_, aug_tensorBar, fun n z hz hd h0 => tensorBar_exact n z hz hd h0⟩
  · rw [translate_eq]
    exact relabel_id' (fun a => by simp) (fun b => relabel_id' (fun a => by simp) (fun _ => rfl) b) x
  · simp only [translate_eq, relabel_relabel]
    refine relabel_congr (fun a => by simp [mul_assoc]) (fun b => ?_) x
    exact relabel_congr (fun a => by simp [mul_assoc]) (fun _ => rfl) b
  · have := congrArg lastB hx
    rw [lastB_translate] at this
    exact relabel_mul_free g _ this
  · unfold piece
    congr 1
    funext x
    apply propext
    exact ⟨And.left, fun h => ⟨h, by simp at h; omega⟩⟩
  · exact map_spanZ_le (act π g) _ _ (fun x hx => by
      rw [act_gen]; exact gen_mem_spanZ (by simpa using hx)) z hz
  · classical
    refine ⟨lin (fun x => if degree x = n ∧ col x ≤ k then gen x else 0), fun g z => ?_,
      fun z => map_mem_spanZ _ _ (fun x => ?_) z, fun z hz => ?_⟩
    · exact eq_on_gen ((lin (fun x => if degree x = n ∧ col x ≤ k then gen x else 0)).comp
        (act π g)) ((act π g).comp (lin (fun x => if degree x = n ∧ col x ≤ k then gen x else 0)))
        (fun x => by
          simp only [AddMonoidHom.comp_apply, act_gen, lin_gen, degree_translate,
            col_translate]
          split_ifs <;> simp [act_gen]) z
    · rw [lin_gen]; split_ifs with h
      · exact gen_mem_spanZ h
      · exact zero_mem _
    · have := map_spanZ_le ((lin (fun x => if degree x = n ∧ col x ≤ k then gen x else 0)) -
        AddMonoidHom.id _) _ ⊥ (fun x hx => by
          simp only [AddMonoidHom.sub_apply, lin_gen, AddMonoidHom.id_apply]
          rw [if_pos hx, sub_self]; exact zero_mem _) z hz
      simpa [sub_eq_zero] using this
  · exact eq_on_gen ((aug Q G).comp (act π g)) (aug Q G) (fun x => by
      simp only [AddMonoidHom.comp_apply, act_gen]
      cases x with
      | push a t => rw [aug_gen, aug_gen]; rfl
      | pt a b =>
        cases b with
        | push g' t => rw [aug_gen, aug_gen]; rfl
        | pt g' u => rw [aug_gen, aug_gen]; rfl) z
  · refine ⟨a • gen (pt 1 (pt 1 ())), zsmul_mem (gen_mem_spanZ (by simp)) a, ?_⟩
    rw [map_zsmul, aug_gen]; simp

/-! extendT -/
variable (V : Coeff G)

theorem extendT_tmul {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) (x : X)
    (m : V.M) : extendT V f (x ⊗ₜ[ℤ] m) = f x ⊗ₜ[ℤ] m := rfl

theorem extendT_comp {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : Y →+ Z) (g : X →+ Y) (w : X ⊗[ℤ] V.M) :
    extendT V f (extendT V g w) = extendT V (f.comp g) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem extendT_congr {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f g : X →+ Y) (h : ∀ x, f x = g x) (w : X ⊗[ℤ] V.M) : extendT V f w = extendT V g w := by
  rw [show f = g from AddMonoidHom.ext h]

theorem extendT_id {X : Type} [AddCommGroup X] (w : X ⊗[ℤ] V.M) :
    extendT V (AddMonoidHom.id X) w = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem extendT_zero' {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    (h : ∀ x, f x = 0) (w : X ⊗[ℤ] V.M) : extendT V f w = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => rw [extendT_tmul, h, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem extendT_relations {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    (a : G → X →+ X) (a' : G → Y →+ Y) (h : ∀ g x, f (a g x) = a' g (f x)) :
    ∀ z ∈ relations V a, extendT V f z ∈ relations V a' := by
  intro z hz
  have : relations V a ≤ (relations V a').comap (extendT V f) := by
    rw [relations, AddSubgroup.closure_le]
    rintro _ ⟨g, x, m, rfl⟩
    show extendT V f (balance V a g x m) ∈ relations V a'
    simp only [balance, map_sub, extendT_tmul, h]
    exact AddSubgroup.subset_closure ⟨g, f x, m, rfl⟩
  exact this hz

theorem faithfulCut_of_proj (π : G →* Q) (U : AddSubgroup (Chains (Basis Q G)))
    (h : ∀ g z, z ∈ U → act π g z ∈ U) (P : Chains (Basis Q G) →+ Chains (Basis Q G))
    (hP : ∀ g z, P (act π g z) = act π g (P z)) (hPU : ∀ z, P z ∈ U)
    (hPid : ∀ z ∈ U, P z = z) : FaithfulCut V π U h := by
  let P' : Chains (Basis Q G) →+ U := P.codRestrict U hPU
  ext z
  simp only [AddSubgroup.mem_comap]
  constructor
  · intro hz
    have h1 := extendT_relations V P' (act π) (cutAct π U h) (fun g x => by
      apply Subtype.ext; exact hP g x) _ hz
    rw [extendT_comp] at h1
    rwa [extendT_congr V _ (AddMonoidHom.id _) (fun x => Subtype.ext (hPid x.1 x.2)),
      extendT_id] at h1
  · intro hz
    exact extendT_relations V U.subtype (cutAct π U h) (act π) (fun g x => rfl) z hz

end B


section C
variable {K G Q : Type} [Group K] [Group G] [Group Q] (V : Coeff G)

theorem balance_mul (π : G →* Q) (g h : G) (x : Chains (Basis Q G)) (m : V.M) :
    balance V (act π) (g * h) x m =
      balance V (act π) g (act π h x) (V.rho h m) + balance V (act π) h x m := by
  simp only [balance, act_mul, V.mul]; abel

theorem rel_eq (ι : K →* G) (π : G →* Q) (s : Q → G) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (hs : ∀ q, π (s q) = q) : relations V (act π) = twoStage V ι π s := by
  have hK : ∀ k, act π (ι k) = send (relabel id (relabel (ι k * ·) id)) := by
    intro k; unfold act; congr 1; funext x
    rw [translate_eq]
    exact relabel_congr (fun a => by rw [(hker _).2 ⟨k, rfl⟩, one_mul]; rfl) (fun _ => rfl) x
  have hQ : ∀ q, act π (s q) = send (relabel (q * ·) (relabel (s q * ·) id)) := by
    intro q; unfold act; congr 1; funext x
    rw [translate_eq]; exact relabel_congr (fun a => by rw [hs]) (fun _ => rfl) x
  apply le_antisymm
  · rw [relations, AddSubgroup.closure_le]
    rintro _ ⟨g, x, m, rfl⟩
    obtain ⟨k, hk⟩ := (hker ((s (π g))⁻¹ * g)).1 (by rw [map_mul, map_inv, hs, inv_mul_cancel])
    have hg : s (π g) * ι k = g := by rw [hk, mul_inv_cancel_left]
    show balance V (act π) g x m ∈ twoStage V ι π s
    rw [← hg, balance_mul]
    refine add_mem (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure
      ⟨π g, act π (ι k) x, V.rho (ι k) m, ?_⟩))
      (AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨k, x, m, ?_⟩))
    · rw [balance, hQ]
    · rw [balance, hK]
  · refine sup_le ?_ ?_
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨k, x, m, rfl⟩
      rw [← hK]; exact AddSubgroup.subset_closure ⟨ι k, x, m, rfl⟩
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨q, x, m, rfl⟩
      rw [← hQ]; exact AddSubgroup.subset_closure ⟨s q, x, m, rfl⟩

theorem range_extendT_spanZ (P : Basis Q G → Prop) :
    (extendT V (spanZ P).subtype).range =
      AddSubgroup.closure {z | ∃ (x : Basis Q G) (m : V.M), P x ∧ z = gen x ⊗ₜ[ℤ] m} := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u m =>
      rw [extendT_tmul]
      exact map_spanZ_le ((TensorProduct.mk ℤ (Chains (Basis Q G)) V.M).flip m).toAddMonoidHom P
        (AddSubgroup.closure {z | ∃ (x : Basis Q G) (m : V.M), P x ∧ z = gen x ⊗ₜ[ℤ] m})
        (fun x hx => AddSubgroup.subset_closure ⟨x, m, hx, rfl⟩) u.1 u.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨x, m, hx, rfl⟩
    show _ ∈ (extendT V (spanZ P).subtype).range
    exact ⟨(⟨gen x, gen_mem_spanZ hx⟩ : spanZ P) ⊗ₜ[ℤ] m, rfl⟩

theorem model_eq (ι : K →* G) (π : G →* Q) (s : Q → G) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (hs : ∀ q, π (s q) = q) :
    induced V (tensorBar Q G) (piece Q G) (relations V (act π)) = lhsModel V ι π s := by
  unfold induced lhsModel
  rw [rel_eq V ι π s hker hs]
  congr 1
  funext n k
  split_ifs with hk
  · have : AddSubgroup.closure {z | ∃ (x : Basis Q G) (m : V.M), degree x = n ∧ (col x : ℤ) ≤ k ∧
        z = gen x ⊗ₜ[ℤ] m} = ⊥ := by
      rw [eq_bot_iff, AddSubgroup.closure_le]
      rintro _ ⟨x, m, _, hc, rfl⟩
      omega
    rw [this, sup_bot_eq]
  · rw [piece, range_extendT_spanZ]
    congr 2
    ext z
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, m, ⟨h1, h2⟩, rfl⟩; exact ⟨x, m, h1, by omega, rfl⟩
    · rintro ⟨x, m, h1, h2, rfl⟩; exact ⟨x, m, ⟨h1, by omega⟩, rfl⟩

end C

section D
variable {X : Type} [AddCommGroup X]

theorem page_iterated (T : Model X) (hmono : ∀ n k l, k ≤ l → T.filt n k ≤ T.filt n l)
    (hrel : ∀ n k, T.rel ≤ T.filt n k) (hdd : ∀ x, T.diff (T.diff x) = 0) (n : ℕ) (k : ℤ) :
    Nonempty (T.page n k 2 ≃+ T.iterated n k) := by
  have h12 : (T.terms n k 2).1 ≤ T.outerCycles n k := by
    intro x hx
    exact ⟨⟨hx.1, hmono _ _ _ (by omega) hx.2⟩, AddSubgroup.mem_sup_left hx.2⟩
  let φ : (T.terms n k 2).1 →+ T.iterated n k :=
    (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion h12)
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      have hy1 : y.1 ∈ T.filt n k := y.2.1.1
      have hy3 : T.diff y.1 ∈ T.filt (n - 1) (k - 2) ⊔ (T.filt n (k - 1)).map T.diff := y.2.2
      obtain ⟨a, ha, b, ⟨w, hw, rfl⟩, hab⟩ := AddSubgroup.mem_sup.1 hy3
      have hmem : y.1 - w ∈ (T.terms n k 2).1 := by
        refine AddSubgroup.mem_inf.2 ⟨sub_mem hy1 (hmono _ _ _ (by omega) hw), ?_⟩
        show T.diff (y.1 - w) ∈ T.filt (n - 1) (k - 2)
        rw [map_sub, ← hab]; simpa using ha
      refine ⟨⟨y.1 - w, hmem⟩, ?_⟩
      show (QuotientAddGroup.mk (AddSubgroup.inclusion h12 ⟨y.1 - w, hmem⟩) : T.iterated n k) = _
      rw [QuotientAddGroup.eq]
      show -(y.1 - w) + y.1 ∈ T.outerBoundaries n k
      rw [neg_sub, sub_add_cancel]
      exact AddSubgroup.mem_sup_left hw
  have hker : φ.ker = (T.terms n k 2).2.comap (T.terms n k 2).1.subtype := by
    ext ⟨x, hx⟩
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_comap]
    show (QuotientAddGroup.mk (AddSubgroup.inclusion h12 ⟨x, hx⟩) : T.iterated n k) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    show x ∈ T.outerBoundaries n k ↔ x ∈ (T.terms n k 2).2
    constructor
    · intro h
      obtain ⟨f, hf, b, ⟨y, ⟨hy1, hy2⟩, rfl⟩, hfb⟩ := AddSubgroup.mem_sup.1 h
      refine AddSubgroup.mem_sup.2 ⟨f, ⟨hf, ?_⟩, T.diff y, ⟨?_, AddSubgroup.mem_sup_right
        ⟨y, by rw [show k + 2 - 1 = k + 1 by ring]; exact hy1, rfl⟩⟩, hfb⟩
      · show T.diff f ∈ T.filt (n - 1) (k - 1 - (2 - 1))
        have : f = x - T.diff y := by rw [← hfb]; abel
        rw [this, map_sub, hdd, sub_zero, show k - 1 - (2 - 1) = k - 2 by ring]
        exact hx.2
      · have := hy2; rwa [show k + 1 - 1 = k by ring] at this
    · intro h
      obtain ⟨a, ha, b, ⟨hb1, hb2⟩, hab⟩ := AddSubgroup.mem_sup.1 h
      obtain ⟨r, hr, c, ⟨y, hy, rfl⟩, hrc⟩ := AddSubgroup.mem_sup.1 hb2
      rw [← hab, ← hrc, ← add_assoc]
      have hy' : y ∈ T.filt (n + 1) (k + 1) := by
        rw [show k + 2 - 1 = k + 1 by ring] at hy; exact hy
      refine add_mem (AddSubgroup.mem_sup_left (add_mem ha.1 (hrel _ _ hr)))
        (AddSubgroup.mem_sup_right ⟨y, ⟨hy', ?_⟩, rfl⟩)
      show T.diff y ∈ T.filt n (k + 1 - 1)
      rw [show k + 1 - 1 = k by ring, show T.diff y = b - r by rw [← hrc]; abel]
      exact sub_mem hb1 (hrel _ _ hr)
  have e1 := QuotientAddGroup.quotientAddEquivOfEq hker.symm
  exact ⟨e1.trans (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

end D


section E
variable {K G Q : Type} [Group K] [Group G] [Group Q] (V : Coeff G)

theorem piece_top (n j : ℕ) (h : n ≤ j) : piece Q G n j = piece Q G n n := by
  unfold piece
  congr 1
  funext x
  apply propext
  constructor
  · intro h1; exact ⟨h1.1, by have := h1.1; simp at this; omega⟩
  · intro h1; exact ⟨h1.1, by have := h1.1; simp at this; omega⟩

theorem piece_act (π : G →* Q) (n k : ℕ) (g : G) (z : Chains (Basis Q G))
    (hz : z ∈ piece Q G n k) : act π g z ∈ piece Q G n k :=
  map_spanZ_le (act π g) _ _ (fun x hx => by
      rw [act_gen]; exact gen_mem_spanZ (by simpa using hx)) z hz

theorem diff_piece (n k : ℕ) (u : Chains (Basis Q G)) (hu : u ∈ piece Q G n k) :
    tensorBar Q G u ∈ piece Q G (n-1) k := by
  cases n with
  | zero => rw [tensorBar_piece0 k u hu]; exact zero_mem _
  | succ n => exact tensorBar_piece n k u hu

noncomputable abbrev TT (π : G →* Q) := induced V (tensorBar Q G) (piece Q G) (relations V (act π))

theorem TT_filt (π : G →* Q) (n : ℕ) (k : ℤ) : (TT V π).filt n k = if k < 0 then
    relations V (act π) else relations V (act π) ⊔
      (extendT V (piece Q G n k.toNat).subtype).range := rfl

theorem TT_filt_top (π : G →* Q) (n : ℕ) (k : ℤ) (h : (n : ℤ) ≤ k) :
    (TT V π).filt n k = (TT V π).filt n n := by
  rw [TT_filt, TT_filt, if_neg (by omega), if_neg (by omega), piece_top n k.toNat (by omega),
    piece_top n (n : ℤ).toNat (by omega)]

theorem valid_proof (π : G →* Q) : (TT V π).Valid := by
  have hdr : ∀ x ∈ relations V (act π), extendT V (tensorBar Q G) x ∈ relations V (act π) :=
    extendT_relations V _ _ _ (fun g x => tensorBar_act π g x)
  have hrange : ∀ n k (w : piece Q G n k ⊗[ℤ] V.M),
      extendT V (tensorBar Q G) (extendT V (piece Q G n k).subtype w) ∈
        (extendT V (piece Q G (n-1) k).subtype).range := by
    intro n k w
    let D' : piece Q G n k →+ piece Q G (n-1) k :=
      ((tensorBar Q G).comp (piece Q G n k).subtype).codRestrict _
        (fun u => diff_piece n k u.1 u.2)
    refine ⟨extendT V D' w, ?_⟩
    rw [extendT_comp, extendT_comp]
    exact extendT_congr V _ _ (fun _ => rfl) w
  refine ⟨fun x => ?_, hdr, fun n k => ?_, fun n k l hkl => ?_, fun n k x hx => ?_,
    fun k x hx => ?_⟩
  · show extendT V _ (extendT V _ x) = 0
    rw [extendT_comp]; exact extendT_zero' V _ (fun y => tensorBar_tensorBar y) x
  · rw [TT_filt]; split_ifs
    · exact le_rfl
    · exact le_sup_left
  · rw [TT_filt, TT_filt]
    split_ifs with h1 h2
    · exact le_rfl
    · exact le_sup_left
    · omega
    · apply sup_le_sup_left
      rintro _ ⟨w, rfl⟩
      have hle : piece Q G n k.toNat ≤ piece Q G n l.toNat :=
        spanZ_mono (fun x hx => ⟨hx.1, hx.2.trans (by omega)⟩)
      exact ⟨extendT V (AddSubgroup.inclusion hle) w, by
          rw [extendT_comp]; exact extendT_congr V _ _ (fun _ => rfl) w⟩
  · rw [TT_filt] at hx ⊢
    split_ifs at hx ⊢ with h
    · exact hdr x hx
    · obtain ⟨a, ha, b, ⟨w, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hx
      rw [map_add]
      exact add_mem (AddSubgroup.mem_sup_left (hdr a ha))
        (AddSubgroup.mem_sup_right (hrange n k.toNat w))
  · rw [TT_filt] at hx
    split_ifs at hx with h
    · exact hdr x hx
    · obtain ⟨a, ha, b, ⟨w, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hx
      show extendT V _ (a + extendT V _ w) ∈ _
      rw [map_add, extendT_comp, extendT_zero' V _ (fun u => tensorBar_piece0 _ u.1 u.2) w,
        add_zero]
      exact hdr a ha

theorem page_zero {X : Type} [AddCommGroup X] (T : Model X) (n : ℕ) (k r : ℤ)
    (h : (T.terms n k r).1 ≤ (T.terms n k r).2) : ∀ x : T.page n k r, x = 0 := by
  unfold Model.page
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H y => exact (QuotientAddGroup.eq_zero_iff _).2 (h y.2)

theorem vanish_proof (π : G →* Q) : ∀ (n : ℕ) (k r : ℤ), k < 0 ∨ (n : ℤ) < k →
    ∀ x : (TT V π).page n k r, x = 0 := by
  intro n k r hk
  apply page_zero
  intro x hx
  rcases hk with hk | hk
  · have h1 : x ∈ (TT V π).filt n k := hx.1
    have h2 := h1
    rw [TT_filt, if_pos hk] at h2
    exact AddSubgroup.mem_sup_right ⟨h1, AddSubgroup.mem_sup_left h2⟩
  · refine AddSubgroup.mem_sup_left ⟨?_, ?_⟩
    · have h1 : x ∈ (TT V π).filt n k := hx.1
      rw [TT_filt_top V π n k (by omega)] at h1
      rw [TT_filt_top V π n (k-1) (by omega)]; exact h1
    · have h2 := hx.2
      show _ ∈ (TT V π).filt (n-1) (k - 1 - (r - 1))
      rw [show k - 1 - (r - 1) = k - r by ring]; exact h2

theorem stable_proof (π : G →* Q) : ∀ (n : ℕ) (k r : ℤ), k < r → (n : ℤ) + 1 ≤ k + r - 1 →
    (TT V π).terms n k r = (TT V π).graded n k := by
  intro n k r h1 h2
  have hr1 : (TT V π).filt (n-1) (k - r) = relations V (act π) := by
    rw [TT_filt, if_pos (by omega)]
  have hr2 : (TT V π).filt (n-1) (k - 1 - (r - 1)) = relations V (act π) := by
    rw [TT_filt, if_pos (by omega)]
  have hr3 : (TT V π).filt (n+1) (k + r - 1) = (TT V π).filt (n+1) ((n + 1 : ℕ) : ℤ) :=
    TT_filt_top V π (n+1) _ (by push_cast; omega)
  apply Prod.ext
  · show (TT V π).filt n k ⊓ ((TT V π).filt (n-1) (k - r)).comap (TT V π).diff = _
    rw [hr1]; rfl
  · show (TT V π).filt n (k-1) ⊓ ((TT V π).filt (n-1) (k - 1 - (r - 1))).comap (TT V π).diff ⊔
      ((TT V π).filt n k ⊓ ((TT V π).rel ⊔ ((TT V π).filt (n+1) (k + r - 1)).map (TT V π).diff)) = _
    rw [hr2, hr3]; rfl

end E


section F
variable {K G Q : Type} [Group K] [Group G] [Group Q] (V : Coeff G)

theorem innerAct_tmul (g : G) (x : Chains (Word G Unit)) (m : V.M) :
    innerAct V g (x ⊗ₜ[ℤ] m) = send (relabel (g * ·) id) x ⊗ₜ[ℤ] V.rho g m := rfl

theorem send_relabel_comp (f f' : G → G) (x : Chains (Word G Unit)) :
    send (relabel f id) (send (relabel f' id) x) = send (relabel (fun a => f (f' a)) id) x := by
  have := eq_on_gen ((send (relabel f id)).comp (send (relabel f' id)))
    (send (relabel (fun a => f (f' a)) id)) (fun t => by
      simp only [AddMonoidHom.comp_apply, send_gen, relabel_relabel]) x
  simpa using this

theorem innerAct_mul (g h : G) (y : Chains (Word G Unit) ⊗[ℤ] V.M) :
    innerAct V (g * h) y = innerAct V g (innerAct V h y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
    rw [innerAct_tmul, innerAct_tmul, innerAct_tmul, send_relabel_comp, V.mul]
    congr 2
    simp only [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem innerAct_K (ι : K →* G) (k : K) (y : Chains (Word G Unit) ⊗[ℤ] V.M) :
    innerAct V (ι k) y - y ∈ (innerPres V ι).rel := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => exact AddSubgroup.subset_closure ⟨k, x, m, rfl⟩
  | add x y hx hy =>
    have : innerAct V (ι k) (x + y) - (x + y) = (innerAct V (ι k) x - x) +
      (innerAct V (ι k) y - y) := by rw [map_add]; abel
    rw [this]; exact add_mem hx hy

theorem innerAct_rel (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (g : G)
    (y : Chains (Word G Unit) ⊗[ℤ] V.M) (hy : y ∈ (innerPres V ι).rel) :
    innerAct V g y ∈ (innerPres V ι).rel := by
  have : (innerPres V ι).rel ≤ (innerPres V ι).rel.comap (innerAct V g) := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k, x, m, rfl⟩
    obtain ⟨k', hk'⟩ := (hker (g * ι k * g⁻¹)).1 (by
      rw [map_mul, map_mul, map_inv, (hker _).2 ⟨k, rfl⟩, mul_one, mul_inv_cancel])
    show innerAct V g (innerAct V (ι k) (x ⊗ₜ[ℤ] m) - x ⊗ₜ[ℤ] m) ∈ (innerPres V ι).rel
    rw [map_sub, ← innerAct_mul, show g * ι k = ι k' * g by rw [hk']; group, innerAct_mul]
    exact innerAct_K V ι k' _
  exact this hy

theorem innerAct_deg (ι : K →* G) (g : G) (q : ℕ) (y : Chains (Word G Unit) ⊗[ℤ] V.M)
    (hy : y ∈ (innerPres V ι).deg q) : innerAct V g y ∈ (innerPres V ι).deg q := by
  have : (innerPres V ι).deg q ≤ ((innerPres V ι).deg q).comap (innerAct V g) := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨b, m, hb, rfl⟩
    show innerAct V g (gen b ⊗ₜ[ℤ] m) ∈ (innerPres V ι).deg q
    rw [innerAct_tmul, send_gen]
    exact AddSubgroup.subset_closure ⟨_, _, by simp [hb], rfl⟩
  exact this hy

theorem innerAct_d (ι : K →* G) (g : G) (y : Chains (Word G Unit) ⊗[ℤ] V.M) :
    (innerPres V ι).d (innerAct V g y) = innerAct V g ((innerPres V ι).d y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
    show extendT V (barD G) _ = innerAct V g (extendT V (barD G) _)
    rw [innerAct_tmul, extendT_tmul, extendT_tmul, innerAct_tmul, barD_send_relabel]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem innerAct_cycles (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (g : G) (q : ℕ) (y : Chains (Word G Unit) ⊗[ℤ] V.M) (hy : y ∈ (innerPres V ι).cycles q) :
    innerAct V g y ∈ (innerPres V ι).cycles q := by
  refine AddSubgroup.mem_inf.2 ⟨innerAct_deg V ι g q y hy.1, ?_⟩
  show (innerPres V ι).d (innerAct V g y) ∈ (innerPres V ι).rel
  rw [innerAct_d]; exact innerAct_rel V ι π hker g _ hy.2

theorem innerAct_bounds (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (g : G) (q : ℕ) (y : Chains (Word G Unit) ⊗[ℤ] V.M) (hy : y ∈ (innerPres V ι).bounds q) :
    innerAct V g y ∈ (innerPres V ι).bounds q := by
  refine AddSubgroup.mem_inf.2 ⟨innerAct_deg V ι g q y hy.1, ?_⟩
  obtain ⟨r, hr, b, ⟨w, hw, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hy.2
  rw [map_add, ← innerAct_d]
  exact add_mem (AddSubgroup.mem_sup_left (innerAct_rel V ι π hker g r hr))
    (AddSubgroup.mem_sup_right ⟨_, innerAct_deg V ι g _ w hw, rfl⟩)

noncomputable def cycMap (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (g : G) (q : ℕ) : (innerPres V ι).cycles q →+ (innerPres V ι).cycles q :=
  ((innerAct V g).comp ((innerPres V ι).cycles q).subtype).codRestrict _
    (fun z => innerAct_cycles V ι π hker g q z.1 z.2)

noncomputable def hMap (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (g : G) (q : ℕ) : (innerPres V ι).H q →+ (innerPres V ι).H q :=
  QuotientAddGroup.map _ _ (cycMap V ι π hker g q) (fun z hz =>
    innerAct_bounds V ι π hker g q z.1 hz)

theorem hMap_mk (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (g : G) (q : ℕ) (z : (innerPres V ι).cycles q) :
    hMap V ι π hker g q (QuotientAddGroup.mk z) = QuotientAddGroup.mk (cycMap V ι π hker g q z) :=
  rfl

theorem hMap_K (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (g : G) (k : K) (q : ℕ) (w : (innerPres V ι).H q) :
    hMap V ι π hker (ι k * g) q w = hMap V ι π hker g q w := by
  induction w using QuotientAddGroup.induction_on with
  | H z =>
    rw [hMap_mk, hMap_mk, QuotientAddGroup.eq]
    have hz1 := innerAct_cycles V ι π hker g q z.1 z.2
    have hz2 := innerAct_cycles V ι π hker (ι k * g) q z.1 z.2
    show -(innerAct V (ι k * g) z.1) + innerAct V g z.1 ∈ (innerPres V ι).bounds q
    have hz1' : innerAct V g z.1 ∈ (innerPres V ι).deg q := hz1.1
    have hz2' : innerAct V (ι k * g) z.1 ∈ (innerPres V ι).deg q := hz2.1
    refine AddSubgroup.mem_inf.2 ⟨add_mem (neg_mem hz2') hz1', AddSubgroup.mem_sup_left ?_⟩
    rw [innerAct_mul, show -(innerAct V (ι k) (innerAct V g z.1)) + innerAct V g z.1 =
      -(innerAct V (ι k) (innerAct V g z.1) - innerAct V g z.1) by abel]
    exact neg_mem (innerAct_K V ι k _)

theorem hMap_mul (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (g h : G) (q : ℕ) (w : (innerPres V ι).H q) :
    hMap V ι π hker (g * h) q w = hMap V ι π hker g q (hMap V ι π hker h q w) := by
  induction w using QuotientAddGroup.induction_on with
  | H z =>
    rw [hMap_mk, hMap_mk, hMap_mk]
    congr 1
    apply Subtype.ext
    exact innerAct_mul V g h z.1

noncomputable def coeffW (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (s : Q → G) (hs : ∀ q, π (s q) = q) (q : ℕ) : Coeff Q where
  M := (innerPres V ι).H q
  group := inferInstance
  rho a := hMap V ι π hker (s a) q
  one w := by
    obtain ⟨k, hk⟩ := (hker (s 1)).1 (hs 1)
    have : s 1 = ι k * 1 := by rw [mul_one, hk]
    rw [this, hMap_K]
    induction w using QuotientAddGroup.induction_on with
    | H z =>
      rw [hMap_mk]; congr 1; apply Subtype.ext
      show innerAct V 1 z.1 = z.1
      induction z.1 using TensorProduct.induction_on with
      | zero => simp
      | tmul x m =>
        rw [innerAct_tmul, V.one]
        congr 1
        have := eq_on_gen (send (relabel ((1 : G) * ·) id)) (AddMonoidHom.id _) (fun t => by
          rw [send_gen, relabel_id' (fun a => one_mul a) (fun _ => rfl)]; rfl) x
        simpa using this
      | add x y hx hy => rw [map_add, hx, hy]
  mul a b w := by
    obtain ⟨k, hk⟩ := (hker (s (a * b) * (s a * s b)⁻¹)).1 (by
      rw [map_mul, map_inv, map_mul, hs, hs, hs, mul_inv_cancel])
    have : s (a * b) = ι k * (s a * s b) := by rw [hk]; group
    show hMap V ι π hker (s (a * b)) q w = hMap V ι π hker (s a) q (hMap V ι π hker (s b) q w)
    rw [this, hMap_K, hMap_mul]

theorem innerModule_W (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (s : Q → G) (hs : ∀ q, π (s q) = q) (q : ℕ) :
    InnerModule V ι s q (coeffW V ι π hker s hs q) (AddEquiv.refl _) := by
  intro a z
  exact ⟨cycMap V ι π hker (s a) q z, rfl, rfl⟩

end F


/-! Building blocks for the E2 identification (box embedding of inner chains in a column). -/
section Gbox
variable {K G Q : Type} [Group K] [Group G] [Group Q] (V : Coeff G)

theorem front_pairWord (b : B) (u : Word A Unit) : front (pairWord b u) = u := by
  induction u with
  | pt a v => cases v; rfl
  | push a t ih => exact congrArg (push a) ih

theorem lastB_pairWord (b : B) (u : Word A Unit) : lastB (pairWord b u) = b := by
  induction u with
  | pt a v => rfl
  | push a t ih => exact ih

theorem col_pairWord (b : B) (u : Word A Unit) : col (pairWord b u) = col u := by
  induction u with
  | pt a v => rfl
  | push a t ih => simp [pairWord, ih]

noncomputable def box (u : Word Q Unit) :
    Chains (Word G Unit) ⊗[ℤ] V.M →+ Raw Q V :=
  extendT V (send (fun b => pairWord b u))

noncomputable def prd (c : Chains (Word Q Unit)) :
    Chains (Word G Unit) ⊗[ℤ] V.M →+ Raw Q V :=
  extendT V (lin fun b => send (pairWord b) c)

theorem tensorBar_box_chain (u : Word Q Unit) (x : Chains (Word G Unit)) :
    tensorBar Q G (send (fun b => pairWord b u) x) =
      lin (fun b => send (pairWord b) (barD Q (gen u))) x +
      ((-1 : ℤ) ^ col u) • send (fun b => pairWord b u) (barD G x) := by
  have := eq_on_gen ((tensorBar Q G).comp (send (fun b => pairWord b u)))
    (lin (fun b => send (pairWord b) (barD Q (gen u))) +
      ((-1 : ℤ) ^ col u) • (send (fun b => pairWord b u)).comp (barD G)) (fun b => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
        send_gen, lin_gen, tensorBar_gen, front_pairWord, lastB_pairWord, col_pairWord]) x
  simpa using this

theorem diff_box (u : Word Q Unit) (y : Chains (Word G Unit) ⊗[ℤ] V.M) :
    extendT V (tensorBar Q G) (box V u y) =
      prd V (barD Q (gen u)) y + ((-1 : ℤ) ^ col u) • box V u (extendT V (barD G) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
    simp only [box, prd, extendT_tmul, tensorBar_box_chain, TensorProduct.add_tmul,
      TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel

theorem relabel_pairWord (f : Q → Q) (g : Word G Unit → Word G Unit) (b : Word G Unit)
    (u : Word Q Unit) : relabel f g (pairWord b u) = pairWord (g b) (relabel f id u) := by
  induction u with
  | pt a v => rfl
  | push a t ih => exact congrArg (push (f a)) ih

theorem box_rel (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (u : Word Q Unit) (y : Chains (Word G Unit) ⊗[ℤ] V.M) (hy : y ∈ (innerPres V ι).rel) :
    box V u y ∈ relations V (act π) := by
  have : (innerPres V ι).rel ≤ (relations V (act π)).comap (box V u) := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k, x, m, rfl⟩
    have h1 : send (fun b => pairWord b u) (send (relabel (ι k * ·) id) x) =
        act π (ι k) (send (fun b => pairWord b u) x) := by
      have := eq_on_gen ((send (fun b => pairWord b u)).comp (send (relabel (ι k * ·) id)))
        ((act π (ι k)).comp (send (fun b => pairWord b u))) (fun b => by
          simp only [AddMonoidHom.comp_apply, send_gen, act_gen, translate_eq, relabel_pairWord]
          congr 2
          exact (relabel_id' (fun a => by rw [(hker _).2 ⟨k, rfl⟩, one_mul]) (fun _ => rfl) u).symm) x
      simpa using this
    show box V u (send (relabel (ι k * ·) id) x ⊗ₜ[ℤ] V.rho (ι k) m - x ⊗ₜ[ℤ] m) ∈
      relations V (act π)
    rw [map_sub, box, extendT_tmul, extendT_tmul, h1]
    exact AddSubgroup.subset_closure ⟨ι k, _, m, rfl⟩
  exact this hy

theorem box_filt (ι : K →* G) (u : Word Q Unit) (j : ℕ) (y : Chains (Word G Unit) ⊗[ℤ] V.M)
    (hy : y ∈ (innerPres V ι).deg j) :
    box V u y ∈ AddSubgroup.closure {z | ∃ (x : Basis Q G) (m : V.M),
      degree x = col u + j ∧ col x ≤ col u ∧ z = gen x ⊗ₜ[ℤ] m} := by
  have : (innerPres V ι).deg j ≤ (AddSubgroup.closure {z | ∃ (x : Basis Q G) (m : V.M),
      degree x = col u + j ∧ col x ≤ col u ∧ z = gen x ⊗ₜ[ℤ] m}).comap (box V u) := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨b, m, hb, rfl⟩
    show box V u (gen b ⊗ₜ[ℤ] m) ∈ AddSubgroup.closure {z | ∃ (x : Basis Q G) (m : V.M),
      degree x = col u + j ∧ col x ≤ col u ∧ z = gen x ⊗ₜ[ℤ] m}
    rw [box, extendT_tmul, send_gen]
    exact AddSubgroup.subset_closure ⟨_, m, by simp [col_pairWord, lastB_pairWord, hb],
      by simp [col_pairWord], rfl⟩
  exact this hy

end Gbox

end OMA.X315

open scoped TensorProduct

namespace OMA.X315
open OMA.S_mo_315406
open OMA.S_mo_315406.Word

section H1
variable {A B : Type}

def hd : Word A B → A
  | pt a _ => a
  | push a _ => a

@[simp] theorem hd_pt (a : A) (b : B) : hd (pt a b) = a := rfl
@[simp] theorem hd_push (a : A) (t : Word A B) : hd (push a t) = a := rfl

theorem hd_relabel (f : A → A) (g : B → B) (t : Word A B) : hd (relabel f g t) = f (hd t) := by
  cases t <;> rfl

theorem hd_front (t : Word A B) : hd (front t) = hd t := by
  cases t <;> rfl

theorem front_relabel (f : A → A) (g : B → B) (t : Word A B) :
    front (relabel f g t) = relabel f id (front t) := by
  induction t with
  | pt a b => rfl
  | push a t ih => exact congrArg (push (f a)) ih

theorem col_front (t : Word A B) : col (front t) = col t := by
  induction t with
  | pt a b => rfl
  | push a t ih => simp [front, ih]

variable {M Y : Type} [AddCommGroup M] [AddCommGroup Y]

theorem tens_mem (f : (Chains A ⊗[ℤ] M) →+ Y) (S : AddSubgroup Y)
    (h : ∀ a m, f (gen a ⊗ₜ[ℤ] m) ∈ S) (z : Chains A ⊗[ℤ] M) : f z ∈ S := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul c m =>
    induction c using Finsupp.induction_linear with
    | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
    | add c1 c2 h1 h2 => rw [TensorProduct.add_tmul, map_add]; exact add_mem h1 h2
    | single a n =>
      have : Finsupp.single a n = n • gen a := by simp [gen]
      rw [this, ← TensorProduct.smul_tmul', map_zsmul]; exact zsmul_mem (h a m) n
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem tens_ext (f g : (Chains A ⊗[ℤ] M) →+ Y)
    (h : ∀ a m, f (gen a ⊗ₜ[ℤ] m) = g (gen a ⊗ₜ[ℤ] m)) (z : Chains A ⊗[ℤ] M) : f z = g z := by
  have := tens_mem (f - g) ⊥ (fun a m => by
    rw [AddMonoidHom.sub_apply, h, sub_self]; exact zero_mem _) z
  rw [AddSubgroup.mem_bot, AddMonoidHom.sub_apply, sub_eq_zero] at this
  exact this

theorem crd_ind {X : Type} [AddCommGroup X] (f : A →₀ X) (P : (A →₀ X) → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ v, f v ≠ 0 → P (Finsupp.single v (f v))) : P f := by
  rw [← f.sum_single]
  exact Finset.sum_induction _ P hadd h0 (fun v hv => hs v (Finsupp.mem_support_iff.1 hv))

end H1

section E2
variable {K G Q : Type} [Group K] [Group G] [Group Q] (V : Coeff G)

abbrev Zin (V : Coeff G) := Chains (Word G Unit) ⊗[ℤ] V.M
abbrev Crd (Q : Type) (V : Coeff G) := Word Q Unit →₀ Zin V

def nf (u : Word Q Unit) : Word Q Unit := relabel ((hd u)⁻¹ * ·) id u

theorem hd_nf (u : Word Q Unit) : hd (nf u) = 1 := by
  rw [nf, hd_relabel, inv_mul_cancel]

@[simp] theorem col_nf (u : Word Q Unit) : col (nf u) = col u := col_relabel _ _ _

theorem nf_relabel (a : Q) (u : Word Q Unit) : nf (relabel (a * ·) id u) = nf u := by
  unfold nf
  rw [hd_relabel, relabel_relabel]
  exact relabel_congr (fun x => by group) (fun _ => rfl) u

theorem nf_of_hd (u : Word Q Unit) (h : hd u = 1) : nf u = u := by
  unfold nf
  exact relabel_id' (fun x => by rw [h, inv_one, one_mul]) (fun _ => rfl) u

noncomputable def phiAt (s : Q → G) (x : Basis Q G) : V.M →ₗ[ℤ] Crd Q V :=
  (Finsupp.lsingle (R := ℤ) (nf (front x))).comp ((innerAct V (s (hd (front x)))⁻¹).toIntLinearMap.comp
    (TensorProduct.mk ℤ (Chains (Word G Unit)) V.M (gen (lastB x))))

noncomputable def phi (s : Q → G) (j : ℕ) : Raw Q V →+ Crd Q V :=
  (TensorProduct.lift (Finsupp.lift (V.M →ₗ[ℤ] Crd Q V) ℤ (Basis Q G)
    (fun x => if col x = j then phiAt V s x else 0))).toAddMonoidHom

theorem phi_tmul (s : Q → G) (j : ℕ) (x : Basis Q G) (m : V.M) :
    phi V s j (gen x ⊗ₜ[ℤ] m) = if col x = j then Finsupp.single (nf (front x))
      (innerAct V (s (hd (front x)))⁻¹ (gen (lastB x) ⊗ₜ[ℤ] m)) else 0 := by
  unfold phi gen
  rw [LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul, Finsupp.lift_apply,
    Finsupp.sum_single_index (by simp), one_smul]
  split_ifs
  · rfl
  · rfl

noncomputable def Bx (Q : Type) [Group Q] : Crd Q V →+ Raw Q V :=
  Finsupp.liftAddHom (fun v => box V v)

theorem Bx_single (v : Word Q Unit) (y : Zin V) : Bx V Q (Finsupp.single v y) = box V v y :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem Bx_mem (S : AddSubgroup (Raw Q V)) (f : Crd Q V) (h : ∀ v, box V v (f v) ∈ S) :
    Bx V Q f ∈ S := by
  rw [Bx, Finsupp.liftAddHom_apply]
  exact AddSubgroup.sum_mem _ (fun v _ => h v)

noncomputable def projq (G : Type) (q : ℕ) : Chains (Word G Unit) →+ Chains (Word G Unit) :=
  lin fun b => if col b = q then gen b else 0

noncomputable def Pq (q : ℕ) : Zin V →+ Zin V := extendT V (projq G q)
noncomputable def Pc (Q : Type) (q : ℕ) : Crd Q V →+ Crd Q V := Finsupp.mapRange.addMonoidHom (Pq V q)
noncomputable def Dc (Q : Type) : Crd Q V →+ Crd Q V :=
  Finsupp.mapRange.addMonoidHom (extendT V (barD G))

@[simp] theorem Pc_apply (q : ℕ) (f : Crd Q V) (v : Word Q Unit) : Pc V Q q f v = Pq V q (f v) := rfl
@[simp] theorem Dc_apply (f : Crd Q V) (v : Word Q Unit) : Dc V Q f v = extendT V (barD G) (f v) := rfl


theorem projq_gen (q : ℕ) (b : Word G Unit) : projq G q (gen b) = if col b = q then gen b else 0 :=
  lin_gen _ _

theorem Pq_tmul (q : ℕ) (b : Word G Unit) (m : V.M) :
    Pq V q (gen b ⊗ₜ[ℤ] m) = if col b = q then gen b ⊗ₜ[ℤ] m else 0 := by
  rw [Pq, extendT_tmul, projq_gen]; split_ifs <;> simp

theorem projq_span (q : ℕ) (P : Word G Unit → Prop) (c : Chains (Word G Unit)) (hc : c ∈ spanZ P) :
    ((∀ y, P y → col y = q) → projq G q c = c) ∧ ((∀ y, P y → col y ≠ q) → projq G q c = 0) := by
  constructor
  · intro h
    have := map_spanZ_le (projq G q - AddMonoidHom.id _) P ⊥ (fun y hy => by
      rw [AddMonoidHom.sub_apply, projq_gen, if_pos (h y hy)]; simp) c hc
    rw [AddSubgroup.mem_bot, AddMonoidHom.sub_apply, sub_eq_zero] at this; exact this
  · intro h
    have := map_spanZ_le (projq G q) P ⊥ (fun y hy => by
      rw [projq_gen, if_neg (h y hy)]; exact zero_mem _) c hc
    rwa [AddSubgroup.mem_bot] at this

theorem Pq_deg (ι : K →* G) (q : ℕ) (y : Zin V) : Pq V q y ∈ (innerPres V ι).deg q :=
  tens_mem (Pq V q) _ (fun b m => by
    rw [Pq_tmul]; split_ifs with h
    · exact AddSubgroup.subset_closure ⟨b, m, h, rfl⟩
    · exact zero_mem _) y

theorem Pq_of_deg (ι : K →* G) (q : ℕ) (y : Zin V) (hy : y ∈ (innerPres V ι).deg q) :
    Pq V q y = y := by
  have : (innerPres V ι).deg q ≤ (Pq V q - AddMonoidHom.id (Zin V)).ker := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨b, m, hb, rfl⟩
    show (Pq V q - AddMonoidHom.id (Zin V)) (gen b ⊗ₜ[ℤ] m) = 0
    rw [AddMonoidHom.sub_apply, Pq_tmul, if_pos hb]; simp
  have h := this hy
  rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, sub_eq_zero] at h; exact h

theorem Pq_innerAct (q : ℕ) (g : G) (y : Zin V) :
    Pq V q (innerAct V g y) = innerAct V g (Pq V q y) :=
  tens_ext ((Pq V q).comp (innerAct V g)) ((innerAct V g).comp (Pq V q)) (fun b m => by
    simp only [AddMonoidHom.comp_apply, innerAct_tmul, send_gen, Pq_tmul, col_relabel]
    split_ifs <;> simp [innerAct_tmul, send_gen]) y

theorem Pq_rel (ι : K →* G) (q : ℕ) (y : Zin V) (hy : y ∈ (innerPres V ι).rel) :
    Pq V q y ∈ (innerPres V ι).rel := by
  have : (innerPres V ι).rel ≤ ((innerPres V ι).rel).comap (Pq V q) := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k, x, m, rfl⟩
    show Pq V q (innerAct V (ι k) (x ⊗ₜ[ℤ] m) - x ⊗ₜ[ℤ] m) ∈ (innerPres V ι).rel
    rw [map_sub, Pq_innerAct]
    exact innerAct_K V ι k _
  exact this hy

theorem d_rel (ι : K →* G) (y : Zin V) (hy : y ∈ (innerPres V ι).rel) :
    extendT V (barD G) y ∈ (innerPres V ι).rel := by
  have : (innerPres V ι).rel ≤ ((innerPres V ι).rel).comap (extendT V (barD G)) := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k, x, m, rfl⟩
    show extendT V (barD G) (innerAct V (ι k) (x ⊗ₜ[ℤ] m) - x ⊗ₜ[ℤ] m) ∈ (innerPres V ι).rel
    rw [map_sub]
    have := innerAct_d V ι (ι k) (x ⊗ₜ[ℤ] m)
    change extendT V (barD G) (innerAct V (ι k) (x ⊗ₜ[ℤ] m)) =
      innerAct V (ι k) (extendT V (barD G) (x ⊗ₜ[ℤ] m)) at this
    rw [this]
    exact innerAct_K V ι k _
  exact this hy

theorem projq_barD (q : ℕ) (b : Word G Unit) :
    projq G q (barD G (gen b)) = barD G (projq G (q+1) (gen b)) := by
  have hb := total0_deg (A := G) (B := Unit) b
  rw [projq_gen]
  split_ifs with h
  · exact (projq_span q _ _ hb).1 (fun y hy => by omega)
  · rw [map_zero]; exact (projq_span q _ _ hb).2 (fun y hy => by omega)

theorem Pq_d (q : ℕ) (y : Zin V) :
    Pq V q (extendT V (barD G) y) = extendT V (barD G) (Pq V (q+1) y) := by
  simp only [Pq, extendT_comp]
  exact extendT_congr V _ _ (fun c => by
    simp only [AddMonoidHom.comp_apply]
    exact eq_on_gen ((projq G q).comp (barD G)) ((barD G).comp (projq G (q+1)))
      (fun b => by simp only [AddMonoidHom.comp_apply]; exact projq_barD q b) c) y

theorem d_deg (ι : K →* G) (q : ℕ) (y : Zin V) (hy : y ∈ (innerPres V ι).deg (q+1)) :
    extendT V (barD G) y ∈ (innerPres V ι).deg q := by
  have : (innerPres V ι).deg (q+1) ≤ ((innerPres V ι).deg q).comap (extendT V (barD G)) := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨b, m, hb, rfl⟩
    show extendT V (barD G) (gen b ⊗ₜ[ℤ] m) ∈ (innerPres V ι).deg q
    rw [extendT_tmul]
    exact map_spanZ_le ((TensorProduct.mk ℤ (Chains (Word G Unit)) V.M).flip m).toAddMonoidHom _
      ((innerPres V ι).deg q)
      (fun y hy => AddSubgroup.subset_closure ⟨y, m, by omega, rfl⟩) _ (total0_deg b)
  exact this hy

theorem bnd_le_cyc (ι : K →* G) (q : ℕ) : (innerPres V ι).bounds q ≤ (innerPres V ι).cycles q := by
  intro y hy
  refine ⟨hy.1, ?_⟩
  obtain ⟨r, hr, b, ⟨w, _, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hy.2
  show extendT V (barD G) (r + extendT V (barD G) w) ∈ (innerPres V ι).rel
  rw [map_add, extendT_comp, extendT_zero' V ((barD G).comp (barD G)) (fun c => barD_barD c), add_zero]
  exact d_rel V ι r hr

theorem relDeg_bnd (ι : K →* G) (q : ℕ) (y : Zin V) (h1 : y ∈ (innerPres V ι).rel)
    (h2 : y ∈ (innerPres V ι).deg q) : y ∈ (innerPres V ι).bounds q :=
  ⟨h2, AddSubgroup.mem_sup_left h1⟩

theorem Pq_bnd (ι : K →* G) (q : ℕ) (y : Zin V)
    (hy : y ∈ (innerPres V ι).rel ⊔ (extendT V (barD G)).range) :
    Pq V q y ∈ (innerPres V ι).bounds q := by
  obtain ⟨r, hr, b, ⟨w, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hy
  refine ⟨Pq_deg V ι q _, ?_⟩
  rw [map_add, Pq_d]
  exact add_mem (AddSubgroup.mem_sup_left (Pq_rel V ι q r hr))
    (AddSubgroup.mem_sup_right ⟨_, Pq_deg V ι (q+1) w, rfl⟩)

theorem innerAct_pi (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (g1 g2 : G) (h : π g1 = π g2) (y : Zin V) :
    innerAct V g1 y - innerAct V g2 y ∈ (innerPres V ι).rel := by
  obtain ⟨k, hk⟩ := (hker (g1 * g2⁻¹)).1 (by rw [map_mul, map_inv, h, mul_inv_cancel])
  have : g1 = ι k * g2 := by rw [hk]; group
  rw [this, innerAct_mul]
  exact innerAct_K V ι k _

/-! Coordinate subgroups. -/
def finR (S : AddSubgroup (Zin V)) : AddSubgroup (Crd Q V) where
  carrier := {f | ∀ v, f v ∈ S}
  zero_mem' := fun v => zero_mem _
  add_mem' := fun ha hb v => add_mem (ha v) (hb v)
  neg_mem' := fun ha v => neg_mem (ha v)

def fNC (Q : Type) [Group Q] (V : Coeff G) (j : ℕ) : AddSubgroup (Crd Q V) where
  carrier := {f | ∀ v, (hd v = 1 ∧ col v = j) ∨ f v = 0}
  zero_mem' := fun v => Or.inr rfl
  add_mem' := fun {a b} ha hb v => by
    rcases ha v with h | h
    · exact Or.inl h
    · rcases hb v with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp [h, h'])
  neg_mem' := fun {a} ha v => by
    rcases ha v with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])

def fC (Q : Type) (V : Coeff G) (j : ℕ) : AddSubgroup (Crd Q V) where
  carrier := {f | ∀ v, col v = j ∨ f v = 0}
  zero_mem' := fun v => Or.inr rfl
  add_mem' := fun {a b} ha hb v => by
    rcases ha v with h | h
    · exact Or.inl h
    · rcases hb v with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp [h, h'])
  neg_mem' := fun {a} ha v => by
    rcases ha v with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])

theorem fNC_le_fC (j : ℕ) : fNC Q V j ≤ fC Q V j := fun f hf v => by
  rcases hf v with h | h
  · exact Or.inl h.2
  · exact Or.inr h

theorem single_mem_finR (S : AddSubgroup (Zin V)) (v : Word Q Unit) (y : Zin V) (hy : y ∈ S) :
    Finsupp.single v y ∈ finR V S := fun w => by
  classical
  rw [Finsupp.single_apply]; split_ifs
  · exact hy
  · exact zero_mem _

theorem Pc_fNC (q j : ℕ) (f : Crd Q V) (hf : f ∈ fNC Q V j) : Pc V Q q f ∈ fNC Q V j := fun v => by
  rcases hf v with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [Pc_apply, h, map_zero])

/-! The raw complex. -/
noncomputable def actT (π : G →* Q) (g : G) : Raw Q V →+ Raw Q V :=
  (TensorProduct.map (act π g).toIntLinearMap (V.rho g).toIntLinearMap).toAddMonoidHom

theorem actT_tmul (π : G →* Q) (g : G) (x : Chains (Basis Q G)) (m : V.M) :
    actT V π g (x ⊗ₜ[ℤ] m) = act π g x ⊗ₜ[ℤ] V.rho g m := rfl

theorem actT_sub (π : G →* Q) (g : G) (z : Raw Q V) : actT V π g z - z ∈ relations V (act π) :=
  tens_mem (actT V π g - AddMonoidHom.id _) _ (fun x m => by
    show actT V π g (gen x ⊗ₜ[ℤ] m) - gen x ⊗ₜ[ℤ] m ∈ relations V (act π)
    exact AddSubgroup.subset_closure ⟨g, gen x, m, rfl⟩) z

theorem box_gen (u : Word Q Unit) (b : Word G Unit) (m : V.M) :
    box V u (gen b ⊗ₜ[ℤ] m) = gen (pairWord b u) ⊗ₜ[ℤ] m := by
  rw [box, extendT_tmul, send_gen]

theorem box_innerAct (π : G →* Q) (g : G) (u : Word Q Unit) (y : Zin V) :
    box V (relabel (π g * ·) id u) (innerAct V g y) = actT V π g (box V u y) :=
  tens_ext ((box V (relabel (π g * ·) id u)).comp (innerAct V g)) ((actT V π g).comp (box V u))
    (fun b m => by
      simp only [AddMonoidHom.comp_apply, innerAct_tmul, send_gen, box_gen, actT_tmul, act_gen,
        translate_eq, relabel_pairWord]) y

theorem phi_box (s : Q → G) (j : ℕ) (u : Word Q Unit) (y : Zin V) :
    phi V s j (box V u y) = if col u = j then
      Finsupp.single (nf u) (innerAct V (s (hd u))⁻¹ y) else 0 := by
  split_ifs with hc
  · exact tens_ext ((phi V s j).comp (box V u))
      ((Finsupp.singleAddHom (nf u)).comp (innerAct V (s (hd u))⁻¹)) (fun b m => by
        simp only [AddMonoidHom.comp_apply, box_gen, phi_tmul, col_pairWord, front_pairWord,
          lastB_pairWord, if_pos hc, Finsupp.singleAddHom_apply]) y
  · exact tens_ext ((phi V s j).comp (box V u)) 0 (fun b m => by
        simp only [AddMonoidHom.comp_apply, box_gen, phi_tmul, col_pairWord, if_neg hc,
          AddMonoidHom.zero_apply]) y

theorem phi_fNC (s : Q → G) (j : ℕ) (z : Raw Q V) : phi V s j z ∈ fNC Q V j :=
  tens_mem (phi V s j) _ (fun x m => by
    classical
    rw [phi_tmul]; split_ifs with h
    · intro v
      rw [Finsupp.single_apply]; split_ifs with hv
      · subst hv; exact Or.inl ⟨hd_nf _, by rw [col_nf, col_front, h]⟩
      · exact Or.inr rfl
    · exact zero_mem _) z


theorem phi_N (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (s : Q → G) (hs : ∀ q, π (s q) = q) (j : ℕ) (z : Raw Q V)
    (hz : z ∈ relations V (act π)) : phi V s j z ∈ finR V (innerPres V ι).rel := by
  have key : ∀ (g : G) (w : Raw Q V), phi V s j (actT V π g w - w) ∈ finR V (innerPres V ι).rel := by
    intro g w
    refine tens_mem ((phi V s j).comp (actT V π g - AddMonoidHom.id _)) _ (fun x m => ?_) w
    show phi V s j (actT V π g (gen x ⊗ₜ[ℤ] m) - gen x ⊗ₜ[ℤ] m) ∈ finR V (innerPres V ι).rel
    rw [actT_tmul, act_gen, map_sub, phi_tmul, phi_tmul, col_translate]
    split_ifs with h
    · rw [translate_eq, front_relabel, lastB_relabel, hd_relabel, nf_relabel, ← Finsupp.single_sub]
      apply single_mem_finR
      have : gen (relabel (g * ·) id (lastB x)) ⊗ₜ[ℤ] V.rho g m =
          innerAct V g (gen (lastB x) ⊗ₜ[ℤ] m) := by rw [innerAct_tmul, send_gen]
      rw [this, ← innerAct_mul]
      exact innerAct_pi V ι π hker _ _ (by rw [map_mul, map_inv, map_inv, hs, hs]; group) _
    · rw [sub_zero]; exact zero_mem _
  have : relations V (act π) ≤ (finR V (innerPres V ι).rel).comap (phi V s j) := by
    rw [relations, AddSubgroup.closure_le]
    rintro _ ⟨g, x, m, rfl⟩
    exact key g (x ⊗ₜ[ℤ] m)
  exact this hz

theorem D_N (π : G →* Q) (z : Raw Q V) (hz : z ∈ relations V (act π)) :
    extendT V (tensorBar Q G) z ∈ relations V (act π) :=
  extendT_relations V (tensorBar Q G) (act π) (act π) (fun g x => tensorBar_act π g x) z hz

noncomputable def Lsub (Q : Type) [Group Q] (V : Coeff G) (n : ℕ) (k : ℤ) : AddSubgroup (Raw Q V) :=
  AddSubgroup.closure {z | ∃ (x : Basis Q G) (m : V.M), degree x = n ∧ (col x : ℤ) ≤ k ∧
    z = gen x ⊗ₜ[ℤ] m}

theorem Lsub_mono (n : ℕ) (k l : ℤ) (h : k ≤ l) : Lsub Q V n k ≤ Lsub Q V n l :=
  AddSubgroup.closure_mono (fun _ ⟨x, m, h1, h2, h3⟩ => ⟨x, m, h1, by omega, h3⟩)

theorem Lsub_neg (n : ℕ) (k : ℤ) (h : k < 0) : Lsub Q V n k = ⊥ := by
  rw [Lsub, eq_bot_iff, AddSubgroup.closure_le]
  rintro _ ⟨x, m, _, hc, rfl⟩
  omega

theorem phi_L (s : Q → G) (j n : ℕ) (k : ℤ) (hk : k < j) (z : Raw Q V) (hz : z ∈ Lsub Q V n k) :
    phi V s j z = 0 := by
  have : Lsub Q V n k ≤ (phi V s j).ker := by
    rw [Lsub, AddSubgroup.closure_le]
    rintro _ ⟨x, m, _, hc, rfl⟩
    show phi V s j (gen x ⊗ₜ[ℤ] m) = 0
    rw [phi_tmul, if_neg (by omega)]
  exact this hz

theorem D_gen (x : Basis Q G) (m : V.M) :
    extendT V (tensorBar Q G) (gen x ⊗ₜ[ℤ] m) =
      send (pairWord (lastB x)) (barD Q (gen (front x))) ⊗ₜ[ℤ] m +
      (-1 : ℤ) ^ col x • box V (front x) (extendT V (barD G) (gen (lastB x) ⊗ₜ[ℤ] m)) := by
  rw [extendT_tmul, tensorBar_gen, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', box,
    extendT_tmul, extendT_tmul]

theorem phi_pairWord (s : Q → G) (j : ℕ) (P : Word Q Unit → Prop) (hP : ∀ y, P y → col y ≠ j)
    (b : Word G Unit) (m : V.M) (c : Chains (Word Q Unit)) (hc : c ∈ spanZ P) :
    phi V s j (send (pairWord b) c ⊗ₜ[ℤ] m) = 0 := by
  have := map_spanZ_le ((phi V s j).comp
    (((TensorProduct.mk ℤ (Chains (Basis Q G)) V.M).flip m).toAddMonoidHom.comp (send (pairWord b))))
    P ⊥ (fun y hy => by
      show phi V s j (send (pairWord b) (gen y) ⊗ₜ[ℤ] m) ∈ ⊥
      rw [send_gen, phi_tmul, col_pairWord, if_neg (hP y hy)]; exact zero_mem _) c hc
  exact (AddSubgroup.mem_bot).1 this

theorem phi_D_L (s : Q → G) (j n : ℕ) (z : Raw Q V) (hz : z ∈ Lsub Q V n j) :
    phi V s j (extendT V (tensorBar Q G) z) = (-1 : ℤ) ^ j • Dc V Q (phi V s j z) := by
  have : Lsub Q V n j ≤ ((phi V s j).comp (extendT V (tensorBar Q G)) -
      (-1 : ℤ) ^ j • (Dc V Q).comp (phi V s j)).ker := by
    rw [Lsub, AddSubgroup.closure_le]
    rintro _ ⟨x, m, _, hc, rfl⟩
    show phi V s j (extendT V (tensorBar Q G) (gen x ⊗ₜ[ℤ] m)) -
      (-1 : ℤ) ^ j • Dc V Q (phi V s j (gen x ⊗ₜ[ℤ] m)) = 0
    rw [D_gen, map_add, map_zsmul, phi_pairWord V s j _ (fun y hy => by
      rw [col_front] at hy; omega) _ _ _ (show barD Q (gen (front x)) ∈
        spanZ (fun y : Word Q Unit => col y + 1 = col (front x)) from total0_deg (front x)),
      zero_add, phi_box, phi_tmul,
      col_front]
    split_ifs with h
    · rw [Dc, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, hd_front, h]
      have := innerAct_d V (MonoidHom.id G) (s (hd x))⁻¹ (gen (lastB x) ⊗ₜ[ℤ] m)
      change extendT V (barD G) (innerAct V (s (hd x))⁻¹ (gen (lastB x) ⊗ₜ[ℤ] m)) =
        innerAct V (s (hd x))⁻¹ (extendT V (barD G) (gen (lastB x) ⊗ₜ[ℤ] m)) at this
      rw [this, sub_self]
    · simp
  have h := this hz
  rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, sub_eq_zero] at h
  exact h

theorem Pc_single (q : ℕ) (v : Word Q Unit) (y : Zin V) :
    Pc V Q q (Finsupp.single v y) = Finsupp.single v (Pq V q y) := by
  rw [Pc, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]

theorem Dc_single (v : Word Q Unit) (y : Zin V) :
    Dc V Q (Finsupp.single v y) = Finsupp.single v (extendT V (barD G) y) := by
  rw [Dc, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]

theorem Bx_rel (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (f : Crd Q V)
    (hf : f ∈ finR V (innerPres V ι).rel) : Bx V Q f ∈ relations V (act π) :=
  Bx_mem V _ f (fun v => box_rel V ι π hker v (f v) (hf v))

theorem struct (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (s : Q → G) (hs : ∀ q, π (s q) = q) (j q : ℕ) (x : Raw Q V)
    (hx : x ∈ relations V (act π) ⊔ Lsub Q V (j+q) j) :
    x - Bx V Q (Pc V Q q (phi V s j x)) ∈ relations V (act π) ⊔ Lsub Q V (j+q) ((j : ℤ) - 1) := by
  have : relations V (act π) ⊔ Lsub Q V (j+q) j ≤
      (relations V (act π) ⊔ Lsub Q V (j+q) ((j : ℤ) - 1)).comap
        (AddMonoidHom.id _ - (Bx V Q).comp ((Pc V Q q).comp (phi V s j))) := by
    refine sup_le ?_ ?_
    · intro r hr
      show r - Bx V Q (Pc V Q q (phi V s j r)) ∈
        relations V (act π) ⊔ Lsub Q V (j+q) ((j : ℤ) - 1)
      exact AddSubgroup.mem_sup_left (sub_mem hr (Bx_rel V ι π hker _ (fun v =>
        Pq_rel V ι q _ (phi_N V ι π hker s hs j r hr v))))
    · rw [Lsub, AddSubgroup.closure_le]
      rintro _ ⟨x, m, hd', hc, rfl⟩
      show gen x ⊗ₜ[ℤ] m - Bx V Q (Pc V Q q (phi V s j (gen x ⊗ₜ[ℤ] m))) ∈
        relations V (act π) ⊔ Lsub Q V (j+q) ((j : ℤ) - 1)
      rw [phi_tmul]
      split_ifs with h
      · rw [Pc_single, Bx_single]
        have hq : col (lastB x) = q := by simp at hd'; omega
        rw [Pq_innerAct, Pq_tmul, if_pos hq]
        have hnf : nf (front x) = relabel (π (s (hd (front x)))⁻¹ * ·) id (front x) := by
          unfold nf; rw [map_inv, hs]
        rw [hnf, box_innerAct, box_gen, pairWord_front]
        refine AddSubgroup.mem_sup_left ?_
        have := actT_sub V π (s (hd (front x)))⁻¹ (gen x ⊗ₜ[ℤ] m)
        rw [← neg_sub]; exact neg_mem this
      · rw [map_zero, map_zero, sub_zero]
        exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨x, m, hd', by omega, rfl⟩)
  exact this hx

theorem box_Lsub (ι : K →* G) (v : Word Q Unit) (j q' : ℕ) (hv : col v = j) (y : Zin V)
    (hy : y ∈ (innerPres V ι).deg q') : box V v y ∈ Lsub Q V (j + q') j := by
  have := box_filt V ι v q' y hy
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨x, m, h1, h2, h3⟩
  exact ⟨x, m, by rw [h1, hv], by omega, h3⟩

theorem Bx_L (ι : K →* G) (j q' : ℕ) (f : Crd Q V) (h1 : f ∈ finR V ((innerPres V ι).deg q'))
    (h2 : f ∈ fC Q V j) : Bx V Q f ∈ Lsub Q V (j + q') j :=
  Bx_mem V _ f (fun v => by
    rcases h2 v with h | h
    · exact box_Lsub V ι v j q' h _ (h1 v)
    · rw [h, map_zero]; exact zero_mem _)

theorem prd_L (ι : K →* G) (v : Word Q Unit) (j q' : ℕ) (hv : col v = j) (y : Zin V)
    (hy : y ∈ (innerPres V ι).deg q') :
    prd V (barD Q (gen v)) y ∈ Lsub Q V (j + q' - 1) ((j : ℤ) - 1) := by
  have : (innerPres V ι).deg q' ≤ (Lsub Q V (j + q' - 1) ((j : ℤ) - 1)).comap
      (prd V (barD Q (gen v))) := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨b, m, hb, rfl⟩
    show prd V (barD Q (gen v)) (gen b ⊗ₜ[ℤ] m) ∈ Lsub Q V (j + q' - 1) ((j : ℤ) - 1)
    rw [prd, extendT_tmul, lin_gen]
    exact map_spanZ_le (((TensorProduct.mk ℤ (Chains (Basis Q G)) V.M).flip m).toAddMonoidHom.comp
      (send (pairWord b))) _ (Lsub Q V (j + q' - 1) ((j : ℤ) - 1)) (fun w hw => by
        show send (pairWord b) (gen w) ⊗ₜ[ℤ] m ∈ _
        rw [send_gen]
        exact AddSubgroup.subset_closure ⟨_, m, by simp [col_pairWord, lastB_pairWord]; omega,
          by simp [col_pairWord]; omega, rfl⟩) _ (total0_deg v)
  exact this hy

theorem D_Bx (ι : K →* G) (j q' : ℕ) (f : Crd Q V) (h1 : f ∈ finR V ((innerPres V ι).deg q'))
    (h2 : f ∈ fC Q V j) :
    extendT V (tensorBar Q G) (Bx V Q f) - (-1 : ℤ) ^ j • Bx V Q (Dc V Q f) ∈
      Lsub Q V (j + q' - 1) ((j : ℤ) - 1) := by
  refine crd_ind f (fun g => extendT V (tensorBar Q G) (Bx V Q g) - (-1 : ℤ) ^ j • Bx V Q (Dc V Q g) ∈
      Lsub Q V (j + q' - 1) ((j : ℤ) - 1)) (by simp) (fun a b ha hb => ?_) (fun v hv => ?_)
  · have : extendT V (tensorBar Q G) (Bx V Q (a + b)) - (-1 : ℤ) ^ j • Bx V Q (Dc V Q (a + b)) =
        (extendT V (tensorBar Q G) (Bx V Q a) - (-1 : ℤ) ^ j • Bx V Q (Dc V Q a)) +
        (extendT V (tensorBar Q G) (Bx V Q b) - (-1 : ℤ) ^ j • Bx V Q (Dc V Q b)) := by
      simp only [map_add, smul_add]; abel
    show _ ∈ _
    rw [this]; exact add_mem ha hb
  · have hc : col v = j := (h2 v).resolve_right hv
    show _ ∈ _
    rw [Dc_single, Bx_single, Bx_single, diff_box, hc, add_sub_cancel_right]
    exact prd_L V ι v j q' hc _ (h1 v)


/-! The outer side. -/
theorem prd_add (c1 c2 : Chains (Word Q Unit)) (y : Zin V) :
    prd V (c1 + c2) y = prd V c1 y + prd V c2 y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
    simp only [prd, extendT_tmul]; rw [← TensorProduct.add_tmul]; congr 1
    exact eq_on_gen (lin fun b => send (pairWord b) (c1 + c2))
      (lin (fun b => send (pairWord b) c1) + lin (fun b => send (pairWord b) c2))
      (fun b => by simp only [lin_gen, map_add, AddMonoidHom.add_apply]) x
  | add a b ha hb => simp only [map_add, ha, hb]; abel

theorem prd_zero (y : Zin V) : prd V (0 : Chains (Word Q Unit)) y = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
    simp only [prd, extendT_tmul]
    rw [show (lin fun b => send (pairWord b) (0 : Chains (Word Q Unit))) x = 0 from
      eq_on_gen (lin fun b => send (pairWord b) (0 : Chains (Word Q Unit))) 0
        (fun b => by simp only [lin_gen, map_zero, AddMonoidHom.zero_apply]) x,
      TensorProduct.zero_tmul]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

theorem prd_neg (c : Chains (Word Q Unit)) (y : Zin V) : prd V (-c) y = -prd V c y := by
  have h := prd_add V c (-c) y
  rw [add_neg_cancel, prd_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem prd_gen (u : Word Q Unit) (y : Zin V) : prd V (gen u) y = box V u y := by
  unfold prd box
  exact extendT_congr V _ _ (fun x => eq_on_gen _ _ (fun b => by
    rw [lin_gen, send_gen, send_gen]) x) y

section O
variable (ι : K →* G) (π : G →* Q) (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
  (s : Q → G) (hs : ∀ q, π (s q) = q)

open Classical in
noncomputable def toCyc (q : ℕ) (z : Zin V) : (innerPres V ι).cycles q :=
  if h : z ∈ (innerPres V ι).cycles q then ⟨z, h⟩ else 0

theorem toCyc_pos (q : ℕ) (z : Zin V) (h : z ∈ (innerPres V ι).cycles q) :
    toCyc V ι q z = ⟨z, h⟩ := dif_pos h

theorem toCyc_zero (q : ℕ) : toCyc V ι q 0 = 0 := by
  rw [toCyc_pos V ι q 0 (zero_mem _)]; rfl

noncomputable def cl (q : ℕ) (y : Zin V) (hy : y ∈ (innerPres V ι).cycles q) :
    (coeffW V ι π hker s hs q).M :=
  (QuotientAddGroup.mk (⟨y, hy⟩ : (innerPres V ι).cycles q) : (innerPres V ι).H q)

theorem cl_bnd (q : ℕ) (y : Zin V) (hy : y ∈ (innerPres V ι).cycles q)
    (h : y ∈ (innerPres V ι).bounds q) : cl V ι π hker s hs q y hy = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 h

noncomputable def cls (q : ℕ) (f : Crd Q V) :
    Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M :=
  Finsupp.liftAddHom (fun v => ((TensorProduct.mk ℤ (Chains (Word Q Unit))
    (coeffW V ι π hker s hs q).M) (gen v)).toAddMonoidHom.comp
    (QuotientAddGroup.mk' (((innerPres V ι).bounds q).comap ((innerPres V ι).cycles q).subtype)))
    (Finsupp.mapRange (toCyc V ι q) (toCyc_zero V ι q) f)

theorem cls_add (q : ℕ) (f g : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (hg : g ∈ finR V ((innerPres V ι).cycles q)) :
    cls V ι π hker s hs q (f + g) = cls V ι π hker s hs q f + cls V ι π hker s hs q g := by
  unfold cls
  rw [← map_add]
  congr 1
  ext v
  simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
  rw [toCyc_pos V ι q _ (hf v), toCyc_pos V ι q _ (hg v), toCyc_pos V ι q _ (add_mem (hf v) (hg v))]
  rfl

theorem cls_zero (q : ℕ) : cls V ι π hker s hs q 0 = 0 := by
  simp [cls]

theorem cls_neg (q : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q)) :
    cls V ι π hker s hs q (-f) = -cls V ι π hker s hs q f := by
  have h := cls_add V ι π hker s hs q f (-f) hf (neg_mem hf)
  rw [add_neg_cancel, cls_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem cls_sub (q : ℕ) (f g : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (hg : g ∈ finR V ((innerPres V ι).cycles q)) :
    cls V ι π hker s hs q (f - g) = cls V ι π hker s hs q f - cls V ι π hker s hs q g := by
  rw [sub_eq_add_neg, cls_add V ι π hker s hs q f (-g) hf (neg_mem hg), cls_neg V ι π hker s hs q g hg,
    sub_eq_add_neg]

theorem cls_single (q : ℕ) (v : Word Q Unit) (z : Zin V) (hz : z ∈ (innerPres V ι).cycles q) :
    cls V ι π hker s hs q (Finsupp.single v z) =
      gen v ⊗ₜ[ℤ] cl V ι π hker s hs q z hz := by
  unfold cls
  rw [Finsupp.mapRange_single, Finsupp.liftAddHom_apply_single, toCyc_pos V ι q z hz]
  rfl

theorem cls_mem (q : ℕ) (S : AddSubgroup (Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M))
    (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (h : ∀ v, f v ≠ 0 → cls V ι π hker s hs q (Finsupp.single v (f v)) ∈ S) :
    cls V ι π hker s hs q f ∈ S := by
  have := crd_ind f (fun g => g ∈ finR V ((innerPres V ι).cycles q) ∧ cls V ι π hker s hs q g ∈ S)
    ⟨zero_mem _, by rw [cls_zero]; exact zero_mem _⟩
    (fun a b ha hb => ⟨add_mem ha.1 hb.1, by
      rw [cls_add V ι π hker s hs q a b ha.1 hb.1]; exact add_mem ha.2 hb.2⟩)
    (fun v hv => ⟨single_mem_finR V _ v _ (hf v), h v hv⟩)
  exact this.2

theorem cls_bnd (q : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).bounds q)) :
    cls V ι π hker s hs q f = 0 := by
  have := cls_mem V ι π hker s hs q ⊥ f (fun v => bnd_le_cyc V ι q (hf v)) (fun v _ => by
    rw [cls_single V ι π hker s hs q v (f v) (bnd_le_cyc V ι q (hf v)),
      cl_bnd V ι π hker s hs q _ _ (hf v), TensorProduct.tmul_zero]
    exact zero_mem _)
  exact (AddSubgroup.mem_bot).1 this

theorem cls_deg (q j : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (hc : f ∈ fC Q V j) : cls V ι π hker s hs q f ∈ (outerPres (coeffW V ι π hker s hs q)).deg j :=
  cls_mem V ι π hker s hs q _ f hf (fun v hv => by
    rw [cls_single V ι π hker s hs q v (f v) (hf v)]
    exact AddSubgroup.subset_closure ⟨v, _, (hc v).resolve_right hv, rfl⟩)

theorem rhoW_mk (q : ℕ) (a : Q) (g : G) (hg : π g = a) (y : Zin V)
    (hy : y ∈ (innerPres V ι).cycles q) :
    (coeffW V ι π hker s hs q).rho a (cl V ι π hker s hs q y hy) =
      cl V ι π hker s hs q (innerAct V g y) (innerAct_cycles V ι π hker g q y hy) := by
  show hMap V ι π hker (s a) q (QuotientAddGroup.mk ⟨y, hy⟩) = QuotientAddGroup.mk _
  rw [hMap_mk, QuotientAddGroup.eq]
  show -(innerAct V (s a) y) + innerAct V g y ∈ (innerPres V ι).bounds q
  have h1 := innerAct_cycles V ι π hker (s a) q y hy
  have h2 := innerAct_cycles V ι π hker g q y hy
  have h1' : innerAct V (s a) y ∈ (innerPres V ι).deg q := h1.1
  have h2' : innerAct V g y ∈ (innerPres V ι).deg q := h2.1
  refine (AddSubgroup.mem_inf.2 ⟨add_mem (neg_mem h1') h2', AddSubgroup.mem_sup_left ?_⟩ :
    _ ∈ (innerPres V ι).deg q ⊓ ((innerPres V ι).rel ⊔
      ((innerPres V ι).deg (q+1)).map (innerPres V ι).d))
  rw [neg_add_eq_sub, ← neg_sub]
  exact neg_mem (innerAct_pi V ι π hker _ _ (by rw [hs, hg]) y)

theorem nf_rel_O (q : ℕ) (u : Word Q Unit) (y : Zin V) (hy : y ∈ (innerPres V ι).cycles q) :
    gen u ⊗ₜ[ℤ] cl V ι π hker s hs q y hy -
      cls V ι π hker s hs q (Finsupp.single (nf u) (innerAct V (s (hd u))⁻¹ y)) ∈
      (outerPres (coeffW V ι π hker s hs q)).rel := by
  rw [cls_single V ι π hker s hs q _ _ (innerAct_cycles V ι π hker _ q y hy)]
  have h := rhoW_mk V ι π hker s hs q (hd u)⁻¹ (s (hd u))⁻¹ (by rw [map_inv, hs]) y hy
  rw [← h, ← neg_sub]
  refine neg_mem (AddSubgroup.subset_closure ⟨(hd u)⁻¹, gen u, cl V ι π hker s hs q y hy, ?_⟩)
  rw [balance, send_gen]
  rfl


theorem cl_add (q : ℕ) (y1 y2 : Zin V) (h1 : y1 ∈ (innerPres V ι).cycles q)
    (h2 : y2 ∈ (innerPres V ι).cycles q) (h : y1 + y2 ∈ (innerPres V ι).cycles q) :
    cl V ι π hker s hs q (y1 + y2) h = cl V ι π hker s hs q y1 h1 + cl V ι π hker s hs q y2 h2 := by
  unfold cl
  exact QuotientAddGroup.mk_add _ (⟨y1, h1⟩ : (innerPres V ι).cycles q)
    (⟨y2, h2⟩ : (innerPres V ι).cycles q)

theorem cl_congr (q : ℕ) (y1 y2 : Zin V) (h1 : y1 ∈ (innerPres V ι).cycles q)
    (h2 : y2 ∈ (innerPres V ι).cycles q) (h : y1 = y2) :
    cl V ι π hker s hs q y1 h1 = cl V ι π hker s hs q y2 h2 := by
  subst h; rfl

theorem cl_zero (q : ℕ) (h : (0 : Zin V) ∈ (innerPres V ι).cycles q) :
    cl V ι π hker s hs q 0 h = 0 := cl_bnd V ι π hker s hs q 0 h (zero_mem _)

noncomputable def nfO (q : ℕ) : Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M →+
    Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M :=
  TensorProduct.liftAddHom (lin (fun u => ((TensorProduct.mk ℤ (Chains (Word Q Unit))
      (coeffW V ι π hker s hs q).M (gen (nf u))).toAddMonoidHom.comp
      ((coeffW V ι π hker s hs q).rho (hd u)⁻¹))))
    (fun r m n => by rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply])

theorem nfO_tmul (q : ℕ) (u : Word Q Unit) (w : (coeffW V ι π hker s hs q).M) :
    nfO V ι π hker s hs q (gen u ⊗ₜ[ℤ] w) =
      gen (nf u) ⊗ₜ[ℤ] (coeffW V ι π hker s hs q).rho (hd u)⁻¹ w := by
  unfold nfO
  rw [TensorProduct.liftAddHom_tmul, lin_gen]
  rfl

theorem nfO_rel (q : ℕ) (z : Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M)
    (hz : z ∈ (outerPres (coeffW V ι π hker s hs q)).rel) : nfO V ι π hker s hs q z = 0 := by
  have key : ∀ (a : Q) (z : Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M),
      nfO V ι π hker s hs q ((TensorProduct.map (send (relabel (a * ·) id)).toIntLinearMap
        ((coeffW V ι π hker s hs q).rho a).toIntLinearMap).toAddMonoidHom z - z) = 0 := by
    intro a z
    have := tens_ext ((nfO V ι π hker s hs q).comp ((TensorProduct.map
        (send (relabel (a * ·) id)).toIntLinearMap
        ((coeffW V ι π hker s hs q).rho a).toIntLinearMap).toAddMonoidHom - AddMonoidHom.id _)) 0
      (fun u w => by
        show nfO V ι π hker s hs q (send (relabel (a * ·) id) (gen u) ⊗ₜ[ℤ]
          (coeffW V ι π hker s hs q).rho a w - gen u ⊗ₜ[ℤ] w) = 0
        rw [send_gen, map_sub, nfO_tmul, nfO_tmul, nf_relabel, hd_relabel,
          ← (coeffW V ι π hker s hs q).mul]
        rw [show (a * hd u)⁻¹ * a = (hd u)⁻¹ by group, sub_self]) z
    exact this
  have : (outerPres (coeffW V ι π hker s hs q)).rel ≤ (nfO V ι π hker s hs q).ker := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, x, w, rfl⟩
    exact key a (x ⊗ₜ[ℤ] w)
  exact this hz

theorem nfO_cls (q : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (hn : ∀ v, hd v = 1 ∨ f v = 0) :
    nfO V ι π hker s hs q (cls V ι π hker s hs q f) = cls V ι π hker s hs q f := by
  have := crd_ind f (fun g => g ∈ finR V ((innerPres V ι).cycles q) ∧
      nfO V ι π hker s hs q (cls V ι π hker s hs q g) = cls V ι π hker s hs q g)
    ⟨zero_mem _, by rw [cls_zero, map_zero]⟩
    (fun a b ha hb => ⟨add_mem ha.1 hb.1, by
      rw [cls_add V ι π hker s hs q a b ha.1 hb.1, map_add, ha.2, hb.2]⟩)
    (fun v hv => ⟨single_mem_finR V _ v _ (hf v), by
      have h1 : hd v = 1 := (hn v).resolve_right hv
      rw [cls_single V ι π hker s hs q v (f v) (hf v), nfO_tmul, nf_of_hd v h1, h1, inv_one,
        (coeffW V ι π hker s hs q).one]⟩)
  exact this.2

open Classical in
noncomputable def coordO (q : ℕ) (v : Word Q Unit) :
    Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M →+ (coeffW V ι π hker s hs q).M :=
  TensorProduct.liftAddHom (lin (fun u => if u = v then AddMonoidHom.id _ else 0))
    (fun r m n => by rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply])

theorem coordO_cls (q : ℕ) (v : Word Q Unit) (f : Crd Q V)
    (hf : f ∈ finR V ((innerPres V ι).cycles q)) :
    coordO V ι π hker s hs q v (cls V ι π hker s hs q f) = cl V ι π hker s hs q (f v) (hf v) := by
  classical
  have := crd_ind f (fun g => g ∈ finR V ((innerPres V ι).cycles q) ∧ ∀ hg,
      coordO V ι π hker s hs q v (cls V ι π hker s hs q g) = cl V ι π hker s hs q (g v) hg)
    ⟨zero_mem _, fun hg => by rw [cls_zero, map_zero]; exact (cl_zero V ι π hker s hs q _).symm⟩
    (fun a b ha hb => ⟨add_mem ha.1 hb.1, fun hg => by
      rw [cls_add V ι π hker s hs q a b ha.1 hb.1, map_add, ha.2 (ha.1 v), hb.2 (hb.1 v)]
      exact (cl_add V ι π hker s hs q _ _ (ha.1 v) (hb.1 v) hg).symm⟩)
    (fun u hu => ⟨single_mem_finR V _ u _ (hf u), fun hg => by
      rw [cls_single V ι π hker s hs q u (f u) (hf u)]
      unfold coordO
      rw [TensorProduct.liftAddHom_tmul, lin_gen]
      by_cases h : u = v
      · subst h
        rw [if_pos rfl]
        exact cl_congr V ι π hker s hs q _ _ _ _ (by simp)
      · rw [if_neg h]
        exact (cl_zero V ι π hker s hs q (zero_mem _)).symm.trans
          (cl_congr V ι π hker s hs q _ _ _ _ (by simp [Finsupp.single_apply, h]))⟩)
  exact this.2 (hf v)

theorem inj_lemma (q p : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (hn : f ∈ fNC Q V p) (hR : cls V ι π hker s hs q f ∈ (outerPres (coeffW V ι π hker s hs q)).rel) :
    f ∈ finR V ((innerPres V ι).bounds q) := by
  intro v
  have h0 : cls V ι π hker s hs q f = 0 := by
    rw [← nfO_cls V ι π hker s hs q f hf (fun v => by
      rcases hn v with h | h
      · exact Or.inl h.1
      · exact Or.inr h), nfO_rel V ι π hker s hs q _ hR]
  have := coordO_cls V ι π hker s hs q v f hf
  rw [h0, map_zero] at this
  exact (QuotientAddGroup.eq_zero_iff (⟨f v, hf v⟩ : (innerPres V ι).cycles q)).1 this.symm

theorem lift_lemma (q j : ℕ) (e : Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M)
    (he : e ∈ (outerPres (coeffW V ι π hker s hs q)).deg j) :
    ∃ f : Crd Q V, f ∈ finR V ((innerPres V ι).cycles q) ∧ f ∈ fC Q V j ∧
      cls V ι π hker s hs q f = e := by
  classical
  induction he using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, w, hu, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective w
    refine ⟨Finsupp.single u z.1, single_mem_finR V _ u _ z.2, fun v => ?_, ?_⟩
    · rw [Finsupp.single_apply]; split_ifs with h
      · exact Or.inl (h ▸ hu)
      · exact Or.inr rfl
    · rw [cls_single V ι π hker s hs q u z.1 z.2]; rfl
  | zero => exact ⟨0, zero_mem _, zero_mem _, cls_zero V ι π hker s hs q⟩
  | add x y _ _ hx hy =>
    obtain ⟨f1, h1, h1', rfl⟩ := hx
    obtain ⟨f2, h2, h2', rfl⟩ := hy
    exact ⟨f1 + f2, add_mem h1 h2, add_mem h1' h2', cls_add V ι π hker s hs q f1 f2 h1 h2⟩
  | neg x _ hx =>
    obtain ⟨f1, h1, h1', rfl⟩ := hx
    exact ⟨-f1, neg_mem h1, neg_mem h1', cls_neg V ι π hker s hs q f1 h1⟩

theorem prd_lemma (q j : ℕ) (y : Zin V) (hy : y ∈ (innerPres V ι).cycles q)
    (c : Chains (Word Q Unit)) (hc : c ∈ spanZ (fun u : Word Q Unit => col u = j)) :
    phi V s j (prd V c y) ∈ finR V ((innerPres V ι).cycles q) ∧
      c ⊗ₜ[ℤ] cl V ι π hker s hs q y hy - cls V ι π hker s hs q (phi V s j (prd V c y)) ∈
        (outerPres (coeffW V ι π hker s hs q)).rel := by
  unfold spanZ at hc
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [prd_gen, phi_box, if_pos hu]
    exact ⟨single_mem_finR V _ _ _ (innerAct_cycles V ι π hker _ q y hy),
      nf_rel_O V ι π hker s hs q u y hy⟩
  | zero =>
    rw [prd_zero, map_zero, cls_zero, TensorProduct.zero_tmul, sub_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  | add x z _ _ hx hz =>
    rw [prd_add, map_add, cls_add V ι π hker s hs q _ _ hx.1 hz.1, TensorProduct.add_tmul]
    refine ⟨add_mem hx.1 hz.1, ?_⟩
    have := add_mem hx.2 hz.2
    convert this using 1; abel
  | neg x _ hx =>
    rw [prd_neg, map_neg, cls_neg V ι π hker s hs q _ hx.1, TensorProduct.neg_tmul]
    refine ⟨neg_mem hx.1, ?_⟩
    have := neg_mem hx.2
    convert this using 1; abel

theorem dc_core (q j : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (hc : f ∈ fC Q V (j+1)) :
    phi V s j (extendT V (tensorBar Q G) (Bx V Q f)) ∈ finR V ((innerPres V ι).cycles q) ∧
      (outerPres (coeffW V ι π hker s hs q)).d (cls V ι π hker s hs q f) -
        cls V ι π hker s hs q (phi V s j (extendT V (tensorBar Q G) (Bx V Q f))) ∈
        (outerPres (coeffW V ι π hker s hs q)).rel := by
  have := crd_ind f (fun g => g ∈ finR V ((innerPres V ι).cycles q) ∧
      phi V s j (extendT V (tensorBar Q G) (Bx V Q g)) ∈ finR V ((innerPres V ι).cycles q) ∧
      (outerPres (coeffW V ι π hker s hs q)).d (cls V ι π hker s hs q g) -
        cls V ι π hker s hs q (phi V s j (extendT V (tensorBar Q G) (Bx V Q g))) ∈
        (outerPres (coeffW V ι π hker s hs q)).rel)
    ⟨zero_mem _, by simp only [map_zero]; exact zero_mem _, by
      simp only [map_zero, cls_zero, sub_zero]; exact zero_mem _⟩
    (fun a b ha hb => ⟨add_mem ha.1 hb.1, by
      rw [map_add, map_add, map_add]; exact add_mem ha.2.1 hb.2.1, by
      rw [cls_add V ι π hker s hs q a b ha.1 hb.1]
      simp only [map_add]
      rw [cls_add V ι π hker s hs q _ _ ha.2.1 hb.2.1]
      have := add_mem ha.2.2 hb.2.2
      convert this using 1; abel⟩)
    (fun v hv => by
      have hcv : col v = j + 1 := (hc v).resolve_right hv
      have hb : barD Q (gen v) ∈ spanZ (fun u : Word Q Unit => col u = j) :=
        spanZ_mono (fun u hu => by omega) (show barD Q (gen v) ∈
          spanZ (fun y : Word Q Unit => col y + 1 = col v) from total0_deg v)
      have hP := prd_lemma V ι π hker s hs q j (f v) (hf v) _ hb
      have e1 : phi V s j (extendT V (tensorBar Q G) (Bx V Q (Finsupp.single v (f v)))) =
          phi V s j (prd V (barD Q (gen v)) (f v)) := by
        rw [Bx_single, diff_box, map_add, map_zsmul, phi_box, if_neg (by omega), smul_zero,
          add_zero]
      refine ⟨single_mem_finR V _ v _ (hf v), by rw [e1]; exact hP.1, ?_⟩
      rw [e1, cls_single V ι π hker s hs q v (f v) (hf v)]
      exact hP.2)
  exact this.2

theorem phiBx_lemma (q p : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (hc : f ∈ fC Q V p) :
    Pc V Q q (phi V s p (Bx V Q f)) = phi V s p (Bx V Q f) ∧
      phi V s p (Bx V Q f) ∈ finR V ((innerPres V ι).cycles q) ∧
      cls V ι π hker s hs q f - cls V ι π hker s hs q (phi V s p (Bx V Q f)) ∈
        (outerPres (coeffW V ι π hker s hs q)).rel := by
  have := crd_ind f (fun g => g ∈ finR V ((innerPres V ι).cycles q) ∧
      Pc V Q q (phi V s p (Bx V Q g)) = phi V s p (Bx V Q g) ∧
      phi V s p (Bx V Q g) ∈ finR V ((innerPres V ι).cycles q) ∧
      cls V ι π hker s hs q g - cls V ι π hker s hs q (phi V s p (Bx V Q g)) ∈
        (outerPres (coeffW V ι π hker s hs q)).rel)
    ⟨zero_mem _, by simp only [map_zero], by simp only [map_zero]; exact zero_mem _, by
      simp only [map_zero, cls_zero, sub_zero]; exact zero_mem _⟩
    (fun a b ha hb => ⟨add_mem ha.1 hb.1, by simp only [map_add, ha.2.1, hb.2.1], by
      rw [map_add, map_add]; exact add_mem ha.2.2.1 hb.2.2.1, by
      rw [cls_add V ι π hker s hs q a b ha.1 hb.1]
      simp only [map_add]
      rw [cls_add V ι π hker s hs q _ _ ha.2.2.1 hb.2.2.1]
      have := add_mem ha.2.2.2 hb.2.2.2
      convert this using 1; abel⟩)
    (fun v hv => by
      have hcv : col v = p := (hc v).resolve_right hv
      rw [Bx_single, phi_box, if_pos hcv]
      have hy := hf v
      have hdeg : f v ∈ (innerPres V ι).deg q := hy.1
      refine ⟨single_mem_finR V _ v _ hy, ?_, single_mem_finR V _ _ _
        (innerAct_cycles V ι π hker _ q _ hy), ?_⟩
      · rw [Pc_single, Pq_innerAct, Pq_of_deg V ι q _ hdeg]
      · rw [cls_single V ι π hker s hs q v (f v) hy]
        exact nf_rel_O V ι π hker s hs q v (f v) hy)
  exact this.2


theorem cls_eq (q : ℕ) (f g : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q))
    (hg : g ∈ finR V ((innerPres V ι).cycles q)) (h : f - g ∈ finR V ((innerPres V ι).bounds q)) :
    cls V ι π hker s hs q f = cls V ι π hker s hs q g := by
  have e : f = g + (f - g) := by abel
  rw [e, cls_add V ι π hker s hs q g (f - g) hg (sub_mem hf hg), cls_bnd V ι π hker s hs q _ h,
    add_zero]

theorem dO_deg0 (q : ℕ) (e : Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M)
    (he : e ∈ (outerPres (coeffW V ι π hker s hs q)).deg 0) :
    (outerPres (coeffW V ι π hker s hs q)).d e = 0 := by
  have : (outerPres (coeffW V ι π hker s hs q)).deg 0 ≤
      ((outerPres (coeffW V ι π hker s hs q)).d).ker := by
    show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨u, w, hu, rfl⟩
    show extendT (coeffW V ι π hker s hs q) (barD Q) (gen u ⊗ₜ[ℤ] w) = 0
    rw [extendT_tmul]
    have h0 := total0_deg (A := Q) (B := Unit) u
    have h1 : barD Q (gen u) = 0 := by
      have := map_spanZ_le (AddMonoidHom.id _) (fun y : Word Q Unit => col y + 1 = col u) ⊥
        (fun y hy => by omega) _ h0
      exact (AddSubgroup.mem_bot).1 this
    rw [h1, TensorProduct.zero_tmul]
  exact this he

end O

section Fin2
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem transfer (Z1 B1 : AddSubgroup X) (Z2 B2 : AddSubgroup Y) (f : Z1 →+ Y)
    (h1 : ∀ x, f x ∈ Z2) (h2 : ∀ x : Z1, x.1 ∈ B1 ↔ f x ∈ B2)
    (h3 : ∀ y ∈ Z2, ∃ x : Z1, y - f x ∈ B2) :
    Nonempty ((Z1 ⧸ B1.comap Z1.subtype) ≃+ (Z2 ⧸ B2.comap Z2.subtype)) := by
  let g : Z1 →+ Z2 := f.codRestrict Z2 h1
  let φ : Z1 →+ Z2 ⧸ B2.comap Z2.subtype := (QuotientAddGroup.mk' _).comp g
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨x, hx⟩ := h3 y.1 y.2
      refine ⟨x, ?_⟩
      show (QuotientAddGroup.mk (g x) : Z2 ⧸ _) = QuotientAddGroup.mk y
      rw [QuotientAddGroup.eq]
      show -(f x) + y.1 ∈ B2
      rw [neg_add_eq_sub]; exact hx
  have hker : φ.ker = B1.comap Z1.subtype := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_comap]
    show (QuotientAddGroup.mk (g x) : Z2 ⧸ _) = 0 ↔ x.1 ∈ B1
    rw [QuotientAddGroup.eq_zero_iff, h2]
    rfl
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

end Fin2

section Main
variable (ι : K →* G) (π : G →* Q) (s : Q → G)

theorem filtEq (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (n : ℕ) (k : ℤ) :
    (lhsModel V ι π s).filt n k = relations V (act π) ⊔ Lsub Q V n k := by
  show twoStage V ι π s ⊔ _ = _
  rw [← rel_eq V ι π s hker hs]
  rfl

theorem mem_cyc (q : ℕ) (y : Zin V) (h1 : y ∈ (innerPres V ι).deg q)
    (h2 : extendT V (barD G) y ∈ (innerPres V ι).rel) : y ∈ (innerPres V ι).cycles q :=
  (AddSubgroup.mem_inf.2 ⟨h1, h2⟩ : y ∈ (innerPres V ι).deg q ⊓
    (innerPres V ι).rel.comap (innerPres V ι).d)

theorem Pc_id (q : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q)) :
    Pc V Q q f = f := by
  ext v
  rw [Pc_apply]
  exact Pq_of_deg V ι q _ (hf v).1

theorem phi_L_deg (p q : ℕ) (z : Raw Q V) (hz : z ∈ Lsub Q V (p+q) p) :
    phi V s p z ∈ finR V ((innerPres V ι).deg q) := by
  have : Lsub Q V (p+q) p ≤ (finR V ((innerPres V ι).deg q)).comap (phi V s p) := by
    rw [Lsub, AddSubgroup.closure_le]
    rintro _ ⟨x, m, hd', hc, rfl⟩
    show phi V s p (gen x ⊗ₜ[ℤ] m) ∈ finR V ((innerPres V ι).deg q)
    rw [phi_tmul]
    split_ifs with h
    · apply single_mem_finR
      apply innerAct_deg V ι _ q
      exact AddSubgroup.subset_closure ⟨_, m, by simp at hd'; omega, rfl⟩
    · exact zero_mem _
  exact this hz

theorem neg_one_pow_smul_smul {Z : Type} [AddCommGroup Z] (p : ℕ) (z : Z) :
    (-1 : ℤ) ^ p • (-1 : ℤ) ^ p • z = z := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem o1 (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ) (x : Raw Q V) (h1 : x ∈ relations V (act π) ⊔ Lsub Q V (p+q) p)
    (h2 : extendT V (tensorBar Q G) x ∈ relations V (act π) ⊔ Lsub Q V (p+q-1) ((p : ℤ) - 1)) :
    Pc V Q q (phi V s p x) ∈ finR V ((innerPres V ι).cycles q) := by
  obtain ⟨r, hr, ℓ, hℓ, rfl⟩ := AddSubgroup.mem_sup.1 h1
  have hdeg := phi_L_deg V ι s p q ℓ hℓ
  have hDx : phi V s p (extendT V (tensorBar Q G) (r + ℓ)) ∈ finR V (innerPres V ι).rel := by
    obtain ⟨r', hr', ℓ', hℓ', he⟩ := AddSubgroup.mem_sup.1 h2
    rw [← he, map_add, phi_L V s p _ _ (by omega) ℓ' hℓ', add_zero]
    exact phi_N V ι π hker s hs p r' hr'
  have hDr := phi_N V ι π hker s hs p _ (D_N V π r hr)
  have hDl := phi_D_L V s p (p+q) ℓ hℓ
  intro v
  rw [Pc_apply, map_add, Finsupp.add_apply, map_add, Pq_of_deg V ι q _ (hdeg v)]
  refine add_mem (bnd_le_cyc V ι q (relDeg_bnd V ι q _ (Pq_rel V ι q _ (phi_N V ι π hker s hs p r hr v))
    (Pq_deg V ι q _))) (mem_cyc V ι q _ (hdeg v) ?_)
  have e : (-1 : ℤ) ^ p • extendT V (barD G) (phi V s p ℓ v) =
      phi V s p (extendT V (tensorBar Q G) (r + ℓ)) v - phi V s p (extendT V (tensorBar Q G) r) v := by
    rw [map_add, map_add, Finsupp.add_apply, add_sub_cancel_left, hDl, Finsupp.smul_apply, Dc_apply]
  have := zsmul_mem (sub_mem (hDx v) (hDr v)) ((-1 : ℤ) ^ p)
  rwa [← e, neg_one_pow_smul_smul] at this

theorem bnd_lemma (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q)
    (j q n m : ℕ) (z : Raw Q V)
    (hz : z ∈ (relations V (act π) ⊔ Lsub Q V n ((j : ℤ) - 1)) ⊔
      (relations V (act π) ⊔ Lsub Q V m j).map (extendT V (tensorBar Q G))) :
    Pc V Q q (phi V s j z) ∈ finR V ((innerPres V ι).bounds q) := by
  obtain ⟨a, ha, b, ⟨w, hw, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hz
  obtain ⟨r, hr, ℓ, hℓ, rfl⟩ := AddSubgroup.mem_sup.1 ha
  obtain ⟨r2, hr2, ℓ2, hℓ2, rfl⟩ := AddSubgroup.mem_sup.1 hw
  intro v
  rw [Pc_apply]
  apply Pq_bnd
  rw [map_add, map_add, map_add, map_add, phi_L V s j _ _ (by omega) ℓ hℓ, add_zero,
    phi_D_L V s j m ℓ2 hℓ2]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Dc_apply]
  rw [← add_assoc]
  refine add_mem (AddSubgroup.mem_sup_left (add_mem (phi_N V ι π hker s hs j r hr v)
    (phi_N V ι π hker s hs j _ (D_N V π r2 hr2) v))) (AddSubgroup.mem_sup_right
      ⟨(-1 : ℤ) ^ j • phi V s j ℓ2 v, by rw [map_zsmul]⟩)

theorem bnd_split (q j : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).bounds q))
    (hc : f ∈ fC Q V j) : ∃ h : Crd Q V, h ∈ finR V ((innerPres V ι).deg (q+1)) ∧ h ∈ fC Q V j ∧
      f - Dc V Q h ∈ finR V (innerPres V ι).rel := by
  classical
  refine crd_ind f (fun g => ∃ h : Crd Q V, h ∈ finR V ((innerPres V ι).deg (q+1)) ∧
      h ∈ fC Q V j ∧ g - Dc V Q h ∈ finR V (innerPres V ι).rel)
    ⟨0, zero_mem _, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
    (fun a b ⟨h1, h1a, h1b, h1c⟩ ⟨h2, h2a, h2b, h2c⟩ => ⟨h1 + h2, add_mem h1a h2a, add_mem h1b h2b, by
      have e : a + b - Dc V Q (h1 + h2) = (a - Dc V Q h1) + (b - Dc V Q h2) := by
        rw [map_add]; abel
      rw [e]; exact add_mem h1c h2c⟩) (fun v hv => ?_)
  have hb := hf v
  have hb2 : f v ∈ (innerPres V ι).rel ⊔ ((innerPres V ι).deg (q+1)).map (innerPres V ι).d := hb.2
  obtain ⟨r, hr, b, ⟨e, he, rfl⟩, hsum⟩ := AddSubgroup.mem_sup.1 hb2
  refine ⟨Finsupp.single v e, single_mem_finR V _ v _ he, fun w => ?_, ?_⟩
  · rw [Finsupp.single_apply]; split_ifs with h
    · exact Or.inl (h ▸ (hc v).resolve_right hv)
    · exact Or.inr rfl
  · rw [Dc_single, ← Finsupp.single_sub]
    apply single_mem_finR
    rw [← hsum]
    show r + extendT V (barD G) e - extendT V (barD G) e ∈ _
    rw [add_sub_cancel_right]; exact hr

theorem phi_Bx_ne (j j' : ℕ) (hj : j' ≠ j) (f : Crd Q V) (hc : f ∈ fC Q V j') :
    phi V s j (Bx V Q f) = 0 :=
  crd_ind f (fun g => phi V s j (Bx V Q g) = 0) (by simp)
    (fun a b ha hb => by rw [map_add, map_add, ha, hb, add_zero])
    (fun v hv => by
      rw [Bx_single, phi_box, if_neg (by rw [(hc v).resolve_right hv]; exact hj)])

theorem Dc_fC (j : ℕ) (f : Crd Q V) (hc : f ∈ fC Q V j) : Dc V Q f ∈ fC Q V j := fun v => by
  rcases hc v with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [Dc_apply, h, map_zero])

theorem Dc_cyc (q : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q)) :
    Dc V Q f ∈ finR V (innerPres V ι).rel := fun v => (hf v).2

theorem Dc_deg (q : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).deg (q+1))) :
    Dc V Q f ∈ finR V ((innerPres V ι).deg q) := fun v => d_deg V ι q _ (hf v)

theorem cyc_deg (q : ℕ) (f : Crd Q V) (hf : f ∈ finR V ((innerPres V ι).cycles q)) :
    f ∈ finR V ((innerPres V ι).deg q) := fun v => (hf v).1


theorem oc_mem (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ)
    (x : Raw Q V) (hx : x ∈ (lhsModel V ι π s).outerCycles (p+q) p) :
    x ∈ relations V (act π) ⊔ Lsub Q V (p+q) p ∧
    extendT V (tensorBar Q G) x ∈ relations V (act π) ⊔ Lsub Q V (p+q-1) ((p:ℤ) - 1) ∧
    extendT V (tensorBar Q G) x ∈ (relations V (act π) ⊔ Lsub Q V (p+q-1) ((p:ℤ) - 2)) ⊔
      (relations V (act π) ⊔ Lsub Q V (p+q) ((p:ℤ) - 1)).map (extendT V (tensorBar Q G)) := by
  have a1 : x ∈ (lhsModel V ι π s).filt (p+q) p := hx.1.1
  have a2 : extendT V (tensorBar Q G) x ∈ (lhsModel V ι π s).filt (p+q-1) ((p:ℤ) - 1) := hx.1.2
  have a3 : extendT V (tensorBar Q G) x ∈ (lhsModel V ι π s).filt (p+q-1) ((p:ℤ) - 2) ⊔
    ((lhsModel V ι π s).filt (p+q) ((p:ℤ) - 1)).map (extendT V (tensorBar Q G)) := hx.2
  rw [filtEq V ι π s hker hs] at a1 a2
  rw [filtEq V ι π s hker hs, filtEq V ι π s hker hs] at a3
  exact ⟨a1, a2, a3⟩

theorem oc_of (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ)
    (x : Raw Q V) (a1 : x ∈ relations V (act π) ⊔ Lsub Q V (p+q) p)
    (a2 : extendT V (tensorBar Q G) x ∈ relations V (act π) ⊔ Lsub Q V (p+q-1) ((p:ℤ) - 1))
    (a3 : extendT V (tensorBar Q G) x ∈ (relations V (act π) ⊔ Lsub Q V (p+q-1) ((p:ℤ) - 2)) ⊔
      (relations V (act π) ⊔ Lsub Q V (p+q) ((p:ℤ) - 1)).map (extendT V (tensorBar Q G))) :
    x ∈ (lhsModel V ι π s).outerCycles (p+q) p := by
  rw [← filtEq V ι π s hker hs] at a1 a2
  rw [← filtEq V ι π s hker hs, ← filtEq V ι π s hker hs] at a3
  exact AddSubgroup.mem_inf.2 ⟨AddSubgroup.mem_inf.2 ⟨a1, a2⟩, a3⟩

theorem ob_eq (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ) :
    (lhsModel V ι π s).outerBoundaries (p+q) p =
      (relations V (act π) ⊔ Lsub Q V (p+q) ((p:ℤ) - 1)) ⊔
      ((relations V (act π) ⊔ Lsub Q V (p+q+1) ((p:ℤ) + 1)) ⊓
        (relations V (act π) ⊔ Lsub Q V (p+q) p).comap (extendT V (tensorBar Q G))).map
        (extendT V (tensorBar Q G)) := by
  unfold Model.outerBoundaries Model.cy
  rw [filtEq V ι π s hker hs, filtEq V ι π s hker hs, filtEq V ι π s hker hs]
  rw [show p + q + 1 - 1 = p + q by omega, show (p : ℤ) + 1 - 1 = p by ring]
  rfl

noncomputable def psiE (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ) :
    (lhsModel V ι π s).outerCycles (p+q) p →+
      Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M where
  toFun x := cls V ι π hker s hs q (Pc V Q q (phi V s p x.1))
  map_zero' := by
    simp only [ZeroMemClass.coe_zero, map_zero]
    exact cls_zero V ι π hker s hs q
  map_add' x y := by
    have hx := oc_mem V ι π s hker hs p q x.1 x.2
    have hy := oc_mem V ι π s hker hs p q y.1 y.2
    simp only [AddSubgroup.coe_add, map_add]
    exact cls_add V ι π hker s hs q _ _ (o1 V ι π s hker hs p q x.1 hx.1 hx.2.1)
      (o1 V ι π s hker hs p q y.1 hy.1 hy.2.1)

theorem psiE_apply (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ)
    (x : (lhsModel V ι π s).outerCycles (p+q) p) :
    psiE V ι π s hker hs p q x = cls V ι π hker s hs q (Pc V Q q (phi V s p x.1)) := rfl


theorem e2_h1 (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ)
    (x : (lhsModel V ι π s).outerCycles (p+q) p) :
    psiE V ι π s hker hs p q x ∈ (outerPres (coeffW V ι π hker s hs q)).cycles p := by
  obtain ⟨a1, a2, a3⟩ := oc_mem V ι π s hker hs p q x.1 x.2
  have hf := o1 V ι π s hker hs p q x.1 a1 a2
  have hfC : Pc V Q q (phi V s p x.1) ∈ fC Q V p :=
    fNC_le_fC V p (Pc_fNC V q p _ (phi_fNC V s p _))
  have hdeg := cls_deg V ι π hker s hs q p _ hf hfC
  rw [psiE_apply]
  refine (AddSubgroup.mem_inf.2 ⟨hdeg, ?_⟩ : _ ∈ (outerPres (coeffW V ι π hker s hs q)).deg p ⊓
    (outerPres (coeffW V ι π hker s hs q)).rel.comap (outerPres (coeffW V ι π hker s hs q)).d)
  show (outerPres (coeffW V ι π hker s hs q)).d _ ∈ (outerPres (coeffW V ι π hker s hs q)).rel
  cases p with
  | zero => rw [dO_deg0 V ι π hker s hs q _ hdeg]; exact zero_mem _
  | succ j =>
    have hs1 := struct V ι π hker s hs (j+1) q x.1 a1
    have e1 : ((j + 1 : ℕ) : ℤ) - 1 = j := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 := by push_cast; ring
    rw [e1] at hs1 a3
    rw [e2] at a3
    obtain ⟨r, hr, ℓ, hℓ, he⟩ := AddSubgroup.mem_sup.1 hs1
    have hdc := dc_core V ι π hker s hs q j _ hf hfC
    have hS : extendT V (tensorBar Q G) (Bx V Q (Pc V Q q (phi V s (j+1) x.1))) ∈
        (relations V (act π) ⊔ Lsub Q V (j+1+q-1) ((j : ℤ) - 1)) ⊔
        (relations V (act π) ⊔ Lsub Q V (j+1+q) j).map (extendT V (tensorBar Q G)) := by
      have e : Bx V Q (Pc V Q q (phi V s (j+1) x.1)) = x.1 - r - ℓ := by
        rw [sub_sub, he]; abel
      rw [e, map_sub, map_sub]
      refine sub_mem (sub_mem a3 ?_) ?_
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (D_N V π r hr))
      · exact AddSubgroup.mem_sup_right ⟨ℓ, AddSubgroup.mem_sup_right hℓ, rfl⟩
    have hb := bnd_lemma V ι π s hker hs j q _ _ _ hS
    rw [Pc_id V ι q _ hdc.1] at hb
    have h0 := cls_bnd V ι π hker s hs q _ hb
    have := hdc.2
    rw [h0, sub_zero] at this
    exact this

theorem e2_h2a (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ)
    (x : (lhsModel V ι π s).outerCycles (p+q) p)
    (hb : x.1 ∈ (lhsModel V ι π s).outerBoundaries (p+q) p) :
    psiE V ι π s hker hs p q x ∈ (outerPres (coeffW V ι π hker s hs q)).bounds p := by
  obtain ⟨a1, a2, a3⟩ := oc_mem V ι π s hker hs p q x.1 x.2
  have hf := o1 V ι π s hker hs p q x.1 a1 a2
  have hfC : Pc V Q q (phi V s p x.1) ∈ fC Q V p :=
    fNC_le_fC V p (Pc_fNC V q p _ (phi_fNC V s p _))
  have hdeg := cls_deg V ι π hker s hs q p _ hf hfC
  rw [ob_eq V ι π s hker hs] at hb
  obtain ⟨a, ha, b, ⟨y, hy, rfl⟩, hab⟩ := AddSubgroup.mem_sup.1 hb
  have hy1 : y ∈ relations V (act π) ⊔ Lsub Q V (p+q+1) ((p:ℤ) + 1) := (AddSubgroup.mem_inf.1 hy).1
  have hy2 : extendT V (tensorBar Q G) y ∈ relations V (act π) ⊔ Lsub Q V (p+q) p :=
    (AddSubgroup.mem_inf.1 hy).2
  have e1 : (p+1)+q = p+q+1 := by omega
  have e2 : ((p+1 : ℕ) : ℤ) = (p:ℤ) + 1 := by push_cast; ring
  have e3 : (p+1)+q-1 = p+q := by omega
  have e4 : ((p+1 : ℕ) : ℤ) - 1 = p := by push_cast; ring
  have hfy := o1 V ι π s hker hs (p+1) q y (by rw [e1, e2]; exact hy1) (by rw [e3, e4]; exact hy2)
  have hfyC : Pc V Q q (phi V s (p+1) y) ∈ fC Q V (p+1) :=
    fNC_le_fC V _ (Pc_fNC V q _ _ (phi_fNC V s _ _))
  have st := struct V ι π hker s hs (p+1) q y (by rw [e1, e2]; exact hy1)
  rw [e4, e1] at st
  obtain ⟨r, hr, ℓ, hℓ, he⟩ := AddSubgroup.mem_sup.1 st
  have hdc := dc_core V ι π hker s hs q p _ hfy hfyC
  have hS : x.1 - extendT V (tensorBar Q G) (Bx V Q (Pc V Q q (phi V s (p+1) y))) ∈
      (relations V (act π) ⊔ Lsub Q V (p+q) ((p:ℤ) - 1)) ⊔
      (relations V (act π) ⊔ Lsub Q V (p+q+1) p).map (extendT V (tensorBar Q G)) := by
    have e : x.1 - extendT V (tensorBar Q G) (Bx V Q (Pc V Q q (phi V s (p+1) y))) =
        a + extendT V (tensorBar Q G) r + extendT V (tensorBar Q G) ℓ := by
      rw [← hab, add_assoc a (extendT V (tensorBar Q G) r), ← map_add, he, map_sub]; abel
    rw [e]
    refine add_mem (add_mem (AddSubgroup.mem_sup_left ha)
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (D_N V π r hr)))) ?_
    exact AddSubgroup.mem_sup_right ⟨ℓ, AddSubgroup.mem_sup_right hℓ, rfl⟩
  have hbn := bnd_lemma V ι π s hker hs p q _ _ _ hS
  rw [map_sub, map_sub, Pc_id V ι q _ hdc.1] at hbn
  have hceq := cls_eq V ι π hker s hs q _ _ hf hdc.1 hbn
  rw [psiE_apply]
  refine (AddSubgroup.mem_inf.2 ⟨hdeg, ?_⟩ : _ ∈ (outerPres (coeffW V ι π hker s hs q)).deg p ⊓
    ((outerPres (coeffW V ι π hker s hs q)).rel ⊔
      ((outerPres (coeffW V ι π hker s hs q)).deg (p+1)).map (outerPres (coeffW V ι π hker s hs q)).d))
  rw [hceq]
  have e5 : cls V ι π hker s hs q (phi V s p (extendT V (tensorBar Q G)
      (Bx V Q (Pc V Q q (phi V s (p+1) y))))) =
      -((outerPres (coeffW V ι π hker s hs q)).d (cls V ι π hker s hs q
        (Pc V Q q (phi V s (p+1) y))) - cls V ι π hker s hs q (phi V s p (extendT V (tensorBar Q G)
      (Bx V Q (Pc V Q q (phi V s (p+1) y)))))) +
      (outerPres (coeffW V ι π hker s hs q)).d (cls V ι π hker s hs q
        (Pc V Q q (phi V s (p+1) y))) := by abel
  rw [e5]
  exact add_mem (AddSubgroup.mem_sup_left (neg_mem hdc.2)) (AddSubgroup.mem_sup_right
    ⟨_, cls_deg V ι π hker s hs q (p+1) _ hfy hfyC, rfl⟩)


theorem e2_h2b (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ)
    (x : (lhsModel V ι π s).outerCycles (p+q) p)
    (hB : psiE V ι π s hker hs p q x ∈ (outerPres (coeffW V ι π hker s hs q)).bounds p) :
    x.1 ∈ (lhsModel V ι π s).outerBoundaries (p+q) p := by
  obtain ⟨a1, a2, a3⟩ := oc_mem V ι π s hker hs p q x.1 x.2
  have hfx := o1 V ι π s hker hs p q x.1 a1 a2
  have hB2 : psiE V ι π s hker hs p q x ∈ (outerPres (coeffW V ι π hker s hs q)).rel ⊔
      ((outerPres (coeffW V ι π hker s hs q)).deg (p+1)).map
        (outerPres (coeffW V ι π hker s hs q)).d := hB.2
  obtain ⟨ρ, hρ, b, ⟨e, he, rfl⟩, hsum⟩ := AddSubgroup.mem_sup.1 hB2
  obtain ⟨fe, hfe, hfeC, rfl⟩ := lift_lemma V ι π hker s hs q (p+1) e he
  have e1 : (p+1)+q = p+q+1 := by omega
  have e2 : ((p+1 : ℕ) : ℤ) = (p:ℤ) + 1 := by push_cast; ring
  have e3 : (p+1)+q-1 = p+q := by omega
  have e4 : ((p+1 : ℕ) : ℤ) - 1 = p := by push_cast; ring
  have hy0_1 : Bx V Q fe ∈ relations V (act π) ⊔ Lsub Q V (p+q+1) ((p:ℤ) + 1) := by
    have := Bx_L V ι (p+1) q fe (cyc_deg V ι q fe hfe) hfeC
    rw [e1, e2] at this
    exact AddSubgroup.mem_sup_right this
  have hDB := D_Bx V ι (p+1) q fe (cyc_deg V ι q fe hfe) hfeC
  rw [e3, e4] at hDB
  have hBDc := Bx_rel V ι π hker _ (Dc_cyc V ι q fe hfe)
  have hy0_2 : extendT V (tensorBar Q G) (Bx V Q fe) ∈ relations V (act π) ⊔ Lsub Q V (p+q) p := by
    have e : extendT V (tensorBar Q G) (Bx V Q fe) = (-1 : ℤ) ^ (p+1) • Bx V Q (Dc V Q fe) +
        (extendT V (tensorBar Q G) (Bx V Q fe) - (-1 : ℤ) ^ (p+1) • Bx V Q (Dc V Q fe)) := by abel
    rw [e]
    exact add_mem (AddSubgroup.mem_sup_left (zsmul_mem hBDc _)) (AddSubgroup.mem_sup_right hDB)
  have hdc := dc_core V ι π hker s hs q p fe hfe hfeC
  have hdiff_cyc := sub_mem hfx hdc.1
  have hdiffN : Pc V Q q (phi V s p x.1) - phi V s p (extendT V (tensorBar Q G) (Bx V Q fe)) ∈
      fNC Q V p := sub_mem (Pc_fNC V q p _ (phi_fNC V s p _)) (phi_fNC V s p _)
  have hR : cls V ι π hker s hs q (Pc V Q q (phi V s p x.1) -
      phi V s p (extendT V (tensorBar Q G) (Bx V Q fe))) ∈
      (outerPres (coeffW V ι π hker s hs q)).rel := by
    rw [cls_sub V ι π hker s hs q _ _ hfx hdc.1, ← psiE_apply V ι π s hker hs p q x, ← hsum]
    have := add_mem hρ hdc.2
    convert this using 1; abel
  have hbnd := inj_lemma V ι π hker s hs q p _ hdiff_cyc hdiffN hR
  obtain ⟨h, hh1, hh2, hh3⟩ := bnd_split V ι q p _ hbnd (fNC_le_fC V p hdiffN)
  have hx' : x.1 - extendT V (tensorBar Q G) (Bx V Q fe) ∈ relations V (act π) ⊔ Lsub Q V (p+q) p :=
    sub_mem a1 hy0_2
  have st := struct V ι π hker s hs p q _ hx'
  rw [map_sub, map_sub, Pc_id V ι q _ hdc.1] at st
  have hDBh := D_Bx V ι p (q+1) h hh1 hh2
  rw [show p + (q+1) - 1 = p + q by omega] at hDBh
  have hBh1 : Bx V Q h ∈ relations V (act π) ⊔ Lsub Q V (p+q+1) ((p:ℤ) + 1) := by
    have := Bx_L V ι p (q+1) h hh1 hh2
    rw [show p + (q+1) = p+q+1 by omega] at this
    exact AddSubgroup.mem_sup_right (Lsub_mono V _ _ _ (by omega) this)
  have hBh2 : extendT V (tensorBar Q G) (Bx V Q h) ∈ relations V (act π) ⊔ Lsub Q V (p+q) p := by
    have h1 := Bx_L V ι p q (Dc V Q h) (Dc_deg V ι q h hh1) (Dc_fC V p h hh2)
    have e : extendT V (tensorBar Q G) (Bx V Q h) = (-1 : ℤ) ^ p • Bx V Q (Dc V Q h) +
        (extendT V (tensorBar Q G) (Bx V Q h) - (-1 : ℤ) ^ p • Bx V Q (Dc V Q h)) := by abel
    rw [e]
    exact AddSubgroup.mem_sup_right (add_mem (zsmul_mem h1 _)
      (Lsub_mono V _ _ _ (by omega) hDBh))
  rw [ob_eq V ι π s hker hs]
  set D := extendT V (tensorBar Q G)
  set dd := Pc V Q q (phi V s p x.1) - phi V s p (D (Bx V Q fe))
  have key : x.1 = D (Bx V Q fe) + (x.1 - D (Bx V Q fe) - Bx V Q dd) + Bx V Q (dd - Dc V Q h) +
      D ((-1 : ℤ) ^ p • Bx V Q h) - (-1 : ℤ) ^ p • (D (Bx V Q h) - (-1 : ℤ) ^ p • Bx V Q (Dc V Q h)) := by
    rw [smul_sub, neg_one_pow_smul_smul, map_zsmul, map_sub (Bx V Q) dd (Dc V Q h)]; abel
  rw [key]
  refine sub_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
  · exact AddSubgroup.mem_sup_right ⟨Bx V Q fe, AddSubgroup.mem_inf.2 ⟨hy0_1, hy0_2⟩, rfl⟩
  · exact AddSubgroup.mem_sup_left st
  · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (Bx_rel V ι π hker _ hh3))
  · exact AddSubgroup.mem_sup_right ⟨_, zsmul_mem (AddSubgroup.mem_inf.2 ⟨hBh1, hBh2⟩) _, rfl⟩
  · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (zsmul_mem hDBh _))


theorem e2_h3 (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ)
    (c : Chains (Word Q Unit) ⊗[ℤ] (coeffW V ι π hker s hs q).M)
    (hc : c ∈ (outerPres (coeffW V ι π hker s hs q)).cycles p) :
    ∃ x : (lhsModel V ι π s).outerCycles (p+q) p,
      c - psiE V ι π s hker hs p q x ∈ (outerPres (coeffW V ι π hker s hs q)).bounds p := by
  have hc1 : c ∈ (outerPres (coeffW V ι π hker s hs q)).deg p := hc.1
  have hc2 : (outerPres (coeffW V ι π hker s hs q)).d c ∈ (outerPres (coeffW V ι π hker s hs q)).rel :=
    hc.2
  obtain ⟨f, hf, hfC, rfl⟩ := lift_lemma V ι π hker s hs q p c hc1
  have hpb := phiBx_lemma V ι π hker s hs q p f hf hfC
  set D := extendT V (tensorBar Q G)
  have hx1 : Bx V Q f ∈ relations V (act π) ⊔ Lsub Q V (p+q) p :=
    AddSubgroup.mem_sup_right (Bx_L V ι p q f (cyc_deg V ι q f hf) hfC)
  have hDB := D_Bx V ι p q f (cyc_deg V ι q f hf) hfC
  have hBDc := Bx_rel V ι π hker _ (Dc_cyc V ι q f hf)
  have hx2 : D (Bx V Q f) ∈ relations V (act π) ⊔ Lsub Q V (p+q-1) ((p:ℤ) - 1) := by
    have e : D (Bx V Q f) = (-1 : ℤ) ^ p • Bx V Q (Dc V Q f) +
        (D (Bx V Q f) - (-1 : ℤ) ^ p • Bx V Q (Dc V Q f)) := by abel
    rw [e]
    exact add_mem (AddSubgroup.mem_sup_left (zsmul_mem hBDc _)) (AddSubgroup.mem_sup_right hDB)
  have hx3 : D (Bx V Q f) ∈ (relations V (act π) ⊔ Lsub Q V (p+q-1) ((p:ℤ) - 2)) ⊔
      (relations V (act π) ⊔ Lsub Q V (p+q) ((p:ℤ) - 1)).map D := by
    cases p with
    | zero =>
      rw [Lsub_neg V _ _ (by simp)] at hDB
      have h0 := (AddSubgroup.mem_bot).1 hDB
      rw [sub_eq_zero] at h0
      rw [h0]
      exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (zsmul_mem hBDc _))
    | succ j =>
      have e1 : j + 1 + q - 1 = j + q := by omega
      have e2 : ((j + 1 : ℕ) : ℤ) - 1 = j := by push_cast; ring
      have e3 : ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 := by push_cast; ring
      rw [e1, e2] at hDB
      rw [e1, e2, e3]
      have st := struct V ι π hker s hs j q _ (AddSubgroup.mem_sup_right hDB)
      have hphi : phi V s j (D (Bx V Q f) - (-1 : ℤ) ^ (j+1) • Bx V Q (Dc V Q f)) =
          phi V s j (D (Bx V Q f)) := by
        rw [map_sub, map_zsmul, phi_Bx_ne V s j (j+1) (by omega) _ (Dc_fC V _ f hfC), smul_zero,
          sub_zero]
      rw [hphi] at st
      have hdc := dc_core V ι π hker s hs q j f hf hfC
      rw [Pc_id V ι q _ hdc.1] at st
      have hR : cls V ι π hker s hs q (phi V s j (D (Bx V Q f))) ∈
          (outerPres (coeffW V ι π hker s hs q)).rel := by
        have := sub_mem hc2 hdc.2
        convert this using 1; abel
      have hbnd := inj_lemma V ι π hker s hs q j _ hdc.1 (phi_fNC V s j _) hR
      obtain ⟨h, hh1, hh2, hh3⟩ := bnd_split V ι q j _ hbnd (fNC_le_fC V j (phi_fNC V s j _))
      have hDBh := D_Bx V ι j (q+1) h hh1 hh2
      rw [show j + (q+1) - 1 = j + q by omega] at hDBh
      have hBh := Bx_L V ι j (q+1) h hh1 hh2
      rw [show j + (q+1) = j + 1 + q by omega] at hBh
      set g := phi V s j (D (Bx V Q f))
      have key : D (Bx V Q f) = (-1 : ℤ) ^ (j+1) • Bx V Q (Dc V Q f) +
          (D (Bx V Q f) - (-1 : ℤ) ^ (j+1) • Bx V Q (Dc V Q f) - Bx V Q g) +
          Bx V Q (g - Dc V Q h) + D ((-1 : ℤ) ^ j • Bx V Q h) -
          (-1 : ℤ) ^ j • (D (Bx V Q h) - (-1 : ℤ) ^ j • Bx V Q (Dc V Q h)) := by
        rw [smul_sub, neg_one_pow_smul_smul, map_zsmul, map_sub (Bx V Q) g (Dc V Q h)]; abel
      rw [key]
      refine sub_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (zsmul_mem hBDc _))
      · exact AddSubgroup.mem_sup_left st
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (Bx_rel V ι π hker _ hh3))
      · exact AddSubgroup.mem_sup_right ⟨_, zsmul_mem (AddSubgroup.mem_sup_right hBh) _, rfl⟩
      · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (zsmul_mem hDBh _))
  refine ⟨⟨Bx V Q f, oc_of V ι π s hker hs p q _ hx1 hx2 hx3⟩, ?_⟩
  rw [psiE_apply]
  simp only
  rw [hpb.1]
  refine (AddSubgroup.mem_inf.2 ⟨sub_mem (cls_deg V ι π hker s hs q p f hf hfC)
      (cls_deg V ι π hker s hs q p _ hpb.2.1 (fNC_le_fC V p (phi_fNC V s p _))),
      AddSubgroup.mem_sup_left hpb.2.2⟩ :
    _ ∈ (outerPres (coeffW V ι π hker s hs q)).deg p ⊓
    ((outerPres (coeffW V ι π hker s hs q)).rel ⊔
      ((outerPres (coeffW V ι π hker s hs q)).deg (p+1)).map (outerPres (coeffW V ι π hker s hs q)).d))

theorem e2_iso' (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (hs : ∀ q, π (s q) = q) (p q : ℕ) :
    Nonempty ((lhsModel V ι π s).iterated (p+q) p ≃+
      (outerPres (coeffW V ι π hker s hs q)).H p) :=
  transfer _ _ _ _ (psiE V ι π s hker hs p q) (e2_h1 V ι π s hker hs p q)
    (fun x => ⟨e2_h2a V ι π s hker hs p q x, e2_h2b V ι π s hker hs p q x⟩)
    (e2_h3 V ι π s hker hs p q)

end Main

end E2
end OMA.X315

namespace OMA.X315
open OMA.S_mo_315406

/-- E^2 = H_p(Q; H_q(K; M)) in iterated coordinates. -/
theorem e2_iso {K G Q : Type} [Group K] [Group G] [Group Q] (ι : K →* G) (π : G →* Q)
    (hker : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (V : Coeff G) (s : Q → G) (hs : ∀ q, π (s q) = q)
    (p q : ℕ) : Nonempty ((lhsModel V ι π s).iterated (p+q) p ≃+
      (outerPres (coeffW V ι π hker s hs q)).H p) := by
  exact e2_iso' V ι π s hker hs p q

theorem solution_aux : type_of% @OMA.S_mo_315406.main := by
  intro K G Q _ _ _ ι π hι hπ hker
  refine ⟨restricted_proof ι hι, tensorBar Q G, aug Q G, piece Q G, resolution_proof π,
    fun n k g z hz => piece_act π n k g z hz, fun V => ?_⟩
  intro T
  have hval : T.Valid := valid_proof V π
  refine ⟨fun n k => ?_, hval, ⟨fun q => (hπ q).choose, fun q => (hπ q).choose_spec⟩,
    fun s hs => ?_, vanish_proof V π, stable_proof V π⟩
  · obtain ⟨P, hP1, hP2, hP3⟩ := (resolution_proof π).2.2.2.2.2.2.2.1 n k
    exact faithfulCut_of_proj V π _ _ P hP1 hP2 hP3
  · have hT : T = lhsModel V ι π s := model_eq V ι π s hker hs
    have hpi : ∀ p q : ℕ, Nonempty (T.page (p+q) p 2 ≃+ (lhsModel V ι π s).iterated (p+q) p) := by
      intro p q
      have := page_iterated T hval.2.2.2.1 hval.2.2.1 hval.1 (p+q) p
      rw [hT] at this ⊢
      exact this
    refine ⟨hT, hpi, fun q => ⟨coeffW V ι π hker s hs q, AddEquiv.refl _,
      innerModule_W V ι π hker s hs q, fun p => ?_⟩⟩
    exact ⟨(hpi p q).some.trans (e2_iso ι π hker V s hs p q).some⟩

end OMA.X315

theorem OMA.solution : type_of% @OMA.S_mo_315406.main := OMA.X315.solution_aux
