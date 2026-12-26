/-
  ym/PlaqOrth — T45, CL1-b3, step 4b, route 3, step 3-5b1g, path 1: different plaquettes are orthogonal, and the mean square of the action.
    lk_sep    for two different plaquettes of a box with sides at least 2 there is a link that occurs once in the first and not in the second
    int_ww    ∫ w_p w_q = 0 for such a pair
    sq_YL     ∫ S² ≤ β² (number of plaquettes) for a list of pairwise different plaquettes
    lg_pw     the plaquettes of a box are pairwise different
    act_sq    **∫ S² ≤ β² K(s)** for the action S of the box s, all signs
  Lean 4 core only, no axioms.
-/
import ym.StartMean

namespace PlaqOrth

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut LatKer TrunProd LimLe GSeq GBox StartSmall
open TwistBox (St YL pls fm mem_fm rg rg_lt)
open RadMom (ab ab_le ab_nn)
open LinkSign (σp σl sgB)

/-! ## a link that separates two plaquettes -/

def pk (s : St) (z : St) (p : Nat × Nat) : Nat × Nat × Nat × Nat := (ix s z p.1, ix s (nx s z p.1) p.2, ix s (nx s z p.2) p.1, ix s z p.2)

theorem sp_none (l a b c d : Nat) (h1 : Nat.beq l a = false) (h2 : Nat.beq l b = false) (h3 : Nat.beq l c = false) (h4 : Nat.beq l d = false) : σp l (a, b, c, d) = ratR.one := by
  show ratR.mul (ratR.mul (ratR.mul (sgB (Nat.beq l a)) (sgB (Nat.beq l b))) (sgB (Nat.beq l c))) (sgB (Nat.beq l d)) = ratR.one
  rw [h1, h2, h3, h4]
  show ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ratR.one = ratR.one
  lib_ring

theorem sp_last (l a b c : Nat) (h1 : Nat.beq l a = false) (h2 : Nat.beq l b = false) (h3 : Nat.beq l c = false) : σp l (a, b, c, l) = ratR.neg ratR.one := by
  show ratR.mul (ratR.mul (ratR.mul (sgB (Nat.beq l a)) (sgB (Nat.beq l b))) (sgB (Nat.beq l c))) (sgB (Nat.beq l l)) = ratR.neg ratR.one
  rw [h1, h2, h3, RevBlock.beq_rfl]
  show ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) (ratR.neg ratR.one) = ratR.neg ratR.one
  lib_ring

/-- the facts on the steps of a plane -/
theorem pl_nx (s : St) (hs : Big s) (z : St) (p : Nat × Nat) (hp : p ∈ pls) : p.1 ≠ p.2 ∧ nx s z p.1 ≠ z ∧ nx s z p.1 ≠ nx s z p.2 := by
  have i0 : ∀ x, TwistBox.inc s.1 x ≠ x := fun x => TwistRat.inc_ne _ _ hs.1
  have i1 : ∀ x, TwistBox.inc s.2.1 x ≠ x := fun x => TwistRat.inc_ne _ _ hs.2.1
  have i2 : ∀ x, TwistBox.inc s.2.2.1 x ≠ x := fun x => TwistRat.inc_ne _ _ hs.2.2.1
  exact all6 (fun p => p.1 ≠ p.2 ∧ nx s z p.1 ≠ z ∧ nx s z p.1 ≠ nx s z p.2)
    ⟨by decide, fun e => i0 _ (congrArg (fun z : St => z.1) e), fun e => i0 _ (congrArg (fun z : St => z.1) e)⟩
    ⟨by decide, fun e => i0 _ (congrArg (fun z : St => z.1) e), fun e => i0 _ (congrArg (fun z : St => z.1) e)⟩
    ⟨by decide, fun e => i0 _ (congrArg (fun z : St => z.1) e), fun e => i0 _ (congrArg (fun z : St => z.1) e)⟩
    ⟨by decide, fun e => i1 _ (congrArg (fun z : St => z.2.1) e), fun e => i1 _ (congrArg (fun z : St => z.2.1) e)⟩
    ⟨by decide, fun e => i1 _ (congrArg (fun z : St => z.2.1) e), fun e => i1 _ (congrArg (fun z : St => z.2.1) e)⟩
    ⟨by decide, fun e => i2 _ (congrArg (fun z : St => z.2.2.1) e), fun e => i2 _ (congrArg (fun z : St => z.2.2.1) e)⟩ p hp

/-- the last link of a plaquette occurs once -/
theorem lg_last (s : St) (hs : Big s) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) : σp (ix s z p.2) (pk s z p) = ratR.neg ratR.one := by
  obtain ⟨n1, n2, _⟩ := pl_nx s hs z p hp
  have k := TwistBox.pls_lt p hp
  exact sp_last _ _ _ _ (ix_ne s z z _ _ hz hz k.2 k.1 (fun e => n1 (congrArg Prod.snd e).symm))
    (ix_ne s z _ _ _ hz (nx_in s z hz _) k.2 k.2 (fun e => n2 (congrArg Prod.fst e).symm))
    (ix_ne s z _ _ _ hz (nx_in s z hz _) k.2 k.1 (fun e => n1 (congrArg Prod.snd e).symm))

/-- a link of another direction does not occur -/
theorem lg_dir (s : St) (z z' : St) (hz : InS s z) (hz' : InS s z') (a : Nat) (ha : a < 4) (q : Nat × Nat) (hq : q ∈ pls) (h1 : a ≠ q.1) (h2 : a ≠ q.2) :
    σp (ix s z a) (pk s z' q) = ratR.one := by
  have k := TwistBox.pls_lt q hq
  exact sp_none _ _ _ _ _ (ix_ne s z z' _ _ hz hz' ha k.1 (fun e => h1 (congrArg Prod.snd e))) (ix_ne s z _ _ _ hz (nx_in s z' hz' _) ha k.2 (fun e => h2 (congrArg Prod.snd e)))
    (ix_ne s z _ _ _ hz (nx_in s z' hz' _) ha k.1 (fun e => h1 (congrArg Prod.snd e))) (ix_ne s z z' _ _ hz hz' ha k.2 (fun e => h2 (congrArg Prod.snd e)))

def sepB (p q : Nat × Nat) : Bool := (!Nat.beq p.1 q.1 && !Nat.beq p.1 q.2) || (!Nat.beq p.2 q.1 && !Nat.beq p.2 q.2)
def neB (p q : Nat × Nat) : Bool := !(Nat.beq p.1 q.1 && Nat.beq p.2 q.2)

theorem sep_all : ∀ p, p ∈ pls → ∀ q, q ∈ pls → neB p q = true → sepB p q = true := fun p hp q hq =>
  all6 (fun p => neB p q = true → sepB p q = true)
    (all6 (fun q => neB (0, 1) q = true → sepB (0, 1) q = true) (fun h => h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) q hq)
    (all6 (fun q => neB (0, 2) q = true → sepB (0, 2) q = true) (fun _ => rfl) (fun h => h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) q hq)
    (all6 (fun q => neB (0, 3) q = true → sepB (0, 3) q = true) (fun _ => rfl) (fun _ => rfl) (fun h => h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) q hq)
    (all6 (fun q => neB (1, 2) q = true → sepB (1, 2) q = true) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => h) (fun _ => rfl) (fun _ => rfl) q hq)
    (all6 (fun q => neB (1, 3) q = true → sepB (1, 3) q = true) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => h) (fun _ => rfl) q hq)
    (all6 (fun q => neB (2, 3) q = true → sepB (2, 3) q = true) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => h) q hq) p hp

theorem nb_ne (a b : Nat) (h : (!Nat.beq a b) = true) : a ≠ b := fun e => by
  rw [e, RevBlock.beq_rfl] at h
  exact Bool.noConfusion h

theorem or_c {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem and_c {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

/-- the separation of two plaquettes -/
def Sep (n : Nat) (e e' : Pq) : Prop := ∃ l, l < n ∧ ratR.mul (σp l e.2) (σp l e'.2) = ratR.neg ratR.one

theorem m1 (x y : Q) (h : x = ratR.neg ratR.one) (h' : y = ratR.one) : ratR.mul x y = ratR.neg ratR.one := by
  rw [h, h']
  lib_ring

/-- two planes -/
theorem sep_pl (s : St) (hs : Big s) (z z' : St) (hz : InS s z) (hz' : InS s z') (p q : Nat × Nat) (hp : p ∈ pls) (hq : q ∈ pls) (h : neB p q = true) (x y : Q) :
    Sep (nG s) (x, pk s z p) (y, pk s z' q) := by
  have k := TwistBox.pls_lt p hp
  cases or_c (sep_all p hp q hq h) with
  | inl h => exact ⟨ix s z p.1, ix_lt s z p.1 hz k.1, m1 _ _ (lg_first s hs z hz p hp) (lg_dir s z z' hz hz' p.1 k.1 q hq (nb_ne _ _ (and_c h).1) (nb_ne _ _ (and_c h).2))⟩
  | inr h => exact ⟨ix s z p.2, ix_lt s z p.2 hz k.2, m1 _ _ (lg_last s hs z hz p hp) (lg_dir s z z' hz hz' p.2 k.2 q hq (nb_ne _ _ (and_c h).1) (nb_ne _ _ (and_c h).2))⟩

theorem ix_inj (s z z' : St) (μ ν : Nat) (hz : InS s z) (hz' : InS s z') (hμ : μ < 4) (hν : ν < 4) (h : ix s z μ = ix s z' ν) : (z, μ) = (z', ν) :=
  ((C4 s).de (z, μ) ⟨hz, hμ⟩).symm.trans ((congrArg (C4 s).dec h).trans ((C4 s).de (z', ν) ⟨hz', hν⟩))

/-- one plane, two sites -/
theorem sep_st (s : St) (hs : Big s) (z z' : St) (hz : InS s z) (hz' : InS s z') (p : Nat × Nat) (hp : p ∈ pls) (h : z ≠ z') (x y : Q) :
    Sep (nG s) (x, pk s z p) (y, pk s z' p) := by
  have k := TwistBox.pls_lt p hp
  obtain ⟨n1, _, n3⟩ := pl_nx s hs z' p hp
  cases t : Nat.beq (ix s z p.1) (ix s (nx s z' p.2) p.1) with
  | false =>
    exact ⟨ix s z p.1, ix_lt s z p.1 hz k.1, m1 _ _ (lg_first s hs z hz p hp) (sp_none _ _ _ _ _ (ix_ne s z z' _ _ hz hz' k.1 k.1 (fun e => h (congrArg Prod.fst e)))
      (ix_ne s z _ _ _ hz (nx_in s z' hz' _) k.1 k.2 (fun e => n1 (congrArg Prod.snd e))) t (ix_ne s z z' _ _ hz hz' k.1 k.2 (fun e => n1 (congrArg Prod.snd e))))⟩
  | true =>
    have e := congrArg Prod.fst (ix_inj s z _ _ _ hz (nx_in s z' hz' _) k.1 k.1 (Nat.eq_of_beq_eq_true t))
    exact ⟨ix s z p.2, ix_lt s z p.2 hz k.2, m1 _ _ (lg_last s hs z hz p hp) (sp_none _ _ _ _ _ (ix_ne s z z' _ _ hz hz' k.2 k.1 (fun e => n1 (congrArg Prod.snd e).symm))
      (ix_ne s z _ _ _ hz (nx_in s z' hz' _) k.2 k.2 (fun e' => n3 ((congrArg Prod.fst e').symm.trans e))) (ix_ne s z _ _ _ hz (nx_in s z' hz' _) k.2 k.1 (fun e => n1 (congrArg Prod.snd e).symm))
      (ix_ne s z z' _ _ hz hz' k.2 k.2 (fun e => h (congrArg Prod.fst e))))⟩

/-! ## the integral of a product -/

theorem i_sm (n : Nat) (c : Q) (F : MP) : integN SU2 haarSU2 n (mpMul (mpC c) F) = ratR.mul c (integN SU2 haarSU2 n F) := HaarGenE.integN_smul SU2 haarSU2 n _ _
theorem i_ad (n : Nat) (F G : MP) : integN SU2 haarSU2 n (mpAdd F G) = ratR.add (integN SU2 haarSU2 n F) (integN SU2 haarSU2 n G) := HaarGenS.integN_app SU2 haarSU2 n _ _

def wE (e : Pq) : MP := PlaqW.wM SU2.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2

theorem int_ww (n : Nat) (e e' : Pq) (h : Sep n e e') : integN SU2 haarSU2 n (mpMul (wE e) (wE e')) = ratR.zero := by
  obtain ⟨l, hl, hs⟩ := h
  apply TwistRat.zero_of
  have e1 : integN SU2 haarSU2 n (mpMul (mpC (ratR.neg ratR.one)) (mpMul (wE e) (wE e'))) = ratR.mul (ratR.neg ratR.one) (integN SU2 haarSU2 n (mpMul (wE e) (wE e'))) :=
    HaarGenE.integN_smul SU2 haarSU2 n _ _
  rw [← e1]
  refine Eq.trans ?_ (LinkSign.integN_flip SU2 haarSU2 LinkSign.odd_su2 n l hl (mpMul (wE e) (wE e')))
  refine integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fun ρ => ?_)
  rw [LinkSign.ev_flipP, LinkW.eM, evP_C, LinkW.eM, LinkW.eM]
  have w := LinkSign.w_flip SU2.N (Nat.succ_pos 1) l ρ e.2
  have w' := LinkSign.w_flip SU2.N (Nat.succ_pos 1) l ρ e'.2
  refine Eq.trans ?_ (congr (congrArg ratR.mul w) w').symm
  rw [← hs]
  show ratR.mul _ (ratR.mul (evP ρ (wE e)) (evP ρ (wE e'))) = ratR.mul (ratR.mul _ (evP ρ (wE e))) (ratR.mul _ (evP ρ (wE e')))
  generalize evP ρ (wE e) = a
  generalize evP ρ (wE e') = b
  generalize σp l e.2 = u
  generalize σp l e'.2 = v
  lib_ring

theorem int_cross (n : Nat) (β : Q) (e : Pq) : ∀ L : List Pq, (∀ e', e' ∈ L → Sep n e e') → integN SU2 haarSU2 n (mpMul (wE e) (YL SU2.N β L)) = ratR.zero
  | [], _ => by
    have a : integN SU2 haarSU2 n (mpMul (wE e) (YL SU2.N β [])) = integN SU2 haarSU2 n (mpMul (mpC ratR.zero) (mpC ratR.zero)) :=
      integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fun ρ => by
        rw [LinkW.eM, LinkW.eM, evP_C]
        show ratR.mul _ (evP ρ (mpC ratR.zero)) = _
        rw [evP_C]
        generalize evP ρ (wE e) = x
        lib_ring)
    rw [a, i_sm]
    generalize integN SU2 haarSU2 n (mpC ratR.zero) = x
    lib_ring
  | e' :: L, h => by
    have a : integN SU2 haarSU2 n (mpMul (wE e) (YL SU2.N β (e' :: L))) = integN SU2 haarSU2 n (mpAdd (mpMul (mpC (ratR.mul β e'.1)) (mpMul (wE e) (wE e'))) (mpMul (wE e) (YL SU2.N β L))) :=
      integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fun ρ => by
        show evP ρ (mpMul (wE e) (mpAdd (mpMul (mpC (ratR.mul β e'.1)) (wE e')) (YL SU2.N β L))) = _
        rw [LinkW.eM, LinkW.eA, LinkW.eM, evP_C, LinkW.eA, LinkW.eM, evP_C, LinkW.eM, LinkW.eM]
        generalize evP ρ (wE e) = x
        generalize evP ρ (wE e') = y
        generalize evP ρ (YL SU2.N β L) = z
        generalize ratR.mul β e'.1 = t
        lib_ring)
    rw [a, i_ad, i_sm, int_ww n e e' (h e' (List.Mem.head _)), int_cross n β e L (fun x hx => h x (List.Mem.tail _ hx))]
    lib_ring

/-! ## pairwise conditions on lists -/

def PW {A : Type} (R : A → A → Prop) : List A → Prop
  | [] => True
  | a :: l => (∀ b, b ∈ l → R a b) ∧ PW R l

theorem mem_ap {A : Type} (x : A) : ∀ l l' : List A, x ∈ l ++ l' → x ∈ l ∨ x ∈ l'
  | [], _, h => Or.inr h
  | a :: l, l', h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h =>
      cases mem_ap x l l' h with
      | inl h => exact Or.inl (List.Mem.tail _ h)
      | inr h => exact Or.inr h

theorem pw_ap {A : Type} (R : A → A → Prop) (l' : List A) (h' : PW R l') : ∀ l : List A, PW R l → (∀ a, a ∈ l → ∀ b, b ∈ l' → R a b) → PW R (l ++ l')
  | [], _, _ => h'
  | a :: l, h, k => ⟨fun b hb => (mem_ap b l l' hb).elim (h.1 b) (k a (List.Mem.head _) b), pw_ap R l' h' l h.2 (fun x hx => k x (List.Mem.tail _ hx))⟩

theorem pw_fm {A B : Type} (S : A → A → Prop) (R : B → B → Prop) (f : A → List B) : ∀ l : List A, PW S l → (∀ a, a ∈ l → PW R (f a)) →
    (∀ a, a ∈ l → ∀ b, b ∈ l → S a b → ∀ x, x ∈ f a → ∀ y, y ∈ f b → R x y) → PW R (fm f l)
  | [], _, _, _ => True.intro
  | a :: l, h, k, c => pw_ap R _ (pw_fm S R f l h.2 (fun x hx => k x (List.Mem.tail _ hx)) (fun x hx y hy => c x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))) _
    (k a (List.Mem.head _)) (fun x hx y hy => by
      obtain ⟨b, hb, hy⟩ := mem_fm _ _ _ hy
      exact c a (List.Mem.head _) b (List.Mem.tail _ hb) (h.1 b hb) x hx y hy)

theorem pw_rg : ∀ n, PW (fun a b : Nat => a ≠ b) (rg n)
  | 0 => True.intro
  | n + 1 => ⟨fun b hb e => Nat.lt_irrefl n (by
    have k := rg_lt n b hb
    rw [← e] at k
    exact k), pw_rg n⟩

theorem m_one {A : Type} {x y : A} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h => exact nomatch h

theorem pw_one {A : Type} (R : A → A → Prop) (a : A) : PW R [a] := ⟨(fun _ h => nomatch h), True.intro⟩

theorem pw_st (s : St) : PW (fun a b : St => a ≠ b) (stG s) :=
  pw_fm (fun a b : Nat => a ≠ b) _ _ _ (pw_rg _) (fun _ _ => pw_fm (fun a b : Nat => a ≠ b) _ _ _ (pw_rg _) (fun _ _ => pw_fm (fun a b : Nat => a ≠ b) _ _ _ (pw_rg _)
    (fun _ _ => pw_fm (fun a b : Nat => a ≠ b) _ _ _ (pw_rg _) (fun _ _ => pw_one _ _) (fun a _ b _ n x hx y hy e => n (by
      rw [m_one hx, m_one hy] at e
      exact congrArg (fun z : St => z.2.2.2) e)))
    (fun a _ b _ n x hx y hy e => n (by
      obtain ⟨_, _, hx⟩ := mem_fm _ _ _ hx
      obtain ⟨_, _, hy⟩ := mem_fm _ _ _ hy
      rw [m_one hx, m_one hy] at e
      exact congrArg (fun z : St => z.2.2.1) e)))
    (fun a _ b _ n x hx y hy e => n (by
      obtain ⟨_, _, hx⟩ := mem_fm _ _ _ hx
      obtain ⟨_, _, hx⟩ := mem_fm _ _ _ hx
      obtain ⟨_, _, hy⟩ := mem_fm _ _ _ hy
      obtain ⟨_, _, hy⟩ := mem_fm _ _ _ hy
      rw [m_one hx, m_one hy] at e
      exact congrArg (fun z : St => z.2.1) e)))
    (fun a _ b _ n x hx y hy e => n (by
      obtain ⟨_, _, hx⟩ := mem_fm _ _ _ hx
      obtain ⟨_, _, hx⟩ := mem_fm _ _ _ hx
      obtain ⟨_, _, hx⟩ := mem_fm _ _ _ hx
      obtain ⟨_, _, hy⟩ := mem_fm _ _ _ hy
      obtain ⟨_, _, hy⟩ := mem_fm _ _ _ hy
      obtain ⟨_, _, hy⟩ := mem_fm _ _ _ hy
      rw [m_one hx, m_one hy] at e
      exact congrArg (fun z : St => z.1) e))

theorem pw_pls : PW (fun p q => neB p q = true) pls := by
  have k : ∀ (a : Nat × Nat) (l : List (Nat × Nat)), l.all (neB a) = true → ∀ b, b ∈ l → neB a b = true := fun a l => by
    induction l with
    | nil => exact fun _ _ h => nomatch h
    | cons c l ih =>
      intro h b hb
      cases hb with
      | head => exact (and_c h).1
      | tail _ hb => exact ih (and_c h).2 b hb
  exact ⟨k _ _ rfl, k _ _ rfl, k _ _ rfl, k _ _ rfl, k _ _ rfl, k _ _ rfl, True.intro⟩

/-- **the plaquettes of a box are pairwise separated** -/
theorem lg_pw (s : St) (hs : Big s) (σ : St → Nat × Nat → Q) : PW (Sep (nG s)) (Lg s σ) := by
  refine pw_fm (fun a b : St => a ≠ b) _ _ _ (pw_st s) (fun z hz => ?_) (fun z hz z' hz' n x hx y hy => ?_)
  · refine pw_fm (fun p q => neB p q = true) _ _ _ pw_pls (fun _ _ => pw_one _ _) (fun p hp q hq n x hx y hy => ?_)
    rw [m_one hx, m_one hy]
    exact sep_pl s hs z z (stG_in s z hz) (stG_in s z hz) p q hp hq n _ _
  · obtain ⟨p, hp, hx⟩ := mem_fm _ _ _ hx
    obtain ⟨q, hq, hy⟩ := mem_fm _ _ _ hy
    rw [m_one hx, m_one hy]
    cases t : neB p q with
    | true => exact sep_pl s hs z z' (stG_in s z hz) (stG_in s z' hz') p q hp hq t _ _
    | false =>
      have e : p = q := by
        have u : (Nat.beq p.1 q.1 && Nat.beq p.2 q.2) = true := by
          unfold neB at t
          cases w : (Nat.beq p.1 q.1 && Nat.beq p.2 q.2) with
          | true => rfl
          | false =>
            rw [w] at t
            exact Bool.noConfusion t
        obtain ⟨p1, p2⟩ := p
        obtain ⟨q1, q2⟩ := q
        have a : p1 = q1 := Nat.eq_of_beq_eq_true (and_c u).1
        have b : p2 = q2 := Nat.eq_of_beq_eq_true (and_c u).2
        rw [a, b]
      rw [← e]
      exact sep_st s hs z z' (stG_in s z hz) (stG_in s z' hz') p hp n _ _

/-! ## the mean square -/

theorem sq_YL (n : Nat) (β : Q) (hβ : ratO.le ratR.zero β) : ∀ L : List Pq, PW (Sep n) L → (∀ e, e ∈ L → Lt n e ∧ ab ratR ratO e.1 ratR.one) →
    ratO.le (integN SU2 haarSU2 n (mpMul (YL SU2.N β L) (YL SU2.N β L))) (ss (fun _ => ratR.mul β β) L)
  | [], _, _ => by
    refine R2aAbs.leq ratR ratO _ _ ?_
    show integN SU2 haarSU2 n (mpMul (mpC ratR.zero) (mpC ratR.zero)) = ratR.zero
    rw [i_sm]
    generalize integN SU2 haarSU2 n (mpC ratR.zero) = x
    lib_ring
  | e :: L, h, k => by
    obtain ⟨kl, k1⟩ := k e (List.Mem.head _)
    have a : integN SU2 haarSU2 n (mpMul (YL SU2.N β (e :: L)) (YL SU2.N β (e :: L)))
        = integN SU2 haarSU2 n (mpAdd (mpMul (mpMul (mpC (ratR.mul β e.1)) (wE e)) (mpMul (mpC (ratR.mul β e.1)) (wE e)))
          (mpAdd (mpMul (mpC (ratR.add (ratR.mul β e.1) (ratR.mul β e.1))) (mpMul (wE e) (YL SU2.N β L))) (mpMul (YL SU2.N β L) (YL SU2.N β L)))) :=
      integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fun ρ => by
        show evP ρ (mpMul (mpAdd (mpMul (mpC (ratR.mul β e.1)) (wE e)) (YL SU2.N β L)) (mpAdd (mpMul (mpC (ratR.mul β e.1)) (wE e)) (YL SU2.N β L))) = _
        simp only [LinkW.eM, LinkW.eA, evP_C]
        generalize evP ρ (wE e) = x
        generalize evP ρ (YL SU2.N β L) = z
        generalize ratR.mul β e.1 = t
        lib_ring)
    have b : ratO.le (integN SU2 haarSU2 n (mpMul (mpMul (mpC (ratR.mul β e.1)) (wE e)) (mpMul (mpC (ratR.mul β e.1)) (wE e)))) (ratR.mul β β) := by
      refine (int_ab n _ _ (fun c hc uc => ?_)).1
      have v : ab ratR ratO (evC SU2.N (mpMul (mpC (ratR.mul β e.1)) (wE e)) c) β := by
        have v1 : evC SU2.N (mpMul (mpC (ratR.mul β e.1)) (wE e)) c = ratR.mul (ratR.mul β e.1) (re4 (UnitAct.lq c e.2.1) (UnitAct.lq c e.2.2.1) (UnitAct.lq c e.2.2.2.1) (UnitAct.lq c e.2.2.2.2)) := by
          rw [← hc] at kl
          obtain ⟨h1, h2, h3, h4⟩ := kl
          show evP (valOf 8 c) (mpMul (mpC (ratR.mul β e.1)) (wE e)) = _
          rw [LinkW.eM, evP_C]
          exact congrArg _ (UnitAct.wv_lq c uc _ _ _ _ h1 h2 h3 h4)
        rw [v1]
        have v2 := ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self β hβ) k1) (TrBox.re4_ab _ _ _ _ (UnitAct.lq_un c e.2.1 uc) (UnitAct.lq_un c e.2.2.1 uc) (UnitAct.lq_un c e.2.2.2.1 uc) (UnitAct.lq_un c e.2.2.2.2 uc))
        refine ab_le ratR ratO _ _ _ v2 (R2aAbs.leq ratR ratO _ _ ?_)
        lib_ring
      have v3 := ab_mul2 _ _ _ _ v v
      have v4 : evC SU2.N (mpMul (mpMul (mpC (ratR.mul β e.1)) (wE e)) (mpMul (mpC (ratR.mul β e.1)) (wE e))) c
          = ratR.mul (evC SU2.N (mpMul (mpC (ratR.mul β e.1)) (wE e)) c) (evC SU2.N (mpMul (mpC (ratR.mul β e.1)) (wE e)) c) := LinkW.eM (valOf 8 c) _ _
      rw [v4]
      exact v3
    have i := sq_YL n β hβ L h.2 (fun x hx => k x (List.Mem.tail _ hx))
    have q : integN SU2 haarSU2 n (mpAdd (mpMul (mpC (ratR.add (ratR.mul β e.1) (ratR.mul β e.1))) (mpMul (wE e) (YL SU2.N β L))) (mpMul (YL SU2.N β L) (YL SU2.N β L)))
        = integN SU2 haarSU2 n (mpMul (YL SU2.N β L) (YL SU2.N β L)) := by
      rw [i_ad, i_sm, int_cross n β e L h.1]
      generalize ratR.add (ratR.mul β e.1) (ratR.mul β e.1) = t
      generalize integN SU2 haarSU2 n (mpMul (YL SU2.N β L) (YL SU2.N β L)) = x
      lib_ring
    rw [a, i_ad, q]
    exact ratO.add_le_add _ _ _ _ b i

/-- **the mean square of the action** -/
theorem act_sq (s : St) (hs : Big s) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (β : Q) (hβ : ratO.le ratR.zero β) :
    ratO.le (integN SU2 haarSU2 (nG s) (mpMul (YL SU2.N β (Lg s σ)) (YL SU2.N β (Lg s σ)))) (ratR.mul (ratR.mul β β) (KK s)) := by
  refine ratO.le_trans _ _ _ (sq_YL (nG s) β hβ (Lg s σ) (lg_pw s hs σ) (fun e he => ⟨lg_lt s σ e he, ?_⟩)) (R2aAbs.leq ratR ratO _ _ ?_)
  · obtain ⟨z, _, he⟩ := mem_fm _ _ _ he
    obtain ⟨p, _, he⟩ := mem_fm _ _ _ he
    rw [m_one he]
    exact hσ z p
  · unfold Lg KK
    rw [ss_fm]
    refine ss_sc (ratR.mul β β) _ _ (fun z => ?_) _
    rw [ss_fm]
    refine ss_sc (ratR.mul β β) _ _ (fun p => ?_) _
    rw [ss_one]
    lib_ring

end PlaqOrth

#print axioms PlaqOrth.sep_pl
#print axioms PlaqOrth.sep_st
#print axioms PlaqOrth.int_ww
#print axioms PlaqOrth.lg_pw
#print axioms PlaqOrth.sq_YL
#print axioms PlaqOrth.act_sq
