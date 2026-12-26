/-
  lang/PolQuot — the quotient ring k[y]/(G) for a monic G = h ++ [1] over a field k with a zero test and inverses
  (TowerExists step T1, the residue field F = 𝔽_ℓ[y]/(H̄) as a ring with exact equality, no quotient types).
  Elements are reduced polynomials (red x = x, red = remainder of the division by G, lang/MonicDiv), and the
  operations reduce the polRing operations (found/Mot60).
    coef_len, len_cz, len_trim, len_addR_le, len_negR      coefficients and lengths of lists
    coef_app_len, coef_top    the coefficient of index r + deg b of (b ++ [c]) · G is c
    uniq                      a polynomial with at most r coefficients that is a multiple of G is 0
    red, red_spec, red_len    x = Q·G + red x with red x of at most r coefficients
    red_short                 red x = x when x has at most r coefficients
    Cg, cg_refl, cg_symm, cg_trans, cg_add, cg_mul, cg_neg      congruence modulo G
    red_cg, red_congr         red x ≡ x, and x ≡ y ⇒ red x = red y
    QT, qRing                 the quotient ring of reduced polynomials
    qval_inj                  two elements are equal when their reduced polynomials are equal
  Lean 4 core plus lang/ResEuclid; proofs by hand (lib_ring), no axioms.
-/
import lang.ResEuclid

namespace PolQuot

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl trim cz)
open Found.Mot58 (addR negR scal mulR coef_add coef_scal mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open HenselDeg (mk_add mk_mul)
open ResEuclid (FieldT topNZ topNZ_none topNZ_some mk_nil_ext)

/-! ## congruence modulo G in any commutative ring -/

section
variable {S : Type} (P : CRing S) (G : S)

/-- x ≡ y modulo G. -/
def Cg (x y : S) : Prop := Exists fun s : S => x = P.add y (P.mul s G)

theorem cg_refl (x : S) : Cg P G x x := ⟨P.zero, by lib_ring⟩

theorem cg_symm (x y : S) (h : Cg P G x y) : Cg P G y x := by
  obtain ⟨s, hs⟩ := h
  subst hs
  exact ⟨P.neg s, by lib_ring⟩

theorem cg_trans (x y z : S) (h1 : Cg P G x y) (h2 : Cg P G y z) : Cg P G x z := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  subst hs ht
  exact ⟨P.add s t, by lib_ring⟩

theorem cg_add (x x' y y' : S) (h1 : Cg P G x x') (h2 : Cg P G y y') : Cg P G (P.add x y) (P.add x' y') := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  subst hs ht
  exact ⟨P.add s t, by lib_ring⟩

theorem cg_mul (x x' y y' : S) (h1 : Cg P G x x') (h2 : Cg P G y y') : Cg P G (P.mul x y) (P.mul x' y') := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  subst hs ht
  exact ⟨P.add (P.mul s y') (P.add (P.mul x' t) (P.mul (P.mul s t) G)), by lib_ring⟩

theorem cg_neg (x x' : S) (h : Cg P G x x') : Cg P G (P.neg x) (P.neg x') := by
  obtain ⟨s, hs⟩ := h
  subst hs
  exact ⟨P.neg s, by lib_ring⟩

theorem cg_of_eq (x y : S) (h : x = y) : Cg P G x y := by
  subst h
  exact cg_refl P G x

/-- from x = Q G + d: d ≡ x. -/
theorem cg_of_spec (x Q d : S) (h : x = P.add (P.mul Q G) d) : Cg P G d x := by
  subst h
  exact ⟨P.neg Q, by lib_ring⟩

/-- from x ≡ y: x − y is a multiple of G. -/
theorem diff_of_cg (x y : S) (h : Cg P G x y) : Exists fun s : S => P.add x (P.neg y) = P.mul s G := by
  obtain ⟨s, hs⟩ := h
  subst hs
  exact ⟨s, by lib_ring⟩

theorem eq_of_diff (x y : S) (h : P.add x (P.neg y) = P.zero) : x = y := by
  calc x = P.add (P.add x (P.neg y)) y := by lib_ring
    _ = y := by rw [h]; lib_ring

theorem zero_mul_g (z : S) (h : z = P.mul P.zero G) : z = P.zero := by
  subst h
  lib_ring

end

/-! ## lists -/

section
variable {R : Type} (K : CRing R)

theorem coef_len : ∀ (l : List R) (i : Nat), l.length ≤ i → coef K l i = K.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => coef_len l i (Nat.le_of_succ_le_succ h)

theorem len_cz (isZ : R → Bool) (a : R) : ∀ l : List R, (cz isZ a l).length ≤ l.length + 1
  | [] => by
    cases e : isZ a with
    | true =>
      have t : cz isZ a [] = [] := by
        show (match isZ a with | true => [] | false => [a]) = []
        rw [e]
      rw [t]
      exact Nat.zero_le _
    | false =>
      have t : cz isZ a [] = [a] := by
        show (match isZ a with | true => [] | false => [a]) = [a]
        rw [e]
      rw [t]
      exact Nat.le_refl _
  | _ :: _ => Nat.le_refl _

theorem len_trim (isZ : R → Bool) : ∀ l : List R, (trim isZ l).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => Nat.le_trans (len_cz isZ a (trim isZ l)) (Nat.succ_le_succ (len_trim isZ l))

theorem len_addR_le : ∀ (n : Nat) (a b : List R), a.length ≤ n → b.length ≤ n → (addR K a b).length ≤ n
  | _, [], _, _, hb => hb
  | _, _ :: _, [], ha, _ => ha
  | 0, _ :: _, _ :: _, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | n + 1, _ :: p, _ :: q, ha, hb =>
    Nat.succ_le_succ (len_addR_le n p q (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

theorem len_negR : ∀ l : List R, (negR K l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_negR l)

theorem len_app1 (u : R) : ∀ h : List R, (h ++ [u]).length = h.length + 1
  | [] => rfl
  | _ :: h => congrArg Nat.succ (len_app1 u h)

theorem coef_app_len (u : R) : ∀ h : List R, coef K (h ++ [u]) h.length = u
  | [] => rfl
  | _ :: h => coef_app_len u h

/-- **top coefficient**: the coefficient of index r + deg b of (b ++ [c]) · (h ++ [1]) is c (r = h.length). -/
theorem coef_top (h : List R) (c : R) : ∀ b : List R,
    coef K (mulR K (b ++ [c]) (h ++ [K.one])) (h.length + b.length) = c
  | [] => by
    show coef K (addR K (scal K c (h ++ [K.one])) (K.zero :: mulR K [] (h ++ [K.one]))) h.length = c
    rw [coef_add, coef_scal, coef_app_len K K.one h]
    have z : coef K (K.zero :: mulR K [] (h ++ [K.one])) h.length = K.zero := by
      cases h.length with
      | zero => rfl
      | succ _ => rfl
    rw [z]
    lib_ring
  | x :: b => by
    show coef K (addR K (scal K x (h ++ [K.one])) (K.zero :: mulR K (b ++ [c]) (h ++ [K.one])))
      (h.length + b.length + 1) = c
    rw [coef_add, coef_scal]
    have z : coef K (h ++ [K.one]) (h.length + b.length + 1) = K.zero :=
      coef_len K _ _ (by rw [len_app1]; exact Nat.succ_le_succ (Nat.le_add_right _ _))
    rw [z]
    show K.add (K.mul x K.zero) (coef K (mulR K (b ++ [c]) (h ++ [K.one])) (h.length + b.length)) = c
    rw [coef_top h c b]
    lib_ring

end

/-! ## the quotient ring -/

section
variable {R : Type} (K : CRing R) (F : FieldT K) (h : List R)

/-- the monic modulus G = h ++ [1] in polRing. -/
abbrev Gm : PolT K F.Z := mk K F.Z (h ++ [K.one])

/-- **uniqueness**: a polynomial with at most r = h.length coefficients that is a multiple of G is zero. -/
theorem uniq (z s : PolT K F.Z) (hz : z.1.length ≤ h.length) (he : z = (polRing K F.Z).mul s (Gm K F h)) :
    z = (polRing K F.Z).zero := by
  cases hs : topNZ K F s.1 with
  | none =>
    have s0 : s = (polRing K F.Z).zero := (mk_val K F.Z s).symm.trans (mk_nil_ext K F s.1 (topNZ_none K F s.1 hs))
    rw [s0] at he
    exact zero_mul_g (polRing K F.Z) (Gm K F h) z he
  | some bc =>
    have hS := topNZ_some K F s.1 bc hs
    have e1 : Ext K z.1 (mulR K (bc.1 ++ [bc.2]) (h ++ [K.one])) := by
      have e0 : z.1 = (mk K F.Z (mulR K s.1 (Gm K F h).1)).1 := congrArg Subtype.val he
      rw [e0]
      exact ext_trans K _ _ _ (ext_mk K F.Z _)
        (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_mk K F.Z (h ++ [K.one])) s.1)
          (mul_congr_l K (h ++ [K.one]) s.1 _ hS.2.1))
    have c0 : bc.2 = K.zero := by
      have t := e1 (h.length + bc.1.length)
      rw [coef_top K h bc.2 bc.1, coef_len K z.1 _ (Nat.le_trans hz (Nat.le_add_right _ _))] at t
      exact t.symm
    have c1 : F.Z.isZ bc.2 = true := by rw [c0]; exact F.Z.zero
    have c2 := hS.1
    rw [c1] at c2
    exact nomatch c2

/-- the remainder of the division by G. -/
def red (x : PolT K F.Z) : PolT K F.Z := mk K F.Z (MonicDiv.divM K h x.1).2

theorem red_spec (x : PolT K F.Z) :
    x = (polRing K F.Z).add ((polRing K F.Z).mul (mk K F.Z (MonicDiv.divM K h x.1).1) (Gm K F h)) (red K F h x) := by
  have e : mk K F.Z x.1 = mk K F.Z (addR K (mulR K (MonicDiv.divM K h x.1).1 (h ++ [K.one])) (MonicDiv.divM K h x.1).2) :=
    mk_eq K F.Z _ _ (MonicDiv.divM_ext K h x.1)
  rw [mk_add, mk_mul, mk_val] at e
  exact e

theorem red_len (x : PolT K F.Z) : (red K F h x).1.length ≤ h.length :=
  Nat.le_trans (len_trim F.Z.isZ _) (Nat.le_of_eq (MonicDiv.divM_len K h x.1))

/-- a difference of two short polynomials is short. -/
theorem short_sub (a b : PolT K F.Z) (ha : a.1.length ≤ h.length) (hb : b.1.length ≤ h.length) :
    ((polRing K F.Z).add a ((polRing K F.Z).neg b)).1.length ≤ h.length := by
  have hn : ((polRing K F.Z).neg b).1.length ≤ h.length :=
    Nat.le_trans (len_trim F.Z.isZ _) (Nat.le_trans (Nat.le_of_eq (len_negR K b.1)) hb)
  exact Nat.le_trans (len_trim F.Z.isZ _) (len_addR_le K h.length a.1 _ ha hn)

/-- **congruent polynomials have the same remainder**. -/
theorem red_congr (x y : PolT K F.Z) (hc : Cg (polRing K F.Z) (Gm K F h) x y) : red K F h x = red K F h y := by
  have c1 : Cg (polRing K F.Z) (Gm K F h) (red K F h x) (red K F h y) :=
    cg_trans _ _ _ _ _ (cg_of_spec _ _ _ _ _ (red_spec K F h x))
      (cg_trans _ _ _ _ _ hc (cg_symm _ _ _ _ (cg_of_spec _ _ _ _ _ (red_spec K F h y))))
  obtain ⟨s, hs⟩ := diff_of_cg _ _ _ _ c1
  exact eq_of_diff (polRing K F.Z) _ _
    (uniq K F h _ s (short_sub K F h _ _ (red_len K F h x) (red_len K F h y)) hs)

theorem red_cg (x : PolT K F.Z) : Cg (polRing K F.Z) (Gm K F h) (red K F h x) x :=
  cg_of_spec _ _ _ _ _ (red_spec K F h x)

/-- **a short polynomial is its own remainder**. -/
theorem red_short (x : PolT K F.Z) (hx : x.1.length ≤ h.length) : red K F h x = x := by
  obtain ⟨s, hs⟩ := diff_of_cg _ _ _ _ (red_cg K F h x)
  exact eq_of_diff (polRing K F.Z) _ _ (uniq K F h _ s (short_sub K F h _ _ (red_len K F h x) hx) hs)

theorem red_red (x : PolT K F.Z) : red K F h (red K F h x) = red K F h x :=
  red_short K F h _ (red_len K F h x)

/-- the reduced polynomials. -/
def QT : Type := { x : PolT K F.Z // red K F h x = x }

/-- the class of a polynomial. -/
def qred (x : PolT K F.Z) : QT K F h := ⟨red K F h x, red_red K F h x⟩

theorem qval_inj (a b : QT K F h) (e : a.1 = b.1) : a = b := Subtype.ext e

theorem qred_eq (x y : PolT K F.Z) (hc : Cg (polRing K F.Z) (Gm K F h) x y) : qred K F h x = qred K F h y :=
  Subtype.ext (red_congr K F h x y hc)

theorem cg_val (a : QT K F h) (x : PolT K F.Z) (hx : Cg (polRing K F.Z) (Gm K F h) a.1 x) : qred K F h x = a :=
  Subtype.ext ((red_congr K F h x a.1 (cg_symm _ _ _ _ hx)).trans a.2)

/-- **the quotient ring k[y]/(G)**. -/
def qRing : CRing (QT K F h) where
  add := fun a b => qred K F h ((polRing K F.Z).add a.1 b.1)
  mul := fun a b => qred K F h ((polRing K F.Z).mul a.1 b.1)
  neg := fun a => qred K F h ((polRing K F.Z).neg a.1)
  zero := qred K F h (polRing K F.Z).zero
  one := qred K F h (polRing K F.Z).one
  add_assoc := fun a b c => qred_eq K F h _ _
    (cg_trans _ _ _ _ _ (cg_add _ _ _ _ _ _ (red_cg K F h _) (cg_refl _ _ c.1))
      (cg_trans _ _ _ _ _ (cg_of_eq _ _ _ _ ((polRing K F.Z).add_assoc a.1 b.1 c.1))
        (cg_symm _ _ _ _ (cg_add _ _ _ _ _ _ (cg_refl _ _ a.1) (red_cg K F h _)))))
  add_comm := fun a b => qred_eq K F h _ _ (cg_of_eq _ _ _ _ ((polRing K F.Z).add_comm a.1 b.1))
  zero_add := fun a => cg_val K F h a _
    (cg_symm _ _ _ _ (cg_trans _ _ _ _ _ (cg_add _ _ _ _ _ _ (red_cg K F h _) (cg_refl _ _ a.1))
      (cg_of_eq _ _ _ _ ((polRing K F.Z).zero_add a.1))))
  add_neg := fun a => qred_eq K F h _ _
    (cg_trans _ _ _ _ _ (cg_add _ _ _ _ _ _ (cg_refl _ _ a.1) (red_cg K F h _))
      (cg_of_eq _ _ _ _ ((polRing K F.Z).add_neg a.1)))
  mul_assoc := fun a b c => qred_eq K F h _ _
    (cg_trans _ _ _ _ _ (cg_mul _ _ _ _ _ _ (red_cg K F h _) (cg_refl _ _ c.1))
      (cg_trans _ _ _ _ _ (cg_of_eq _ _ _ _ ((polRing K F.Z).mul_assoc a.1 b.1 c.1))
        (cg_symm _ _ _ _ (cg_mul _ _ _ _ _ _ (cg_refl _ _ a.1) (red_cg K F h _)))))
  mul_comm := fun a b => qred_eq K F h _ _ (cg_of_eq _ _ _ _ ((polRing K F.Z).mul_comm a.1 b.1))
  one_mul := fun a => cg_val K F h a _
    (cg_symm _ _ _ _ (cg_trans _ _ _ _ _ (cg_mul _ _ _ _ _ _ (red_cg K F h _) (cg_refl _ _ a.1))
      (cg_of_eq _ _ _ _ ((polRing K F.Z).one_mul a.1))))
  distrib := fun a b c => qred_eq K F h _ _
    (cg_trans _ _ _ _ _ (cg_mul _ _ _ _ _ _ (cg_refl _ _ a.1) (red_cg K F h _))
      (cg_trans _ _ _ _ _ (cg_of_eq _ _ _ _ ((polRing K F.Z).distrib a.1 b.1 c.1))
        (cg_symm _ _ _ _ (cg_add _ _ _ _ _ _ (red_cg K F h _) (red_cg K F h _)))))

end

end PolQuot

#print axioms PolQuot.cg_refl
#print axioms PolQuot.cg_symm
#print axioms PolQuot.cg_trans
#print axioms PolQuot.cg_add
#print axioms PolQuot.cg_mul
#print axioms PolQuot.cg_neg
#print axioms PolQuot.cg_of_eq
#print axioms PolQuot.cg_of_spec
#print axioms PolQuot.diff_of_cg
#print axioms PolQuot.eq_of_diff
#print axioms PolQuot.zero_mul_g
#print axioms PolQuot.coef_len
#print axioms PolQuot.len_cz
#print axioms PolQuot.len_trim
#print axioms PolQuot.len_addR_le
#print axioms PolQuot.len_negR
#print axioms PolQuot.len_app1
#print axioms PolQuot.coef_app_len
#print axioms PolQuot.coef_top
#print axioms PolQuot.uniq
#print axioms PolQuot.red_spec
#print axioms PolQuot.red_len
#print axioms PolQuot.short_sub
#print axioms PolQuot.red_congr
#print axioms PolQuot.red_cg
#print axioms PolQuot.red_short
#print axioms PolQuot.red_red
#print axioms PolQuot.qval_inj
#print axioms PolQuot.qred_eq
#print axioms PolQuot.cg_val
#print axioms PolQuot.qRing
