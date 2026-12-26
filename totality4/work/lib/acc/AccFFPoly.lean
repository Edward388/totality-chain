/-
  lib/acc/AccFFPoly.lean — T46 shared library (window-5 request TLA9f, step 5): the quotient F[y]/(h ++ [1]) of a finite
  field F (given as finite-field data B) by an irreducible monic polynomial, as finite-field data with one fixed carrier
  type (lists of coefficients). bField: the field structure of B (zero test, inverse x^(|U|-1)); ffPoly B h hI hh:
  FFData on PolQuot.QT with characteristic that of B and (|B|)^|h| elements (ffPoly_spec). The field laws come from
  agent1's lang/ResField (inverses by the extended Euclid algorithm), the element list from AccQElems, Fermat from
  AccFinFermat.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccQElems
import lib.acc.AccFinFermat
import lang.ResField
import lib.MuEll

namespace LibAccFFPoly
open DetChain LibRing LibKumUnits LibKumTower LibKumTowerList LibMuEll
open Found.Mot57 (coef Ext trim cz)
open Found.Mot58 (addR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open ResEuclid (FieldT)
open PolQuot (Gm red red_len red_short QT qred qRing qred_eq red_cg cg_add cg_trans cg_of_eq cg_symm)

/-- decidable equality of lists from decidable equality of entries. -/
def decL {R : Type} (d : DecidableEq R) : (l m : List R) → Decidable (l = m)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => (nomatch e))
  | _ :: _, [] => isFalse (fun e => (nomatch e))
  | a :: l, b :: m =>
    match d a b with
    | isFalse n => isFalse (fun e => n (List.cons.inj e).1)
    | isTrue e1 =>
      match decL d l m with
      | isFalse n => isFalse (fun e => n (List.cons.inj e).2)
      | isTrue e2 => isTrue (by rw [e1, e2])

/-- a field with zero test and inverses has no zero divisors. -/
theorem nozd_of_field {S : Type} (P : CRing S) (F : FieldT P) : NoZD P := fun a b hab => by
  cases e : F.Z.isZ a with
  | true => exact Or.inl (F.Z.sound a e)
  | false =>
    refine Or.inr ?_
    have h1 := F.inv_mul a e
    have h2 : b = P.mul (F.inv a) (P.mul a b) := by
      have : P.mul (F.inv a) (P.mul a b) = P.mul (P.mul (F.inv a) a) b := by lib_ring
      rw [this, h1]; lib_ring
    rw [h2, hab]; exact mul_zero P _

section
variable {R : Type} (B : FFData R)

theorem dec_self : @decide (B.K.zero = B.K.zero) (B.dec B.K.zero B.K.zero) = true := by
  cases e : B.dec B.K.zero B.K.zero with
  | isTrue _ => rfl
  | isFalse n => exact absurd rfl n

/-- the zero test of B. -/
def zt : ZTest B.K where
  isZ := fun a => @decide (a = B.K.zero) (B.dec a B.K.zero)
  sound := fun _ h => dec_t B.dec h
  zero := dec_self B

theorem usz_pos : ∃ n, usz B = n + 1 := by
  have hm : B.K.one ∈ erase B.dec B.K.zero B.els := mem_erase B.dec B.K.zero B.one_ne (B.comp _)
  show ∃ n, (erase B.dec B.K.zero B.els).length = n + 1
  generalize erase B.dec B.K.zero B.els = U at hm
  cases U with
  | nil => exact absurd hm List.not_mem_nil
  | cons _ U => exact ⟨U.length, rfl⟩

/-- the inverse x^(|U| - 1). -/
def binv (a : R) : R := pw B.K a (usz B - 1)

theorem binv_mul (a : R) (h : (zt B).isZ a = false) : B.K.mul (binv B a) a = B.K.one := by
  have ha : a ≠ B.K.zero := dec_f B.dec h
  have hf := fer_FD B a ha
  obtain ⟨n, hn⟩ := usz_pos B
  unfold binv
  rw [hn]
  rw [hn] at hf
  exact hf

/-- **The field structure of finite-field data.** -/
def bField : FieldT B.K where
  Z := zt B
  inv := binv B
  inv_mul := binv_mul B

variable (h : List R)

/-- decidable equality of the quotient. -/
def decQ : DecidableEq (QT B.K (bField B) h) := fun a b =>
  match decL B.dec a.1.1 b.1.1 with
  | isTrue e => isTrue (Subtype.ext (Subtype.ext e))
  | isFalse n => isFalse (fun e => n (congrArg (fun x : QT B.K (bField B) h => x.1.1) e))

/-- the element list of the quotient. -/
def qEls : List (QT B.K (bField B) h) := LibAccQElems.qmap B.K (bField B) h (LibAccQElems.vecs B.els h.length)

theorem one_isZ : (bField B).Z.isZ B.K.one = false := by
  cases e : (bField B).Z.isZ B.K.one with
  | false => rfl
  | true => exact absurd ((bField B).Z.sound _ e) B.one_ne

theorem one_ne_q (hh : 1 ≤ h.length) : (qRing B.K (bField B) h).one ≠ (qRing B.K (bField B) h).zero := fun e => by
  have hv : (mk B.K (bField B).Z [B.K.one]).1 = [B.K.one] := by
    show (match (bField B).Z.isZ B.K.one with | true => [] | false => [B.K.one]) = [B.K.one]
    rw [one_isZ B]
  have h1 : (qred B.K (bField B) h (polRing B.K (bField B).Z).one).1 = (polRing B.K (bField B).Z).one :=
    red_short B.K (bField B) h _ (by show (mk B.K (bField B).Z [B.K.one]).1.length ≤ h.length; rw [hv]; exact hh)
  have h0 : (qred B.K (bField B) h (polRing B.K (bField B).Z).zero).1 = (polRing B.K (bField B).Z).zero :=
    red_short B.K (bField B) h _ (Nat.zero_le _)
  have e1 : (qred B.K (bField B) h (polRing B.K (bField B).Z).one).1.1 =
      (qred B.K (bField B) h (polRing B.K (bField B).Z).zero).1.1 := congrArg (fun x : QT B.K (bField B) h => x.1.1) e
  have e2 : (polRing B.K (bField B).Z).one.1 = (polRing B.K (bField B).Z).zero.1 :=
    (congrArg Subtype.val h1).symm.trans (e1.trans (congrArg Subtype.val h0))
  have e3 : [B.K.one] = ([] : List R) := hv.symm.trans e2
  exact (nomatch e3)

theorem mk_zero1 : mk B.K (bField B).Z [B.K.zero] = (polRing B.K (bField B).Z).zero := Subtype.ext (by
  show (match (bField B).Z.isZ B.K.zero with | true => [] | false => [B.K.zero]) = []
  rw [(bField B).Z.zero])

theorem castN_q : ∀ n, castN (qRing B.K (bField B) h) n = qred B.K (bField B) h (mk B.K (bField B).Z [castN B.K n])
  | 0 => by
    show qred B.K (bField B) h (polRing B.K (bField B).Z).zero = qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero])
    rw [mk_zero1]
  | n + 1 => by
    show qred B.K (bField B) h ((polRing B.K (bField B).Z).add (qred B.K (bField B) h (polRing B.K (bField B).Z).one).1
        (castN (qRing B.K (bField B) h) n).1) = qred B.K (bField B) h (mk B.K (bField B).Z [B.K.add B.K.one (castN B.K n)])
    rw [castN_q n]
    apply qred_eq
    refine cg_trans _ _ _ _ _ (cg_add _ _ _ _ _ _ (red_cg B.K (bField B) h _) (red_cg B.K (bField B) h _)) ?_
    apply cg_of_eq
    show (polRing B.K (bField B).Z).add (mk B.K (bField B).Z [B.K.one]) (mk B.K (bField B).Z [castN B.K n]) =
      mk B.K (bField B).Z (addR B.K [B.K.one] [castN B.K n])
    rw [HenselDeg.mk_add]

theorem hch_q : castN (qRing B.K (bField B) h) (B.p1 + 1) = (qRing B.K (bField B) h).zero := by
  rw [castN_q, B.hch, mk_zero1]; rfl

theorem len_q : len (LibAccQElems.qmap B.K (bField B) h (LibAccQElems.vecs B.els h.length)) = (usz B + 1) ^ h.length := by
  have hq := (LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).2.2
  rw [hq, LibAccFinFermat.len_eq]
  have hu : (erase B.dec B.K.zero B.els).length + 1 = B.els.length := len_units B
  show B.els.length ^ h.length = ((erase B.dec B.K.zero B.els).length + 1) ^ h.length
  rw [hu]

/-- **The quotient field as finite-field data.** -/
def ffPoly (hI : ResField.Irr B.K (bField B) h) (hh : 1 ≤ h.length) : FFData (QT B.K (bField B) h) where
  K := qRing B.K (bField B) h
  dec := decQ B h
  els := qEls B h
  comp := (LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).1
  dist := (LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).2.1
  nozd := nozd_of_field _ (ResField.resField B.K (bField B) h hI)
  one_ne := one_ne_q B h hh
  fer := LibAccFinFermat.fin_fermat _ (decQ B h) (qEls B h) (LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).1
    (LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).2.1 (nozd_of_field _ (ResField.resField B.K (bField B) h hI))
    (one_ne_q B h hh)
  p1 := B.p1
  hp := B.hp
  hch := hch_q B h
  e := B.e * h.length
  hQ := by
    have h1 := len_erase (decQ B h) (qRing B.K (bField B) h).zero
      ((LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).1 _)
      (LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).2.1
    rw [len_q] at h1
    have hb : usz B + 1 = (B.p1 + 1) ^ B.e := B.hQ
    show (erase (decQ B h) (qRing B.K (bField B) h).zero
      (LibAccQElems.qmap B.K (bField B) h (LibAccQElems.vecs B.els h.length))).length + 1 = (B.p1 + 1) ^ (B.e * h.length)
    rw [← LibAccFinFermat.len_eq, h1, hb, pow_pow]

/-- **Size and characteristic of the quotient field.** -/
theorem ffPoly_spec (hI : ResField.Irr B.K (bField B) h) (hh : 1 ≤ h.length) :
    (ffPoly B h hI hh).p1 = B.p1 ∧ usz (ffPoly B h hI hh) + 1 = (usz B + 1) ^ h.length := by
  refine ⟨rfl, ?_⟩
  have h1 := len_erase (decQ B h) (qRing B.K (bField B) h).zero
    ((LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).1 _)
    (LibAccQElems.q_elems B.K (bField B) h B.els B.comp B.dist).2.1
  rw [len_q] at h1
  show (erase (decQ B h) (qRing B.K (bField B) h).zero
    (LibAccQElems.qmap B.K (bField B) h (LibAccQElems.vecs B.els h.length))).length + 1 = (usz B + 1) ^ h.length
  rw [← LibAccFinFermat.len_eq]; exact h1
end

end LibAccFFPoly

#print axioms LibAccFFPoly.ffPoly_spec
#print axioms LibAccFFPoly.ffPoly
#print axioms LibAccFFPoly.nozd_of_field
#print axioms LibAccFFPoly.dec_self
#print axioms LibAccFFPoly.usz_pos
#print axioms LibAccFFPoly.binv_mul
#print axioms LibAccFFPoly.one_isZ
#print axioms LibAccFFPoly.one_ne_q
#print axioms LibAccFFPoly.mk_zero1
#print axioms LibAccFFPoly.castN_q
#print axioms LibAccFFPoly.hch_q
#print axioms LibAccFFPoly.len_q
