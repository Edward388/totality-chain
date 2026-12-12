/-
  lang/ResField — for an irreducible monic G = h ++ [1] over a field k (zero test and inverses), the quotient ring
  k[y]/(G) of lang/PolQuot is again a field with a zero test and inverses (TowerExists step T1: the residue field
  F = 𝔽_ℓ[y]/(H̄) as a ResEuclid.FieldT, so that Bezout pairs over F[x] are computed by ResEuclid.xg).
  The inverse of a nonzero class q is computed, without choice: (a, b, d) = xg q G gives a q + b G = d, and d is
  a nonzero constant [c] (d divides G, G is irreducible, and d does not divide q unless q = 0), so a c⁻¹ is the inverse.
    Irr                 every factorisation e s = G has a unit factor
    coef_topg           the coefficient of index deg h + deg b of (b ++ [c]) · (h ++ [u]) is c u
    nz_mul              c ≠ 0 (by the test) and c' invertible ⇒ c c' ≠ 0
    one_zero_triv       if 1 = 0 in k every polynomial is 0
    unit_const          a polynomial unit has a single coefficient
    alg_inv             a q + b G = d and C d = 1 ⇒ (a C) q ≡ 1 modulo G
    isNil, qTest        the zero test of the quotient (empty reduced list)
    qInv, qinv_mul      the inverse and its law
    resField            k[y]/(G) as a FieldT
  Lean 4 core plus lang/PolQuot; proofs by hand (lib_ring), no axioms.
-/
import lang.PolQuot

namespace ResField

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl trim coef_trim)
open Found.Mot58 (addR negR scal mulR coef_add coef_scal mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open HenselDeg (mk_add mk_mul mk_cmul)
open ResEuclid (FieldT topNZ topNZ_none topNZ_some mk_nil_ext xg xg_bezout xg_dvd)
open PolQuot (Cg cg_refl cg_symm cg_trans cg_mul cg_of_eq Gm uniq red red_len red_short red_cg qred qred_eq QT qRing
  coef_len coef_app_len)

/-- (a C) q ≡ 1 modulo G from a q + b G = d and C d = 1. -/
theorem alg_inv {S : Type} (P : CRing S) (G a q b d C : S) (hb : P.add (P.mul a q) (P.mul b G) = d)
    (hc : P.mul C d = P.one) : Cg P G (P.mul (P.mul a C) q) P.one := by
  subst hb
  exact ⟨P.neg (P.mul C b), by rw [← hc]; lib_ring⟩

theorem alg_unit_left {S : Type} (P : CRing S) (G d u v w u' : S) (hv : G = P.mul d v) (hw : P.mul v w = P.one)
    (hu : u = P.mul d u') : u = P.mul (P.mul w u') G := by
  subst hv hu
  calc P.mul d u' = P.mul (P.mul v w) (P.mul d u') := by rw [hw]; lib_ring
    _ = _ := by lib_ring

theorem alg_zero_one {S : Type} (P : CRing S) (d w : S) (hd : d = P.zero) (hw : P.mul d w = P.one) :
    P.zero = P.one := by
  rw [← hw, hd]
  lib_ring

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- c ≠ 0 by the test and ic c' = 1 ⇒ c c' ≠ 0 (as: c c' = 0 is impossible). -/
theorem nz_mul (c c' ic : R) (hc : F.Z.isZ c = false) (h1 : K.mul ic c' = K.one) (h2 : K.mul c c' = K.zero) : False := by
  have e : c = K.zero := by
    calc c = K.mul c (K.mul ic c') := by rw [h1]; lib_ring
      _ = K.mul (K.mul c c') ic := by lib_ring
      _ = K.zero := by rw [h2]; lib_ring
  have t : F.Z.isZ c = true := by rw [e]; exact F.Z.zero
  rw [t] at hc
  exact nomatch hc

/-- the coefficient of index deg h + deg b of (b ++ [c]) · (h ++ [u]) is c u. -/
theorem coef_topg (h : List R) (u c : R) : ∀ b : List R,
    coef K (mulR K (b ++ [c]) (h ++ [u])) (h.length + b.length) = K.mul c u
  | [] => by
    show coef K (addR K (scal K c (h ++ [u])) (K.zero :: mulR K [] (h ++ [u]))) h.length = K.mul c u
    rw [coef_add, coef_scal, coef_app_len K u h]
    have z : coef K (K.zero :: mulR K [] (h ++ [u])) h.length = K.zero := by
      cases h.length with
      | zero => rfl
      | succ _ => rfl
    rw [z]
    lib_ring
  | x :: b => by
    show coef K (addR K (scal K x (h ++ [u])) (K.zero :: mulR K (b ++ [c]) (h ++ [u])))
      (h.length + b.length + 1) = K.mul c u
    rw [coef_add, coef_scal]
    have z : coef K (h ++ [u]) (h.length + b.length + 1) = K.zero :=
      coef_len K _ _ (by rw [PolQuot.len_app1]; exact Nat.succ_le_succ (Nat.le_add_right _ _))
    rw [z]
    show K.add (K.mul x K.zero) (coef K (mulR K (b ++ [c]) (h ++ [u])) (h.length + b.length)) = K.mul c u
    rw [coef_topg h u c b]
    lib_ring

/-- if 1 = 0 in polRing then every polynomial is 0. -/
theorem one_zero_triv (h01 : (polRing K F.Z).zero = (polRing K F.Z).one) (x : PolT K F.Z) : x = (polRing K F.Z).zero := by
  have e1 : K.zero = K.one := by
    have t := congrArg (fun y : PolT K F.Z => coef K y.1 0) h01
    have t2 : coef K (mk K F.Z [K.one]).1 0 = K.one := ext_mk K F.Z [K.one] 0
    exact t.trans t2
  have hx : Ext K x.1 [] := fun i => by
    show coef K x.1 i = K.zero
    calc coef K x.1 i = K.mul K.one (coef K x.1 i) := (K.one_mul _).symm
      _ = K.mul K.zero (coef K x.1 i) := by rw [e1]
      _ = K.zero := by lib_ring
  exact (mk_val K F.Z x).symm.trans (mk_nil_ext K F x.1 hx)

/-- **a polynomial unit has a single coefficient**. -/
theorem unit_const (d w : PolT K F.Z) (hw : (polRing K F.Z).mul d w = (polRing K F.Z).one) (bc : List R × R)
    (hd : topNZ K F d.1 = some bc) : bc.1 = [] := by
  have hS := topNZ_some K F d.1 bc hd
  cases hw' : topNZ K F w.1 with
  | none =>
    have w0 : w = (polRing K F.Z).zero := (mk_val K F.Z w).symm.trans (mk_nil_ext K F w.1 (topNZ_none K F w.1 hw'))
    have h01 : (polRing K F.Z).zero = (polRing K F.Z).one := by
      rw [← hw, w0]; lib_ring
    have d0 := one_zero_triv K F h01 d
    have c0 : bc.2 = K.zero := by
      have t := hS.2.1 bc.1.length
      rw [d0] at t
      have t2 : coef K (bc.1 ++ [bc.2]) bc.1.length = bc.2 := coef_app_len K bc.2 bc.1
      rw [t2] at t
      exact t.symm
    have c1 : F.Z.isZ bc.2 = true := by rw [c0]; exact F.Z.zero
    have c2 := hS.1
    rw [c1] at c2
    exact nomatch c2
  | some bc' =>
    have hS' := topNZ_some K F w.1 bc' hw'
    have e1 : Ext K ((polRing K F.Z).mul d w).1 (mulR K (bc.1 ++ [bc.2]) (bc'.1 ++ [bc'.2])) :=
      ext_trans K _ _ _ (ext_mk K F.Z _)
        (ext_trans K _ _ _ (mul_congr_r K _ _ hS'.2.1 d.1) (mul_congr_l K _ d.1 _ hS.2.1))
    rw [hw] at e1
    have e2 : Ext K [K.one] (mulR K (bc.1 ++ [bc.2]) (bc'.1 ++ [bc'.2])) :=
      ext_trans K _ _ _ (ext_symm K _ _ (ext_mk K F.Z [K.one])) e1
    cases hb : bc.1 with
    | nil => rfl
    | cons x t =>
      have t3 := e2 (bc'.1.length + bc.1.length)
      have t4 : coef K (mulR K (bc.1 ++ [bc.2]) (bc'.1 ++ [bc'.2])) (bc'.1.length + bc.1.length) = K.mul bc.2 bc'.2 :=
        coef_topg K bc'.1 bc'.2 bc.2 bc.1
      rw [t4] at t3
      rw [hb] at t3
      exact False.elim (nz_mul K F bc.2 bc'.2 (F.inv bc'.2) hS.1 (F.inv_mul bc'.2 hS'.1) t3.symm)

variable (h : List R)

/-- every factorisation of G has a unit factor. -/
def Irr : Prop :=
  ∀ e s : PolT K F.Z, (polRing K F.Z).mul e s = Gm K F h →
    (Exists fun w : PolT K F.Z => (polRing K F.Z).mul e w = (polRing K F.Z).one) ∨
    (Exists fun w : PolT K F.Z => (polRing K F.Z).mul s w = (polRing K F.Z).one)

/-- the empty-list test. -/
def isNil : List R → Bool
  | [] => true
  | _ :: _ => false

/-- the zero test of the quotient. -/
def qIsZ (q : QT K F h) : Bool := isNil q.1.1

theorem qzero_val : (qRing K F h).zero.1 = (polRing K F.Z).zero :=
  red_short K F h (polRing K F.Z).zero (Nat.zero_le _)

theorem qIsZ_sound (q : QT K F h) (hq : qIsZ K F h q = true) : q = (qRing K F h).zero := by
  apply Subtype.ext
  rw [qzero_val]
  apply Subtype.ext
  cases e : q.1.1 with
  | nil => rfl
  | cons x t =>
    have hq' : isNil q.1.1 = true := hq
    rw [e] at hq'
    exact nomatch hq'

theorem qIsZ_zero : qIsZ K F h (qRing K F h).zero = true := by
  show isNil (qRing K F h).zero.1.1 = true
  rw [qzero_val]
  rfl

/-- the zero test as a ZTest. -/
def qTest : ZTest (qRing K F h) where
  isZ := qIsZ K F h
  sound := qIsZ_sound K F h
  zero := qIsZ_zero K F h

/-- the inverse from the Bezout coefficient a and the constant d = [c]. -/
def qInvS (a : PolT K F.Z) : Option (List R × R) → QT K F h
  | some bc => qred K F h ((polRing K F.Z).mul a (mk K F.Z [F.inv bc.2]))
  | none => (qRing K F h).zero

/-- the inverse of a class. -/
def qInv (q : QT K F h) : QT K F h :=
  qInvS K F h (xg K F (h.length + 1) q.1.1 (h ++ [K.one])).1 (topNZ K F (xg K F (h.length + 1) q.1.1 (h ++ [K.one])).2.2.1)

/-- **the inverse law** for a nonzero class, when G is irreducible. -/
theorem qinv_mul (hI : Irr K F h) (q : QT K F h) (hq : qIsZ K F h q = false) :
    (qRing K F h).mul (qInv K F h q) q = (qRing K F h).one := by
  have hB := xg_bezout K F (h.length + 1) q.1.1 (h ++ [K.one])
  rw [mk_val] at hB
  have hD := xg_dvd K F (h.length + 1) q.1.1 (h ++ [K.one]) (Nat.le_of_eq (PolQuot.len_app1 K.one h))
  obtain ⟨u, v, hu, hv⟩ := hD
  rw [mk_val] at hu
  -- q is not a multiple of G
  have qnz : q.1 = (polRing K F.Z).zero → False := fun e => by
    have t : qIsZ K F h q = true := by
      show isNil q.1.1 = true
      rw [e]
      rfl
    rw [t] at hq
    exact nomatch hq
  have qshort : q.1.1.length ≤ h.length := by
    have t := red_len K F h q.1
    rw [q.2] at t
    exact t
  cases hI _ _ hv.symm with
  | inr hvu =>
    obtain ⟨w, hw⟩ := hvu
    exact False.elim (qnz (uniq K F h q.1 _ qshort
      (alg_unit_left (polRing K F.Z) (Gm K F h) _ q.1 v w u hv hw hu)))
  | inl hdu =>
    obtain ⟨w, hw⟩ := hdu
    show (qRing K F h).mul (qInvS K F h (xg K F (h.length + 1) q.1.1 (h ++ [K.one])).1
      (topNZ K F (xg K F (h.length + 1) q.1.1 (h ++ [K.one])).2.2.1)) q = (qRing K F h).one
    cases ht : topNZ K F (xg K F (h.length + 1) q.1.1 (h ++ [K.one])).2.2.1 with
    | none =>
      have d0 := (mk_val K F.Z _).symm.trans (mk_nil_ext K F _ (topNZ_none K F _ ht))
      exact False.elim (qnz (one_zero_triv K F (alg_zero_one (polRing K F.Z) _ w d0 hw) q.1))
    | some bc =>
      have hb1 := unit_const K F _ w hw bc ht
      have hS := topNZ_some K F _ bc ht
      have hd1 : (xg K F (h.length + 1) q.1.1 (h ++ [K.one])).2.2 = mk K F.Z [bc.2] := by
        have t := hS.2.1
        rw [hb1] at t
        exact (mk_val K F.Z _).symm.trans (mk_eq K F.Z _ _ t)
      have hc : (polRing K F.Z).mul (mk K F.Z [F.inv bc.2]) (xg K F (h.length + 1) q.1.1 (h ++ [K.one])).2.2
          = (polRing K F.Z).one := by
        rw [hd1, ← mk_cmul, F.inv_mul bc.2 hS.1]
        rfl
      exact qred_eq K F h _ _
        (cg_trans _ _ _ _ _ (cg_mul _ _ _ _ _ _ (red_cg K F h _) (cg_refl _ _ q.1))
          (alg_inv (polRing K F.Z) (Gm K F h) _ q.1 _ _ _ hB hc))

/-- **k[y]/(G) is a field** (zero test and inverses) for irreducible G. -/
def resField (hI : Irr K F h) : FieldT (qRing K F h) where
  Z := qTest K F h
  inv := qInv K F h
  inv_mul := qinv_mul K F h hI

end

end ResField

#print axioms ResField.alg_inv
#print axioms ResField.alg_unit_left
#print axioms ResField.alg_zero_one
#print axioms ResField.nz_mul
#print axioms ResField.coef_topg
#print axioms ResField.one_zero_triv
#print axioms ResField.unit_const
#print axioms ResField.qzero_val
#print axioms ResField.qIsZ_sound
#print axioms ResField.qIsZ_zero
#print axioms ResField.qTest
#print axioms ResField.qinv_mul
#print axioms ResField.resField
