/-
  lib/acc/AccIrrFix.lean — T46 shared library (window-5 request IrrExists, step P2): in k[y]/(G) over finite-field data B
  of characteristic p, if the class Y of x satisfies Y^N = Y for N = |B|^m, then every element w satisfies w^N = w
  (the Frobenius power is additive, fixes the constants by Fermat, and fixes Y).
    fer_all, fer_pow       every c in B satisfies c^|B| = c and c^(|B|^m) = c
    ext_cons, mk_cons      c :: l = c + x l as polynomials
    qred_const_pw          the class of [c^n] is the n-th power of the class of [c]
    fix_list, fix_all      Y^N = Y (N = p^E) and constants fixed  =>  w^N = w for every w
    fix_Q                  Y^(|B|^m) = Y  =>  w^(|B|^m) = w for every w
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIrrQ
import lib.FixSub

namespace LibAccIrrFix
open DetChain LibRing LibKumTower LibKumTowerList LibKumUnits
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open ResEuclid (FieldT)
open PolQuot (Gm QT qred qRing)
open LibAccFFPoly (bField)
open LibAccIrrQ (qred_add qred_mul)

section
variable {R : Type} (K : CRing R)

theorem ext_cons (c : R) (l : List R) : Ext K (c :: l) (addR K [c] (mulR K [K.zero, K.one] l)) := fun i => by
  cases i with
  | zero =>
    show c = coef K (addR K [c] (mulR K [K.zero, K.one] l)) 0
    rw [coef_add]
    show c = K.add c (coef K (addR K (scal K K.zero l) (K.zero :: mulR K [K.one] l)) 0)
    rw [coef_add, coef_scal]
    show c = K.add c (K.add (K.mul K.zero (coef K l 0)) K.zero)
    generalize coef K l 0 = u
    lib_ring
  | succ j =>
    show coef K l j = coef K (addR K [c] (mulR K [K.zero, K.one] l)) (j + 1)
    rw [coef_add]
    show coef K l j = K.add K.zero (coef K (addR K (scal K K.zero l) (K.zero :: mulR K [K.one] l)) (j + 1))
    rw [coef_add, coef_scal]
    show coef K l j = K.add K.zero (K.add (K.mul K.zero (coef K l (j + 1)))
      (coef K (addR K (scal K K.one l) (K.zero :: mulR K [] l)) j))
    rw [coef_add, coef_scal]
    have z : coef K (K.zero :: mulR K [] l) j = K.zero := by
      cases j with
      | zero => rfl
      | succ _ => rfl
    rw [z]
    generalize coef K l j = u
    generalize coef K l (j + 1) = v
    lib_ring

theorem ext_c1 (a b : R) : Ext K (mulR K [a] [b]) [K.mul a b] := fun i => by
  show coef K (addR K (scal K a [b]) (K.zero :: mulR K [] [b])) i = coef K [K.mul a b] i
  rw [coef_add, coef_scal]
  cases i with
  | zero => show K.add (K.mul a b) K.zero = K.mul a b; lib_ring
  | succ j => show K.add (K.mul a (coef K [] j)) (coef K [] j) = coef K [] j; show K.add (K.mul a K.zero) K.zero = K.zero; lib_ring

variable (Z : ZTest K)

theorem mk_cons (c : R) (l : List R) :
    mk K Z (c :: l) = (polRing K Z).add (mk K Z [c]) ((polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z l)) := by
  rw [mk_eq K Z _ _ (ext_cons K c l), HenselDeg.mk_add, HenselDeg.mk_mul]

theorem ext_nil0 : Ext K [] [K.zero] := fun i => by
  cases i with
  | zero => rfl
  | succ _ => rfl

end

section
variable {R : Type} (B : FFData R)

/-- **Fermat for the base field**: c^|B| = c. -/
theorem fer_all (c : R) : pw B.K c (usz B + 1) = c := by
  show B.K.mul (pw B.K c (erase B.dec B.K.zero B.els).length) c = c
  cases B.dec c B.K.zero with
  | isTrue e =>
    rw [e]
    generalize pw B.K B.K.zero (erase B.dec B.K.zero B.els).length = u
    lib_ring
  | isFalse n =>
    rw [B.fer c (mem_erase B.dec B.K.zero n (B.comp c))]
    lib_ring

theorem fer_pow (c : R) : ∀ m, pw B.K c ((usz B + 1) ^ m) = c
  | 0 => by show B.K.mul B.K.one c = c; lib_ring
  | m + 1 => by
    rw [show (usz B + 1) ^ (m + 1) = (usz B + 1) ^ m * (usz B + 1) from rfl, LibEuler.pw_mul_r, fer_pow c m, fer_all]

variable (h : List R)

theorem qred_const_pw (c : R) : ∀ n, qred B.K (bField B) h (mk B.K (bField B).Z [pw B.K c n])
    = pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [c])) n
  | 0 => rfl
  | n + 1 => by
    show qred B.K (bField B) h (mk B.K (bField B).Z [B.K.mul (pw B.K c n) c])
      = (qRing B.K (bField B) h).mul (pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [c])) n)
        (qred B.K (bField B) h (mk B.K (bField B).Z [c]))
    rw [← qred_const_pw c n, ← qred_mul, ← HenselDeg.mk_mul, mk_eq B.K (bField B).Z _ _ (ext_c1 B.K (pw B.K c n) c)]

/-- **the Frobenius power fixes everything** once it fixes the constants and the class of x. -/
theorem fix_list (E : Nat)
    (hc : ∀ c : R, pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [c])) ((B.p1 + 1) ^ E)
      = qred B.K (bField B) h (mk B.K (bField B).Z [c]))
    (hY : pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one])) ((B.p1 + 1) ^ E)
      = qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one])) :
    ∀ l : List R, pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z l)) ((B.p1 + 1) ^ E)
      = qred B.K (bField B) h (mk B.K (bField B).Z l)
  | [] => by
    rw [mk_eq B.K (bField B).Z _ _ (ext_nil0 B.K)]
    exact hc B.K.zero
  | c :: l => by
    rw [mk_cons B.K (bField B).Z c l, qred_add, qred_mul,
      LibFixSub.frob_add_e (qRing B.K (bField B) h) B.p1 B.hp (LibAccFFPoly.hch_q B h) E,
      LibEuler.mul_pw_r, hc c, hY, fix_list E hc hY l]

theorem fix_all (E : Nat)
    (hc : ∀ c : R, pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [c])) ((B.p1 + 1) ^ E)
      = qred B.K (bField B) h (mk B.K (bField B).Z [c]))
    (hY : pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one])) ((B.p1 + 1) ^ E)
      = qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one]))
    (w : QT B.K (bField B) h) : pw (qRing B.K (bField B) h) w ((B.p1 + 1) ^ E) = w := by
  have e : qred B.K (bField B) h (mk B.K (bField B).Z w.1.1) = w := by
    rw [mk_val]; exact Subtype.ext w.2
  rw [← e]
  exact fix_list B h E hc hY _

theorem pow_add_n (q m : Nat) : ∀ n, q ^ (m + n) = q ^ m * q ^ n
  | 0 => by show q ^ m = q ^ m * 1; generalize q ^ m = a; lib_nat
  | n + 1 => by
    show q ^ (m + n) * q = q ^ m * (q ^ n * q)
    rw [pow_add_n q m n]
    generalize q ^ m = a
    generalize q ^ n = b
    lib_nat

theorem pow_pow (a b : Nat) : ∀ m, (a ^ b) ^ m = a ^ (b * m)
  | 0 => rfl
  | m + 1 => by
    show (a ^ b) ^ m * a ^ b = a ^ (b * m + b)
    rw [pow_pow a b m]
    exact (pow_add_n a (b * m) b).symm

/-- **Frobenius fixes everything**: Y^(|B|^m) = Y  =>  w^(|B|^m) = w. -/
theorem fix_Q (m : Nat)
    (hY : pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one])) ((usz B + 1) ^ m)
      = qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one]))
    (w : QT B.K (bField B) h) : pw (qRing B.K (bField B) h) w ((usz B + 1) ^ m) = w := by
  have hQ : usz B + 1 = (B.p1 + 1) ^ B.e := B.hQ
  have hN : (usz B + 1) ^ m = (B.p1 + 1) ^ (B.e * m) := by rw [hQ]; exact pow_pow _ _ m
  rw [hN] at hY ⊢
  refine fix_all B h (B.e * m) (fun c => ?_) hY w
  rw [← qred_const_pw, ← hN, fer_pow]

end

end LibAccIrrFix

#print axioms LibAccIrrFix.ext_cons
#print axioms LibAccIrrFix.ext_c1
#print axioms LibAccIrrFix.mk_cons
#print axioms LibAccIrrFix.ext_nil0
#print axioms LibAccIrrFix.fer_all
#print axioms LibAccIrrFix.fer_pow
#print axioms LibAccIrrFix.qred_const_pw
#print axioms LibAccIrrFix.fix_list
#print axioms LibAccIrrFix.fix_all
#print axioms LibAccIrrFix.pow_add_n
#print axioms LibAccIrrFix.pow_pow
#print axioms LibAccIrrFix.fix_Q
