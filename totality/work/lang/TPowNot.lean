/-
  lang/TPowNot — small powers of t = φ(θ) are not multiples of ℓ in the layer ℤ[y]/(G) (LGL P2d-0, T4, K7c,
  MG9d-3b-1, toward the valuation bound "t^c ∈ ℓ^M R ⇒ c ≥ e M" and the root dichotomy of Tower.galois). For
  G = g ++ [1] and ℓ = l′ + 2:
      a polynomial P of length ≤ deg G with some coefficient 1 is not ι(ℓ)·a                       (not_mul_l)
  (both sides are reduced; compare that coefficient: 1 = ℓ c has no solution), and for φ monic of degree f with
  r f < deg G the class of φ^r is the reduced monic polynomial φ^r (lang/MonicD), so
      t^r = ι(ℓ)·a  is impossible                                                                  (pow_not)
    not_mul_l, lpow, lpow_monic, pw_class, len_snoc, pow_not
  Lean 4 core plus lang/ScalarQ and lang/MonicD; proofs by hand, no axioms.
-/
import lang.ScalarQ
import lang.MonicD
import lib.RingTac

namespace TPowNot

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext)
open Found.Mot58 (scal mulR coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq ext_mk)
open PolQuotZ (QT qRing qred red red_short)
open AdjRootZ (iota qred_mul)
open LocDich (intZT)
open MonicD (MonicD)

/-- **a reduced polynomial with a coefficient 1 is not a multiple of ℓ.** -/
theorem not_mul_l (g : List Int) (l' : Nat) (P : List Int) (hP : P.length ≤ g.length) (k : Nat)
    (hk : coef intR P k = intR.one) (a : QT intR intZT g)
    (h : qred intR intZT g (mk intR intZT P)
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) a) : False := by
  rw [ScalarQ.mul_iota] at h
  have e := congrArg Subtype.val h
  rw [show (qred intR intZT g (mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1))).1
    = red intR intZT g (mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1)) from rfl, ScalarQ.red_scal] at e
  have e1 : red intR intZT g (mk intR intZT P) = mk intR intZT P :=
    red_short intR intZT g _ (Nat.le_trans (PolQuot.len_trim _ _) hP)
  have e2 : mk intR intZT P = mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1) := e1.symm.trans e
  have e3 := ext_mk intR intZT P k
  have e4 := ext_mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1) k
  rw [coef_scal] at e4
  have e5 : coef intR (mk intR intZT P).1 k = coef intR (mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1)).1 k :=
    congrArg (fun p : PolT intR intZT => coef intR p.1 k) e2
  exact ScalarQ.int_one_ne l' _ ((hk.symm.trans e3.symm).trans (e5.trans e4))

/-- φ^r as a coefficient list. -/
def lpow (φ : List Int) : Nat → List Int
  | 0 => [intR.one]
  | r + 1 => mulR intR (lpow φ r) φ

theorem lpow_monic (φ : List Int) (f : Nat) (hφ : MonicD intR φ f) : ∀ r : Nat, MonicD intR (lpow φ r) (r * f)
  | 0 => by
    rw [Nat.zero_mul]
    exact MonicD.one_monic intR
  | r + 1 => by
    rw [Nat.succ_mul]
    exact MonicD.mul_monic intR φ f hφ (r * f) (lpow φ r) (lpow_monic φ f hφ r)

/-- the class of φ raised to r is the class of the list φ^r. -/
theorem pw_class (g φ : List Int) : ∀ r : Nat,
    pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) r = qred intR intZT g (mk intR intZT (lpow φ r))
  | 0 => rfl
  | r + 1 => by
    show (qRing intR intZT g).mul (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) r)
        (qred intR intZT g (mk intR intZT φ))
      = qred intR intZT g (mk intR intZT (mulR intR (lpow φ r) φ))
    rw [pw_class g φ r, ← qred_mul intR intZT g, ← HenselDeg.mk_mul intR intZT]

theorem len_snoc {A : Type} (x : A) : ∀ l : List A, (l ++ [x]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_snoc x l)

/-- **t^r is not a multiple of ℓ when r · deg φ < deg G.** -/
theorem pow_not (g : List Int) (l' : Nat) (φ : List Int) (f : Nat) (hφ : MonicD intR φ f) (r : Nat)
    (hr : r * f + 1 ≤ g.length) (a : QT intR intZT g)
    (h : pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) r
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) a) : False := by
  rw [pw_class] at h
  have hm := lpow_monic φ f hφ r
  have hs := MonicD.monic_split intR (r * f) (lpow φ r) hm
  have hP : (MonicD.firstN intR (lpow φ r) (r * f) ++ [intR.one]).length ≤ g.length := by
    rw [len_snoc, MonicD.len_firstN]
    exact hr
  exact not_mul_l g l' _ hP (r * f) ((hs (r * f)).symm.trans hm.1) a
    ((congrArg (qred intR intZT g) (mk_eq intR intZT _ _ hs)).symm.trans h)

end TPowNot

#print axioms TPowNot.not_mul_l
#print axioms TPowNot.lpow_monic
#print axioms TPowNot.pw_class
#print axioms TPowNot.len_snoc
#print axioms TPowNot.pow_not
