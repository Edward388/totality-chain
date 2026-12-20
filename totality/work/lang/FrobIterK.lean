/-
  lang/FrobIterK — iterated Frobenius on O_(Q̄_l)/l (LGL P2d-0, K7c). Powers of powers multiply exponents
  (pw_add', pw_mul_exp in any commutative ring; pow_mulK up to AlgClos.EqK) and x^1 = x (pow_oneK); with
  lang/FrobLayer.frobK and lang/PushPow.powK_eqK, induction on n gives
      (x + y)^(l^n) = x^(l^n) + y^(l^n)   up to EqK on O/l                                          (frob_iter).
  (lang/FrobIter is the same statement in rings of characteristic p.)
    pw_add', pw_mul_exp, pow_mulK, pow_oneK, frob_iter
  Lean 4 core plus lang/FrobLayer, lang/PushPow; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobLayer
import lang.PushPow
import lib.RingTac

namespace FrobIterK

open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open LocDich (intZT)
open NumField (ZP)
open GalFin (powZ)
open AlgClos (Tower EltK EqK addK powK)
open FTAChain (Dv)

section
variable {R : Type} (K : DetChain.CRing R)

theorem pw_add' (x : R) (a : Nat) : ∀ b, Frobenius.pw K x (a + b) = K.mul (Frobenius.pw K x a) (Frobenius.pw K x b)
  | 0 => by
    show Frobenius.pw K x a = K.mul (Frobenius.pw K x a) K.one
    lib_ring
  | b + 1 => by
    show K.mul (Frobenius.pw K x (a + b)) x = K.mul (Frobenius.pw K x a) (K.mul (Frobenius.pw K x b) x)
    rw [pw_add' x a b]
    lib_ring

theorem pw_mul_exp (x : R) (m : Nat) : ∀ n, Frobenius.pw K x (m * n) = Frobenius.pw K (Frobenius.pw K x m) n
  | 0 => rfl
  | n + 1 => by
    show Frobenius.pw K x (m * n + m) = K.mul (Frobenius.pw K (Frobenius.pw K x m) n) (Frobenius.pw K x m)
    rw [pw_add' K x (m * n) m, pw_mul_exp x m n]

end

/-- **(x^m)^n = x^(m n) up to EqK.** -/
theorem pow_mulK (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x : EltK T k) (m n : Nat) : EqK T k (powK T k (powK T k x m) n) (powK T k x (m * n)) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + 0)
  refine Exists.intro 0 (Exists.intro 0 ⟨rfl, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + 0)) (Int.ofNat (l ^ k)) (powZ (powZ x.a m) n) (powZ x.a (m * n))
  rw [hg]
  apply PushRing.eqw_of_class
  rw [FrobLayer.qred_powZ, FrobLayer.qred_powZ, FrobLayer.qred_powZ]
  exact (pw_mul_exp (qRing intR intZT g) _ m n).symm

/-- **x^1 = x up to EqK.** -/
theorem pow_oneK (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x : EltK T k) : EqK T k (powK T k x 1) x := by
  obtain ⟨g, hg⟩ := hmon (x.lev + 0)
  refine Exists.intro 0 (Exists.intro 0 ⟨rfl, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + 0)) (Int.ofNat (l ^ k)) (powZ x.a 1) x.a
  rw [hg]
  apply PushRing.eqw_of_class
  rw [FrobLayer.qred_powZ]
  show (qRing intR intZT g).mul (qRing intR intZT g).one _ = _
  lib_ring

/-- **(x + y)^(l^n) = x^(l^n) + y^(l^n) up to EqK on O/l, l = j + 2 prime.** -/
theorem frob_iter (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (T : Tower (j + 1 + 1))
    (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x y : EltK T 1) :
    ∀ n, EqK T 1 (powK T 1 (addK T 1 x y) ((j + 1 + 1) ^ n))
      (addK T 1 (powK T 1 x ((j + 1 + 1) ^ n)) (powK T 1 y ((j + 1 + 1) ^ n)))
  | 0 =>
    PushTrans.eqK_trans (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _ _ (pow_oneK (j + 1 + 1) T hmon 1 (addK T 1 x y))
      (PushK2.addK_eqK (j + 1 + 1) (Nat.succ_pos _) T hmon 1 x _ y _
        (PushEq.eqK_symm (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _ (pow_oneK (j + 1 + 1) T hmon 1 x))
        (PushEq.eqK_symm (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _ (pow_oneK (j + 1 + 1) T hmon 1 y)))
  | n + 1 =>
    PushTrans.eqK_trans (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _ _
      (PushEq.eqK_symm (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _
        (pow_mulK (j + 1 + 1) T hmon 1 (addK T 1 x y) ((j + 1 + 1) ^ n) (j + 1 + 1)))
      (PushTrans.eqK_trans (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _ _
        (PushPow.powK_eqK (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _ (frob_iter j hpr T hmon x y n) (j + 1 + 1))
        (PushTrans.eqK_trans (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _ _
          (FrobLayer.frobK j hpr T hmon _ _)
          (PushK2.addK_eqK (j + 1 + 1) (Nat.succ_pos _) T hmon 1 _ _ _ _
            (pow_mulK (j + 1 + 1) T hmon 1 x ((j + 1 + 1) ^ n) (j + 1 + 1))
            (pow_mulK (j + 1 + 1) T hmon 1 y ((j + 1 + 1) ^ n) (j + 1 + 1)))))

end FrobIterK

#print axioms FrobIterK.pw_add'
#print axioms FrobIterK.pw_mul_exp
#print axioms FrobIterK.pow_mulK
#print axioms FrobIterK.pow_oneK
#print axioms FrobIterK.frob_iter
