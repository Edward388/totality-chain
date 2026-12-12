/-
  lib/TMInt.lean — T46 shared library, cycle 92: Taylor models with integer coefficients (computable version).

    intAbs : LibTM.Abs intR intPos        ab x = |x| (LibRat.absN, computable)
    ev_bound_int                          |s| ≤ w ⇒ |p(s)| ≤ nb p w   (integer polynomial, integer w)
    rep_*_int                             LibTM's sum, product, truncation over ℤ (htot = int_total)
    test: nb [1, 2, −3] 2 = 17 by decide
  Used as fixed point (value = integer / 2^P), this is the integer-side version of agent3's plan "fixed-point naturals (num/2^P) with … a Bool checker";
  inequalities in the integer version use core ≤ via LibIntOrder.le_iff_core.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TaylorModel
import lib.IntOrder
import lib.RatBase

namespace LibTMInt
open DetChain LibRing LibCS LibGron LibCauchy LibInt LibIntOrder LibTM

def iab (x : Int) : Int := Int.ofNat (LibRat.absN x)

theorem nn_of_eq {y : Int} (n : Nat) (h : y = Int.ofNat n) : intPos.nn y := ⟨n, h⟩

/-- **Integer absolute value.** -/
def intAbs : Abs intR intPos where
  ab := iab
  nn_ab x := ⟨_, rfl⟩
  close_ab x := by
    apply fold_close intR intPos
    · cases x with
      | ofNat a => exact nn_of_eq 0 (by show Int.ofNat a + -Int.ofNat a = Int.ofNat 0; lib_int)
      | negSucc a =>
        exact nn_of_eq ((a + 1) + (a + 1)) (by
          show Int.ofNat (a + 1) + -Int.negSucc a = Int.ofNat ((a + 1) + (a + 1))
          rw [show Int.negSucc a = -Int.ofNat (a + 1) from rfl]; lib_int)
    · cases x with
      | ofNat a => exact nn_of_eq (a + a) (by show Int.ofNat a + Int.ofNat a = Int.ofNat (a + a); lib_int)
      | negSucc a =>
        exact nn_of_eq 0 (by
          show Int.ofNat (a + 1) + Int.negSucc a = Int.ofNat 0
          rw [show Int.negSucc a = -Int.ofNat (a + 1) from rfl]; lib_int)

theorem ev_bound_int {w s : Int} (hw : intPos.nn w) (hs : Close intR intPos w s 0) (p : List Int) :
    Close intR intPos (nb intR intPos intAbs p w) (LibPoly.ev intR p s) 0 :=
  ev_bound intR intPos int_total intAbs hw hs p

theorem rep_mul_int {f g : Int → Int} {p q : List Int} {r r' w : Int} (hw : intPos.nn w) (hr' : intPos.nn r')
    (hf : Rep intR intPos f p r w) (hg : Rep intR intPos g q r' w) :
    Rep intR intPos (fun s => f s * g s) (LibPoly.mulP intR p q)
      (r * nb intR intPos intAbs q w + r * r' + nb intR intPos intAbs p w * r') w :=
  rep_mul intR intPos int_total intAbs hw hr' hf hg

theorem rep_trunc_int {f : Int → Int} {p : List Int} {r w : Int} (hw : intPos.nn w) (n : Nat)
    (hf : Rep intR intPos f p r w) :
    Rep intR intPos f (tk n p).1 (r + LibRing.pw intR w n * nb intR intPos intAbs (tk n p).2 w) w :=
  rep_trunc intR intPos int_total intAbs hw n hf

/-- Test: Σ|p_i| w^i is computable. -/
example : nb intR intPos intAbs [1, 2, -3] 2 = 17 := by decide
example : (tk 2 [1, 2, -3, 5] : List Int × List Int) = ([1, 2], [-3, 5]) := by decide

end LibTMInt

#print axioms LibTMInt.intAbs
#print axioms LibTMInt.ev_bound_int
#print axioms LibTMInt.rep_mul_int
#print axioms LibTMInt.rep_trunc_int
