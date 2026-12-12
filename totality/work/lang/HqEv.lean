/-
  lang/HqEv — the homogenised Horner scheme against ordinary evaluation (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-0a).
  With rv the list reversal (coefficients top-down for hq, bottom-up for LibPoly.ev):
      ev (l ++ [c]) x = ev l x + c x^|l|                                                       (ev_snoc)
      hq z 1 k cs acc = acc z^|cs| + ev (rv cs) z                                               (hq_one)
      hq z 1 0 cs 1 = ev (rv cs ++ [1]) z      (the monic polynomial with top-down coefficients cs)   (hq_ev)
      hq (d a) d 0 cs 1 = d^|cs| · ev (rv cs ++ [1]) a                                          (den_root)
  So a root a of the monic H = rv cs ++ [1] in a field gives, for its numerator d a, the homogenised relation
  hq (d a) d 0 cs 1 = 0 used by lang/QuotRel, lang/HqMap and lang/ConjRoot.
    rv, len_rv, ev_snoc, hq_one, hq_ev, den_root
  Lean 4 core plus lang/UnitDen, lib/Poly; proofs by hand (lib_ring), no axioms.
-/
import lang.UnitDen
import lib.Poly

namespace HqEv

open DetChain LibRing HomVal SatIC
open LibPoly (ev)

/-- list reversal by structural recursion. -/
def rv {α : Type} : List α → List α
  | [] => []
  | c :: cs => rv cs ++ [c]

theorem len_app1 {α : Type} (c : α) : ∀ l : List α, (l ++ [c]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_app1 c l)

theorem len_rv {α : Type} : ∀ l : List α, (rv l).length = l.length
  | [] => rfl
  | c :: l => (len_app1 c (rv l)).trans (congrArg Nat.succ (len_rv l))

section
variable {R : Type} (K : CRing R)

theorem ev_snoc (c x : R) : ∀ l : List R, ev K (l ++ [c]) x = K.add (ev K l x) (K.mul c (pw K x l.length))
  | [] => by
    show K.add c (K.mul x K.zero) = K.add K.zero (K.mul c K.one)
    lib_ring
  | a :: l => by
    show K.add a (K.mul x (ev K (l ++ [c]) x)) = K.add (K.add a (K.mul x (ev K l x))) (K.mul c (K.mul (pw K x l.length) x))
    rw [ev_snoc c x l]
    lib_ring

/-- **hq at l = 1 is ordinary Horner evaluation.** -/
theorem hq_one (z : R) : ∀ (cs : List R) (k : Nat) (acc : R),
    hq K z K.one k cs acc = K.add (K.mul acc (pw K z cs.length)) (ev K (rv cs) z)
  | [], _, acc => by
    show acc = K.add (K.mul acc K.one) K.zero
    lib_ring
  | c :: cs, k, acc => by
    show hq K z K.one (k + 1) cs (K.add (K.mul acc z) (K.mul c (pw K K.one (k + 1))))
      = K.add (K.mul acc (K.mul (pw K z cs.length) z)) (ev K (rv cs ++ [c]) z)
    rw [hq_one z cs (k + 1), UnitDen.pw_one K, ev_snoc K c z (rv cs), len_rv]
    lib_ring

/-- **the monic polynomial with top-down coefficients cs.** -/
theorem hq_ev (z : R) (cs : List R) : hq K z K.one 0 cs K.one = ev K (rv cs ++ [K.one]) z := by
  rw [hq_one K z cs 0 K.one, ev_snoc K K.one z (rv cs), len_rv]
  lib_ring

/-- **the numerator of a root.** -/
theorem den_root (d a : R) (cs : List R) :
    hq K (K.mul d a) d 0 cs K.one = K.mul (pw K d cs.length) (ev K (rv cs ++ [K.one]) a) := by
  have hs := hq_scale K d a K.one cs 0 K.one
  have e1 : K.mul d K.one = d := by lib_ring
  have e2 : K.mul (pw K d 0) K.one = K.one := by
    show K.mul K.one K.one = K.one
    lib_ring
  have e3 : 0 + cs.length = cs.length := by lib_nat
  rw [e1, e2, e3] at hs
  rw [hs, hq_ev K a cs]

end

end HqEv

#print axioms HqEv.rv
#print axioms HqEv.len_app1
#print axioms HqEv.len_rv
#print axioms HqEv.ev_snoc
#print axioms HqEv.hq_one
#print axioms HqEv.hq_ev
#print axioms HqEv.den_root
