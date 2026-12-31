/-
  lib/WeierInv.lean — T46 shared library, cycle 783 (G713, G714): Weierstrass invariants b₂, b₄, b₆, b₈, c₄, c₆, Δ.

    b8_rel      4b₈ = b₂b₆ − b₄²
    (1728Δ = c₄³ − c₆² deferred: lib_ring kernel evaluation too heavy — LOG.md, G713b)
    b2_change, b4_change, b6_change   transformation of b_i under change of variables (a_i(b, u, r, s, t) of WeierChange)
    c4_change   c₄(a) = u⁴c₄(b);  c6_change: c₆(a) = u⁶c₆(b)
  (Large expansions exceed lib_ring's recursion limit, so b_i are kept as atoms and the work is split into steps.)
  Lean 4 core only, no axioms.
-/
import lib.WeierChange

namespace LibWeierInv
open DetChain LibRing

variable {R : Type} (K : CRing R)

def B2 (a1 a2 : R) : R := (K.add (K.mul a1 a1) (K.mul (castN K 4) a2))
def B4 (a1 a3 a4 : R) : R := (K.add (K.mul (K.mul (K.add K.one K.one) K.one) a4) (K.mul a1 a3))
def B6 (a3 a6 : R) : R := (K.add (K.mul a3 a3) (K.mul (castN K 4) a6))
def B8 (a1 a2 a3 a4 a6 : R) : R := (K.add (K.add (K.add (K.add (K.mul (K.mul a1 a1) a6) (K.mul (K.mul (castN K 4) a2) a6)) (K.neg (K.mul (K.mul a1 a3) a4))) (K.mul (K.mul a2 a3) a3)) (K.neg (K.mul a4 a4)))
def c4b (b2 b4 : R) : R := (K.add (K.mul b2 b2) (K.neg (K.mul (castN K 24) b4)))
def c6b (b2 b4 b6 : R) : R := (K.add (K.add (K.neg (K.mul (K.mul b2 b2) b2)) (K.mul (K.mul (castN K 36) b2) b4)) (K.neg (K.mul (K.mul (castN K 6) (castN K 36)) b6)))
def Dlb (b2 b4 b6 b8 : R) : R := (K.add (K.add (K.add (K.neg (K.mul (K.mul b2 b2) b8)) (K.neg (K.mul (castN K 8) (K.mul (K.mul b4 b4) b4)))) (K.neg (K.mul (K.mul (castN K 27) b6) b6))) (K.mul (K.mul (K.mul (castN K 9) b2) b4) b6))
def C4 (a1 a2 a3 a4 : R) : R := c4b K (B2 K a1 a2) (B4 K a1 a3 a4)
def C6 (a1 a2 a3 a4 a6 : R) : R := c6b K (B2 K a1 a2) (B4 K a1 a3 a4) (B6 K a3 a6)
def Dl (a1 a2 a3 a4 a6 : R) : R := Dlb K (B2 K a1 a2) (B4 K a1 a3 a4) (B6 K a3 a6) (B8 K a1 a2 a3 a4 a6)

theorem b8_rel (a1 a2 a3 a4 a6 : R) : (K.mul (castN K 4) (B8 K a1 a2 a3 a4 a6)) = (K.add (K.mul (B2 K a1 a2) (B6 K a3 a6)) (K.neg (K.mul (B4 K a1 a3 a4) (B4 K a1 a3 a4)))) := by
  unfold B2 B4 B6 B8; lib_ring

variable (u r s t b1 b2 b3 b4 b6 : R)

theorem b2_change : B2 K (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s)) = (K.add (K.mul (K.mul u u) (B2 K b1 b2)) (K.neg (K.mul (castN K 12) r))) := by
  unfold B2; lib_ring

theorem b4_change : B4 K (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))) (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))) (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))))) (K.neg (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r) r))) (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) s) t)) = (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) (B4 K b1 b3 b4)) (K.neg (K.mul (K.mul r (K.mul u u)) (B2 K b1 b2)))) (K.mul (K.mul (castN K 6) r) r)) := by
  unfold B2 B4; lib_ring

theorem b6_change : B6 K (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) b6) (K.neg (K.mul r (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))))) (K.neg (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r) r))) (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) s) t))))) (K.neg (K.mul (K.mul r r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s))))) (K.neg (K.mul (K.mul r r) r))) (K.mul t (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))))) (K.mul t t)) (K.mul (K.mul r t) (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) = (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) (B6 K b3 b6)) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) r) (K.mul (K.mul (K.mul u u) u) u)) (B4 K b1 b3 b4)))) (K.mul (K.mul (K.mul r r) (K.mul u u)) (B2 K b1 b2))) (K.neg (K.mul (castN K 4) (K.mul (K.mul r r) r)))) := by
  unfold B2 B4 B6; lib_ring

theorem c4_change : C4 K (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s)) (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))) (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))))) (K.neg (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r) r))) (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) s) t)) = (K.mul (K.mul (K.mul (K.mul u u) u) u) (C4 K b1 b2 b3 b4)) := by
  show c4b K (B2 K _ _) (B4 K _ _ _) = _
  rw [b2_change, b4_change]
  show _ = K.mul _ (c4b K (B2 K b1 b2) (B4 K b1 b3 b4))
  unfold c4b
  generalize (B2 K b1 b2) = x; generalize (B4 K b1 b3 b4) = y; lib_ring

set_option maxRecDepth 100000 in
theorem c6_shift (r X Y Z : R) :
    c6b K (K.add X (K.neg (K.mul (castN K 12) r))) (K.add (K.add Y (K.neg (K.mul r X))) (K.mul (castN K 6) (K.mul r r)))
      (K.add (K.add (K.add Z (K.neg (K.mul (K.add K.one K.one) (K.mul r Y)))) (K.mul (K.mul r r) X)) (K.neg (K.mul (castN K 4) (K.mul (K.mul r r) r))))
      = c6b K X Y Z := by
  unfold c6b; lib_ring

theorem c6_scale (u x y z : R) :
    c6b K (K.mul (K.mul u u) x) (K.mul (K.mul (K.mul (K.mul u u) u) u) y) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) z)
      = K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) (c6b K x y z) := by
  unfold c6b; lib_ring

theorem c6_shift_scale (u r x y z : R) : c6b K (K.add (K.mul (K.mul u u) x) (K.neg (K.mul (castN K 12) r))) (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) y) (K.neg (K.mul (K.mul r (K.mul u u)) x))) (K.mul (K.mul (castN K 6) r) r)) (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) z) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) r) (K.mul (K.mul (K.mul u u) u) u)) y))) (K.mul (K.mul (K.mul r r) (K.mul u u)) x)) (K.neg (K.mul (castN K 4) (K.mul (K.mul r r) r)))) = K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) (c6b K x y z) := by
  rw [show (K.add (K.mul (K.mul u u) x) (K.neg (K.mul (castN K 12) r))) = (K.add (K.mul (K.mul u u) x) (K.neg (K.mul (castN K 12) r))) by lib_ring, show (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) y) (K.neg (K.mul (K.mul r (K.mul u u)) x))) (K.mul (K.mul (castN K 6) r) r)) = (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) y) (K.neg (K.mul r (K.mul (K.mul u u) x)))) (K.mul (castN K 6) (K.mul r r))) by lib_ring, show (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) z) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) r) (K.mul (K.mul (K.mul u u) u) u)) y))) (K.mul (K.mul (K.mul r r) (K.mul u u)) x)) (K.neg (K.mul (castN K 4) (K.mul (K.mul r r) r)))) = (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) z) (K.neg (K.mul (K.add K.one K.one) (K.mul r (K.mul (K.mul (K.mul (K.mul u u) u) u) y))))) (K.mul (K.mul r r) (K.mul (K.mul u u) x))) (K.neg (K.mul (castN K 4) (K.mul (K.mul r r) r)))) by lib_ring,
    c6_shift, c6_scale]

theorem c6_change : C6 K (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s)) (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))) (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))))) (K.neg (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r) r))) (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) s) t)) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) b6) (K.neg (K.mul r (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))))) (K.neg (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r) r))) (K.mul (K.mul (K.mul (K.add K.one K.one) K.one) s) t))))) (K.neg (K.mul (K.mul r r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) K.one) K.one) r))) (K.mul s s))))) (K.neg (K.mul (K.mul r r) r))) (K.mul t (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s)))))) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) t))))) (K.mul t t)) (K.mul (K.mul r t) (K.add (K.mul u b1) (K.neg (K.mul (K.mul (K.add K.one K.one) K.one) s))))) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) (C6 K b1 b2 b3 b4 b6)) := by
  show c6b K (B2 K _ _) (B4 K _ _ _) (B6 K _ _) = _
  rw [b2_change, b4_change, b6_change]
  show _ = K.mul _ (c6b K (B2 K b1 b2) (B4 K b1 b3 b4) (B6 K b3 b6))
  generalize (B2 K b1 b2) = x; generalize (B4 K b1 b3 b4) = y; generalize (B6 K b3 b6) = z
  exact c6_shift_scale K u r x y z

end LibWeierInv

#print axioms LibWeierInv.c4_change
#print axioms LibWeierInv.c6_change

#print axioms LibWeierInv.b8_rel
#print axioms LibWeierInv.b2_change
#print axioms LibWeierInv.b4_change
#print axioms LibWeierInv.b6_change
#print axioms LibWeierInv.c6_shift
#print axioms LibWeierInv.c6_scale
#print axioms LibWeierInv.c6_shift_scale
