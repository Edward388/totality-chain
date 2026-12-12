/-
  lib/DiscRes.lean — T46 shared library: discriminants of quadratics and cubics as Sylvester resultants of f and f'
  over any commutative ring, and the square-freeness test they give (agent2 covers, agent1 Tr18).
    disc2 a b c = b² − 4ac,  disc3 a b c d = b²c² − 4ac³ − 4b³d − 27a²d² + 18abcd
    res_quad      Res(c + bx + ax², f') = −a · disc2
    res_cubic     Res(d + cx + bx² + ax³, f') = −a · disc3
    quad_no_double, cubic_no_double   a · disc ≠ 0 ⇒ f ≠ (x − r)² h  (any commutative ring)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyDer
import lib.Det3
import lib.Det5

namespace LibDiscRes
open DetChain LibRing LibDet LibPoly LibSylvRes LibPolyDer

variable {R : Type} (K : CRing R)

def disc2 (a b c : R) : R := K.add (K.mul b b) (K.neg (K.mul (castN K 4) (K.mul a c)))

def disc3 (a b c d : R) : R :=
  K.add (K.add (K.add (K.add (K.mul (K.mul b b) (K.mul c c)) (K.neg (K.mul (castN K 4) (K.mul a (K.mul c (K.mul c c))))))
    (K.neg (K.mul (castN K 4) (K.mul (K.mul b (K.mul b b)) d))))
    (K.neg (K.mul (castN K 27) (K.mul (K.mul a a) (K.mul d d)))))
    (K.mul (castN K 18) (K.mul (K.mul a b) (K.mul c d)))

/-- the 5 × 5 determinant written out with literal indices (det_five with the minors reduced). -/
def det5lit (A : Nat → Nat → R) : R := (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (K.mul (sg K 0) (A 0 0)) (K.add (K.add (K.add (K.add K.zero (K.mul (K.mul K.one (A 1 1)) (K.add (K.add (K.add (K.mul (K.mul (A 2 2) (A 3 3)) (A 4 4)) (K.mul (K.mul (A 2 3) (A 3 4)) (A 4 2))) (K.mul (K.mul (A 2 4) (A 3 2)) (A 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 3)) (A 4 2)) (K.mul (K.mul (A 2 2) (A 3 4)) (A 4 3))) (K.mul (K.mul (A 2 3) (A 3 2)) (A 4 4))))))) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (A 1 2)) (K.add (K.add (K.add (K.mul (K.mul (A 2 1) (A 3 3)) (A 4 4)) (K.mul (K.mul (A 2 3) (A 3 4)) (A 4 1))) (K.mul (K.mul (A 2 4) (A 3 1)) (A 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 3)) (A 4 1)) (K.mul (K.mul (A 2 1) (A 3 4)) (A 4 3))) (K.mul (K.mul (A 2 3) (A 3 1)) (A 4 4))))))) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (A 1 3)) (K.add (K.add (K.add (K.mul (K.mul (A 2 1) (A 3 2)) (A 4 4)) (K.mul (K.mul (A 2 2) (A 3 4)) (A 4 1))) (K.mul (K.mul (A 2 4) (A 3 1)) (A 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 2)) (A 4 1)) (K.mul (K.mul (A 2 1) (A 3 4)) (A 4 2))) (K.mul (K.mul (A 2 2) (A 3 1)) (A 4 4))))))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (A 1 4)) (K.add (K.add (K.add (K.mul (K.mul (A 2 1) (A 3 2)) (A 4 3)) (K.mul (K.mul (A 2 2) (A 3 3)) (A 4 1))) (K.mul (K.mul (A 2 3) (A 3 1)) (A 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 3) (A 3 2)) (A 4 1)) (K.mul (K.mul (A 2 1) (A 3 3)) (A 4 2))) (K.mul (K.mul (A 2 2) (A 3 1)) (A 4 3))))))))) (K.mul (K.mul (sg K 1) (A 0 1)) (K.add (K.add (K.add (K.add K.zero (K.mul (K.mul K.one (A 1 0)) (K.add (K.add (K.add (K.mul (K.mul (A 2 2) (A 3 3)) (A 4 4)) (K.mul (K.mul (A 2 3) (A 3 4)) (A 4 2))) (K.mul (K.mul (A 2 4) (A 3 2)) (A 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 3)) (A 4 2)) (K.mul (K.mul (A 2 2) (A 3 4)) (A 4 3))) (K.mul (K.mul (A 2 3) (A 3 2)) (A 4 4))))))) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (A 1 2)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 3)) (A 4 4)) (K.mul (K.mul (A 2 3) (A 3 4)) (A 4 0))) (K.mul (K.mul (A 2 4) (A 3 0)) (A 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 3)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 4)) (A 4 3))) (K.mul (K.mul (A 2 3) (A 3 0)) (A 4 4))))))) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (A 1 3)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 2)) (A 4 4)) (K.mul (K.mul (A 2 2) (A 3 4)) (A 4 0))) (K.mul (K.mul (A 2 4) (A 3 0)) (A 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 2)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 4)) (A 4 2))) (K.mul (K.mul (A 2 2) (A 3 0)) (A 4 4))))))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (A 1 4)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 2)) (A 4 3)) (K.mul (K.mul (A 2 2) (A 3 3)) (A 4 0))) (K.mul (K.mul (A 2 3) (A 3 0)) (A 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 3) (A 3 2)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 3)) (A 4 2))) (K.mul (K.mul (A 2 2) (A 3 0)) (A 4 3))))))))) (K.mul (K.mul (sg K 2) (A 0 2)) (K.add (K.add (K.add (K.add K.zero (K.mul (K.mul K.one (A 1 0)) (K.add (K.add (K.add (K.mul (K.mul (A 2 1) (A 3 3)) (A 4 4)) (K.mul (K.mul (A 2 3) (A 3 4)) (A 4 1))) (K.mul (K.mul (A 2 4) (A 3 1)) (A 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 3)) (A 4 1)) (K.mul (K.mul (A 2 1) (A 3 4)) (A 4 3))) (K.mul (K.mul (A 2 3) (A 3 1)) (A 4 4))))))) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (A 1 1)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 3)) (A 4 4)) (K.mul (K.mul (A 2 3) (A 3 4)) (A 4 0))) (K.mul (K.mul (A 2 4) (A 3 0)) (A 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 3)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 4)) (A 4 3))) (K.mul (K.mul (A 2 3) (A 3 0)) (A 4 4))))))) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (A 1 3)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 1)) (A 4 4)) (K.mul (K.mul (A 2 1) (A 3 4)) (A 4 0))) (K.mul (K.mul (A 2 4) (A 3 0)) (A 4 1))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 1)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 4)) (A 4 1))) (K.mul (K.mul (A 2 1) (A 3 0)) (A 4 4))))))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (A 1 4)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 1)) (A 4 3)) (K.mul (K.mul (A 2 1) (A 3 3)) (A 4 0))) (K.mul (K.mul (A 2 3) (A 3 0)) (A 4 1))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 3) (A 3 1)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 3)) (A 4 1))) (K.mul (K.mul (A 2 1) (A 3 0)) (A 4 3))))))))) (K.mul (K.mul (sg K 3) (A 0 3)) (K.add (K.add (K.add (K.add K.zero (K.mul (K.mul K.one (A 1 0)) (K.add (K.add (K.add (K.mul (K.mul (A 2 1) (A 3 2)) (A 4 4)) (K.mul (K.mul (A 2 2) (A 3 4)) (A 4 1))) (K.mul (K.mul (A 2 4) (A 3 1)) (A 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 2)) (A 4 1)) (K.mul (K.mul (A 2 1) (A 3 4)) (A 4 2))) (K.mul (K.mul (A 2 2) (A 3 1)) (A 4 4))))))) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (A 1 1)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 2)) (A 4 4)) (K.mul (K.mul (A 2 2) (A 3 4)) (A 4 0))) (K.mul (K.mul (A 2 4) (A 3 0)) (A 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 2)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 4)) (A 4 2))) (K.mul (K.mul (A 2 2) (A 3 0)) (A 4 4))))))) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (A 1 2)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 1)) (A 4 4)) (K.mul (K.mul (A 2 1) (A 3 4)) (A 4 0))) (K.mul (K.mul (A 2 4) (A 3 0)) (A 4 1))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 4) (A 3 1)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 4)) (A 4 1))) (K.mul (K.mul (A 2 1) (A 3 0)) (A 4 4))))))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (A 1 4)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 1)) (A 4 2)) (K.mul (K.mul (A 2 1) (A 3 2)) (A 4 0))) (K.mul (K.mul (A 2 2) (A 3 0)) (A 4 1))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 2) (A 3 1)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 2)) (A 4 1))) (K.mul (K.mul (A 2 1) (A 3 0)) (A 4 2))))))))) (K.mul (K.mul (sg K 4) (A 0 4)) (K.add (K.add (K.add (K.add K.zero (K.mul (K.mul K.one (A 1 0)) (K.add (K.add (K.add (K.mul (K.mul (A 2 1) (A 3 2)) (A 4 3)) (K.mul (K.mul (A 2 2) (A 3 3)) (A 4 1))) (K.mul (K.mul (A 2 3) (A 3 1)) (A 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 3) (A 3 2)) (A 4 1)) (K.mul (K.mul (A 2 1) (A 3 3)) (A 4 2))) (K.mul (K.mul (A 2 2) (A 3 1)) (A 4 3))))))) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (A 1 1)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 2)) (A 4 3)) (K.mul (K.mul (A 2 2) (A 3 3)) (A 4 0))) (K.mul (K.mul (A 2 3) (A 3 0)) (A 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 3) (A 3 2)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 3)) (A 4 2))) (K.mul (K.mul (A 2 2) (A 3 0)) (A 4 3))))))) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (A 1 2)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 1)) (A 4 3)) (K.mul (K.mul (A 2 1) (A 3 3)) (A 4 0))) (K.mul (K.mul (A 2 3) (A 3 0)) (A 4 1))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 3) (A 3 1)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 3)) (A 4 1))) (K.mul (K.mul (A 2 1) (A 3 0)) (A 4 3))))))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (A 1 3)) (K.add (K.add (K.add (K.mul (K.mul (A 2 0) (A 3 1)) (A 4 2)) (K.mul (K.mul (A 2 1) (A 3 2)) (A 4 0))) (K.mul (K.mul (A 2 2) (A 3 0)) (A 4 1))) (K.neg (K.add (K.add (K.mul (K.mul (A 2 2) (A 3 1)) (A 4 0)) (K.mul (K.mul (A 2 0) (A 3 2)) (A 4 1))) (K.mul (K.mul (A 2 1) (A 3 0)) (A 4 2)))))))))

theorem det5_lit (A : Nat → Nat → R) : det K 5 A = det5lit K A := by
  rw [LibDet5.det_five]; rfl

/-- **Res(f, f') = −a (b² − 4ac) for f = c + bx + ax².** -/
theorem res_quad (a b c : R) : det K (1 + 2) (sylv K 1 [c, b, a] (der K [c, b, a])) = K.neg (K.mul a (disc2 K a b c)) := by
  rw [show 1 + 2 = 3 from rfl, LibDet3.det_three]
  unfold LibDet3.sarrus disc2
  have e00 : sylv K 1 [c, b, a] (der K [c, b, a]) 0 0 = c := rfl
  have e01 : sylv K 1 [c, b, a] (der K [c, b, a]) 0 1 = b := rfl
  have e02 : sylv K 1 [c, b, a] (der K [c, b, a]) 0 2 = a := rfl
  have e10 : sylv K 1 [c, b, a] (der K [c, b, a]) 1 0 = K.mul (castN K 1) b := rfl
  have e11 : sylv K 1 [c, b, a] (der K [c, b, a]) 1 1 = K.mul (castN K 2) a := rfl
  have e12 : sylv K 1 [c, b, a] (der K [c, b, a]) 1 2 = K.zero := rfl
  have e20 : sylv K 1 [c, b, a] (der K [c, b, a]) 2 0 = K.zero := rfl
  have e21 : sylv K 1 [c, b, a] (der K [c, b, a]) 2 1 = K.mul (castN K 1) b := rfl
  have e22 : sylv K 1 [c, b, a] (der K [c, b, a]) 2 2 = K.mul (castN K 2) a := rfl
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  lib_ring

/-- **Res(f, f') = −a · disc3 for f = d + cx + bx² + ax³.** -/
theorem res_cubic (a b c d : R) :
    det K (2 + 3) (sylv K 2 [d, c, b, a] (der K [d, c, b, a])) = K.neg (K.mul a (disc3 K a b c d)) := by
  rw [show 2 + 3 = 5 from rfl, det5_lit]
  unfold det5lit disc3
  have e00 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 0 0 = d := rfl
  have e01 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 0 1 = c := rfl
  have e02 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 0 2 = b := rfl
  have e03 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 0 3 = a := rfl
  have e04 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 0 4 = K.zero := rfl
  have e10 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 1 0 = K.zero := rfl
  have e11 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 1 1 = d := rfl
  have e12 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 1 2 = c := rfl
  have e13 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 1 3 = b := rfl
  have e14 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 1 4 = a := rfl
  have e20 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 2 0 = K.mul (castN K 1) c := rfl
  have e21 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 2 1 = K.mul (castN K 2) b := rfl
  have e22 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 2 2 = K.mul (castN K 3) a := rfl
  have e23 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 2 3 = K.zero := rfl
  have e24 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 2 4 = K.zero := rfl
  have e30 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 3 0 = K.zero := rfl
  have e31 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 3 1 = K.mul (castN K 1) c := rfl
  have e32 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 3 2 = K.mul (castN K 2) b := rfl
  have e33 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 3 3 = K.mul (castN K 3) a := rfl
  have e34 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 3 4 = K.zero := rfl
  have e40 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 4 0 = K.zero := rfl
  have e41 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 4 1 = K.zero := rfl
  have e42 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 4 2 = K.mul (castN K 1) c := rfl
  have e43 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 4 3 = K.mul (castN K 2) b := rfl
  have e44 : sylv K 2 [d, c, b, a] (der K [d, c, b, a]) 4 4 = K.mul (castN K 3) a := rfl
  rw [e00, e01, e02, e03, e04, e10, e11, e12, e13, e14, e20, e21, e22, e23, e24, e30, e31, e32, e33, e34, e40, e41, e42, e43, e44]
  unfold sg
  lib_ring

theorem no_double_of (m n : Nat) (f : List R) (hf : f.length = m + 1) (hd : (der K f).length = n + 1)
    (hN : 0 < n + m) (D : R) (hD : det K (n + m) (sylv K n f (der K f)) = D) (hne : ¬ D = K.zero)
    (r : R) (h : List R) : ¬ f = mulP K (mulP K [K.neg r, K.one] [K.neg r, K.one]) h := fun e => by
  have hd2 := double_root K r h
  rw [← e] at hd2
  exact hne (hD ▸ sylv_common_root K m n f (der K f) hf hd r hN hd2.1 hd2.2)

/-- **A quadratic with −a · disc ≠ 0 has no double root.** -/
theorem quad_no_double (a b c : R) (hne : ¬ K.neg (K.mul a (disc2 K a b c)) = K.zero) (r : R) (h : List R) :
    ¬ [c, b, a] = mulP K (mulP K [K.neg r, K.one] [K.neg r, K.one]) h :=
  no_double_of K 2 1 [c, b, a] rfl rfl (Nat.succ_pos _) _ (res_quad K a b c) hne r h

/-- **A cubic with −a · disc ≠ 0 has no double root.** -/
theorem cubic_no_double (a b c d : R) (hne : ¬ K.neg (K.mul a (disc3 K a b c d)) = K.zero) (r : R)
    (h : List R) : ¬ [d, c, b, a] = mulP K (mulP K [K.neg r, K.one] [K.neg r, K.one]) h :=
  no_double_of K 3 2 [d, c, b, a] rfl rfl (Nat.succ_pos _) _ (res_cubic K a b c d) hne r h

end LibDiscRes

#print axioms LibDiscRes.det5_lit
#print axioms LibDiscRes.res_quad
#print axioms LibDiscRes.res_cubic
#print axioms LibDiscRes.no_double_of
#print axioms LibDiscRes.quad_no_double
#print axioms LibDiscRes.cubic_no_double
