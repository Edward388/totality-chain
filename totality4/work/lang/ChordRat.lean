/-
  lang/ChordRat — LGL Shimura step, piece E10 (associativity, route (1b): the chord sum in rational normal form). For
  P_1, P_2 on y^2 = f(x) with d (x_1 − x_2) = 1 the sum S = P_1 + P_2 = (x_S, y_S) (lang/ChordPoint; y_S = −(m x_S + c))
  has the normal forms, with numerators multilinear in y_1, y_2 and denominators powers of x_1 − x_2:
      x_S = d^2 nS,   nS = f(x_1) + f(x_2) − 2 y_1 y_2 − (a_2 + x_1 + x_2)(x_1 − x_2)^2               (xS_rat)
      y_S = d^3 nYS,  nYS = (y_1 − y_2) x_1 (x_1 − x_2)^2 − ((y_1 − y_2) nS' − 2 y_2 f(x_1) + 2 y_1 f(x_2)) − y_1 (x_1 − x_2)^3
                      with nS' = f(x_1) + f(x_2) − (a_2 + x_1 + x_2)(x_1 − x_2)^2                       (yS_rat)
  These are the first step of the measured route (data/assoc/assoc_size.py): x((P_1 + P_2) + P_3) = n_1/d_1 with
  n_1, d_1 of 363 and 212 terms, and the associativity cross identity has 16,837 terms vanishing modulo y_i^2 = f(x_i).
    ySum, nS, nSp, nYS, xS_y, xS_rat, yS_y, yS_rat
  Lean 4 core plus lang/ChordPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordPoint

namespace ChordRat

open DetChain LibRing ChordThird ChordPoint

section
variable {R : Type} (K : CRing R)

/-- y(P_1 + P_2) = −(m x_S + c). -/
def ySum (a2 x1 y1 x2 y2 d : R) : R := K.neg (K.add (K.mul (slope K y1 y2 d) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2)) (cs K x1 y1 (slope K y1 y2 d)))

def nSp (a2 a4 a6 x1 x2 : R) : R := K.add (K.add (fW K a2 a4 a6 x1) (fW K a2 a4 a6 x2)) (K.neg (K.mul (K.add (K.add a2 x1) x2) (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2)))))
def nS (a2 a4 a6 x1 y1 x2 y2 : R) : R := K.add (nSp K a2 a4 a6 x1 x2) (K.neg (K.mul (K.add K.one K.one) (K.mul y1 y2)))
def nYS (a2 a4 a6 x1 y1 x2 y2 : R) : R :=
  K.add (K.add (K.mul (K.mul (K.add y1 (K.neg y2)) x1) (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))))
    (K.neg (K.add (K.add (K.mul (K.add y1 (K.neg y2)) (nSp K a2 a4 a6 x1 x2)) (K.neg (K.mul (K.add K.one K.one) (K.mul y2 (fW K a2 a4 a6 x1)))))
      (K.mul (K.add K.one K.one) (K.mul y1 (fW K a2 a4 a6 x2)))))) (K.neg (K.mul y1 (K.mul (K.add x1 (K.neg x2)) (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))))))

theorem xS_y (a2 x1 y1 x2 y2 d : R) :
    x3 K (pp K a2 (slope K y1 y2 d)) x1 x2 = K.add (K.mul (K.mul d d) (K.add (K.add (K.mul y1 y1) (K.mul y2 y2)) (K.neg (K.mul (K.add K.one K.one) (K.mul y1 y2))))) (K.neg (K.add (K.add a2 x1) x2)) := by
  unfold x3 pp slope
  lib_ring

/-- **x_S = d^2 nS.** -/
theorem xS_rat (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) : x3 K (pp K a2 (slope K y1 y2 d)) x1 x2 = K.mul (K.mul d d) (nS K a2 a4 a6 x1 y1 x2 y2) := by
  rw [xS_y K a2 x1 y1 x2 y2 d, h1, h2]
  have k : K.add (K.mul (K.mul d d) (K.add (K.add (fW K a2 a4 a6 x1) (fW K a2 a4 a6 x2)) (K.neg (K.mul (K.add K.one K.one) (K.mul y1 y2))))) (K.neg (K.add (K.add a2 x1) x2))
      = K.add (K.mul (K.mul d d) (nS K a2 a4 a6 x1 y1 x2 y2)) (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) (K.neg K.one)) (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) K.one) (K.add (K.add a2 x1) x2))) := by
    unfold nS nSp
    lib_ring
  rw [k, hd]
  lib_ring

theorem yS_y (a2 a4 a6 x1 y1 x2 y2 d : R) :
    K.add (K.add (K.mul (K.mul (K.add y1 (K.neg y2)) d) x1)
        (K.neg (K.mul (K.mul d (K.mul d d)) (K.add (K.add (K.mul (K.add y1 (K.neg y2)) (nSp K a2 a4 a6 x1 x2))
          (K.neg (K.mul (K.add K.one K.one) (K.mul y2 (K.mul y1 y1))))) (K.mul (K.add K.one K.one) (K.mul y1 (K.mul y2 y2)))))))
      (K.neg y1)
      = K.add (K.add (K.mul (K.mul (K.add y1 (K.neg y2)) d) x1)
          (K.neg (K.mul (K.mul (K.add y1 (K.neg y2)) d) (K.mul (K.mul d d) (nS K a2 a4 a6 x1 y1 x2 y2))))) (K.neg y1) := by
  unfold nS
  lib_ring

/-- **y_S = d^3 nYS.** -/
theorem yS_rat (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) : ySum K a2 x1 y1 x2 y2 d = K.mul (K.mul d (K.mul d d)) (nYS K a2 a4 a6 x1 y1 x2 y2) := by
  have e0 : ySum K a2 x1 y1 x2 y2 d
      = K.add (K.add (K.mul (K.mul (K.add y1 (K.neg y2)) d) x1) (K.neg (K.mul (K.mul (K.add y1 (K.neg y2)) d) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2)))) (K.neg y1) := by
    unfold ySum cs slope
    lib_ring
  rw [e0, xS_rat K a2 a4 a6 x1 y1 x2 y2 d h1 h2 hd, ← yS_y K a2 a4 a6 x1 y1 x2 y2 d, h1, h2]
  have k : K.add (K.add (K.mul (K.mul (K.add y1 (K.neg y2)) d) x1)
        (K.neg (K.mul (K.mul d (K.mul d d)) (K.add (K.add (K.mul (K.add y1 (K.neg y2)) (nSp K a2 a4 a6 x1 x2))
          (K.neg (K.mul (K.add K.one K.one) (K.mul y2 (fW K a2 a4 a6 x1))))) (K.mul (K.add K.one K.one) (K.mul y1 (fW K a2 a4 a6 x2)))))))
      (K.neg y1)
      = K.add (K.mul (K.mul d (K.mul d d)) (nYS K a2 a4 a6 x1 y1 x2 y2))
          (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) (K.neg K.one))
            (K.add (K.neg (K.mul (K.mul (K.mul (K.add y1 (K.neg y2)) x1) d) (K.add K.one (K.mul d (K.add x1 (K.neg x2))))))
              (K.mul y1 (K.add (K.add K.one (K.mul d (K.add x1 (K.neg x2)))) (K.mul (K.mul d (K.add x1 (K.neg x2))) (K.mul d (K.add x1 (K.neg x2)))))))) := by
    unfold nYS
    lib_ring
  rw [k, hd]
  lib_ring

end

end ChordRat

#print axioms ChordRat.ySum
#print axioms ChordRat.nSp
#print axioms ChordRat.nS
#print axioms ChordRat.nYS
#print axioms ChordRat.xS_y
#print axioms ChordRat.xS_rat
#print axioms ChordRat.yS_y
#print axioms ChordRat.yS_rat
