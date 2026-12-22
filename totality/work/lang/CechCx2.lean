/-
  lang/CechCx2 — LGL Shimura step, pieces E2–E3 (next degree): with the Čech differential of degree 2,
      (δ2 c) i j k l = c_jkl| − c_ikl| + c_ijl| − c_ijk|        (restrictions to U_ijkl),
  one has δ2 δ1 = 0 (cech_dd2): restricting the three-term combinations of δ1 (res3) gives twelve terms that cancel
  in pairs. With lang/CechCx.cech_dd the Čech complex C^0 → C^1 → C^2 → C^3 is a complex.
    d2, res3, cech_dd2
  Lean 4 core plus lang/CechCx; proofs by hand (lib_ring), no axioms.
-/
import lang.CechCx

namespace CechCx2

open DetChain LibRing CechCx

section
variable {R : Type} (K : CRing R)

/-- (δ2 c) i j k l. -/
def d2 (res : List Nat → List Nat → R → R) (c : Nat → Nat → Nat → R) (i j k l : Nat) : R :=
  K.add (K.add (K.add (res [j, k, l] [i, j, k, l] (c j k l)) (K.neg (res [i, k, l] [i, j, k, l] (c i k l))))
    (res [i, j, l] [i, j, k, l] (c i j l))) (K.neg (res [i, j, k] [i, j, k, l] (c i j k)))

/-- restricting a three-term combination of restrictions. -/
theorem res3 (res : List Nat → List Nat → R → R) (hadd : ∀ s t a b, res s t (K.add a b) = K.add (res s t a) (res s t b))
    (hneg : ∀ s t a, res s t (K.neg a) = K.neg (res s t a))
    (htr : ∀ s t u a, res t u (res s t a) = res s u a) (s1 s2 s3 t u : List Nat) (x y z : R) :
    res t u (K.add (K.add (res s1 t x) (K.neg (res s2 t y))) (res s3 t z))
      = K.add (K.add (res s1 u x) (K.neg (res s2 u y))) (res s3 u z) := by
  rw [hadd, hadd, hneg, htr s1 t u x, htr s2 t u y, htr s3 t u z]

/-- **δ2 δ1 = 0.** -/
theorem cech_dd2 (res : List Nat → List Nat → R → R) (hadd : ∀ s t a b, res s t (K.add a b) = K.add (res s t a) (res s t b))
    (hneg : ∀ s t a, res s t (K.neg a) = K.neg (res s t a))
    (htr : ∀ s t u a, res t u (res s t a) = res s u a) (c : Nat → Nat → R) (i j k l : Nat) :
    d2 K res (d1 K res c) i j k l = K.zero := by
  show K.add (K.add (K.add (res [j, k, l] [i, j, k, l] (K.add (K.add (res [k, l] [j, k, l] (c k l)) (K.neg (res [j, l] [j, k, l] (c j l)))) (res [j, k] [j, k, l] (c j k)))) (K.neg (res [i, k, l] [i, j, k, l] (K.add (K.add (res [k, l] [i, k, l] (c k l)) (K.neg (res [i, l] [i, k, l] (c i l)))) (res [i, k] [i, k, l] (c i k)))))) (res [i, j, l] [i, j, k, l] (K.add (K.add (res [j, l] [i, j, l] (c j l)) (K.neg (res [i, l] [i, j, l] (c i l)))) (res [i, j] [i, j, l] (c i j))))) (K.neg (res [i, j, k] [i, j, k, l] (K.add (K.add (res [j, k] [i, j, k] (c j k)) (K.neg (res [i, k] [i, j, k] (c i k)))) (res [i, j] [i, j, k] (c i j))))) = K.zero
  rw [res3 K res hadd hneg htr [k, l] [j, l] [j, k] [j, k, l] [i, j, k, l] (c k l) (c j l) (c j k),
    res3 K res hadd hneg htr [k, l] [i, l] [i, k] [i, k, l] [i, j, k, l] (c k l) (c i l) (c i k),
    res3 K res hadd hneg htr [j, l] [i, l] [i, j] [i, j, l] [i, j, k, l] (c j l) (c i l) (c i j),
    res3 K res hadd hneg htr [j, k] [i, k] [i, j] [i, j, k] [i, j, k, l] (c j k) (c i k) (c i j)]
  lib_ring

end

end CechCx2

#print axioms CechCx2.d2
#print axioms CechCx2.res3
#print axioms CechCx2.cech_dd2
