/-
  lang/CechCx — LGL Shimura step, pieces E2–E3 (Čech cohomology of a presheaf on a finite cover): a presheaf of
  abelian groups on the opens U_s, s a list of indices (U_[i,j] = U_i ∩ U_j), is a family of additive restriction
  maps res s t with res t u ∘ res s t = res s u. Čech cochains are c0 i, c1 i j, c2 i j k with
      (δ0 c) i j   = c_j|U_ij − c_i|U_ij,
      (δ1 c) i j k = c_jk|U_ijk − c_ik|U_ijk + c_ij|U_ijk,
  and δ1 δ0 = 0 (cech_dd), so the Čech complex is a complex; δ0 c = 0 says the sections agree on overlaps
  (glue_of_cocycle), i.e. H^0 is the sheaf condition.
    d0, d1, res_diff, cech_dd, glue_of_cocycle
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace CechCx

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- (δ0 c) i j = c_j|U_ij − c_i|U_ij. -/
def d0 (res : List Nat → List Nat → R → R) (c : Nat → R) (i j : Nat) : R :=
  K.add (res [j] [i, j] (c j)) (K.neg (res [i] [i, j] (c i)))

/-- (δ1 c) i j k = c_jk|U_ijk − c_ik|U_ijk + c_ij|U_ijk. -/
def d1 (res : List Nat → List Nat → R → R) (c : Nat → Nat → R) (i j k : Nat) : R :=
  K.add (K.add (res [j, k] [i, j, k] (c j k)) (K.neg (res [i, k] [i, j, k] (c i k)))) (res [i, j] [i, j, k] (c i j))

/-- restricting a difference of restrictions. -/
theorem res_diff (res : List Nat → List Nat → R → R) (hadd : ∀ s t a b, res s t (K.add a b) = K.add (res s t a) (res s t b))
    (hneg : ∀ s t a, res s t (K.neg a) = K.neg (res s t a))
    (htr : ∀ s t u a, res t u (res s t a) = res s u a) (s s' t u : List Nat) (a b : R) :
    res t u (K.add (res s t a) (K.neg (res s' t b))) = K.add (res s u a) (K.neg (res s' u b)) := by
  rw [hadd, hneg, htr s t u a, htr s' t u b]

/-- **δ1 δ0 = 0: the Čech complex is a complex.** -/
theorem cech_dd (res : List Nat → List Nat → R → R) (hadd : ∀ s t a b, res s t (K.add a b) = K.add (res s t a) (res s t b))
    (hneg : ∀ s t a, res s t (K.neg a) = K.neg (res s t a))
    (htr : ∀ s t u a, res t u (res s t a) = res s u a) (c : Nat → R) (i j k : Nat) :
    d1 K res (d0 K res c) i j k = K.zero := by
  show K.add (K.add (res [j, k] [i, j, k] (K.add (res [k] [j, k] (c k)) (K.neg (res [j] [j, k] (c j)))))
      (K.neg (res [i, k] [i, j, k] (K.add (res [k] [i, k] (c k)) (K.neg (res [i] [i, k] (c i)))))))
      (res [i, j] [i, j, k] (K.add (res [j] [i, j] (c j)) (K.neg (res [i] [i, j] (c i))))) = K.zero
  rw [res_diff K res hadd hneg htr [k] [j] [j, k] [i, j, k] (c k) (c j),
    res_diff K res hadd hneg htr [k] [i] [i, k] [i, j, k] (c k) (c i),
    res_diff K res hadd hneg htr [j] [i] [i, j] [i, j, k] (c j) (c i)]
  lib_ring

/-- **a 0-cocycle is a family of sections agreeing on overlaps.** -/
theorem glue_of_cocycle (res : List Nat → List Nat → R → R) (c : Nat → R) (i j : Nat) (h : d0 K res c i j = K.zero) :
    res [j] [i, j] (c j) = res [i] [i, j] (c i) := by
  have e : res [j] [i, j] (c j) = K.add (K.add (res [j] [i, j] (c j)) (K.neg (res [i] [i, j] (c i))))
      (res [i] [i, j] (c i)) := by lib_ring
  rw [e]
  show K.add (d0 K res c i j) (res [i] [i, j] (c i)) = res [i] [i, j] (c i)
  rw [h]
  lib_ring

end

end CechCx

#print axioms CechCx.d0
#print axioms CechCx.d1
#print axioms CechCx.res_diff
#print axioms CechCx.cech_dd
#print axioms CechCx.glue_of_cocycle
