/-
  lang/CechCone — LGL Shimura step, piece E3 (a cover containing the whole space is Čech-acyclic). If U_0 = X then
  U_0 ∩ U_s = U_s, so restriction from U_s to U_0 ∩ U_s is the identity and restriction from U_0 ∩ U_s to
  U_0 ∩ U_t agrees with restriction from U_s to U_t. Under these identifications (hypotheses hid, hsh), the cone
  operator (h c)_s = c_(0 s) contracts the Čech complex of lang/CechCx, lang/CechCx2:
      δ0 c = 0  ⇒  c_i = c_0|U_i                                   (h0_cone: H^0 = F(X))
      δ1 c = 0  ⇒  c = δ0 (h c),  (h c)_i = c_(0 i)                 (h1_cone: H^1 = 0)
      δ2 c = 0  ⇒  c = δ1 (h c),  (h c)_(i j) = c_(0 i j)           (h2_cone: H^2 = 0)
  This is the basic acyclicity step of Čech theory (a cover with a section is trivial), from which refinement and
  the comparison with derived functors are built.
    h0_cone, h1_cone, h2_cone
  Lean 4 core plus lang/CechCx2; proofs by hand (lib_ring), no axioms.
-/
import lang.CechCx2

namespace CechCone

open DetChain LibRing CechCx CechCx2

section
variable {R : Type} (K : CRing R)

/-- **δ0 c = 0 ⇒ c_i is the restriction of c_0.** -/
theorem h0_cone (res : List Nat → List Nat → R → R) (hid : ∀ i a, res [i] [0, i] a = a) (c : Nat → R) (i : Nat)
    (h : d0 K res c 0 i = K.zero) : c i = res [0] [0, i] (c 0) := by
  have e := glue_of_cocycle K res c 0 i h
  rw [hid i] at e
  exact e

/-- **δ1 c = 0 ⇒ c = δ0 (h c).** -/
theorem h1_cone (res : List Nat → List Nat → R → R)
    (hid : ∀ i j a, res [i, j] [0, i, j] a = a)
    (hsh : ∀ i j a, res [0, j] [0, i, j] a = res [j] [i, j] a)
    (hsh' : ∀ i j a, res [0, i] [0, i, j] a = res [i] [i, j] a)
    (c : Nat → Nat → R) (i j : Nat) (h : d1 K res c 0 i j = K.zero) :
    c i j = d0 K res (fun l => c 0 l) i j := by
  have e : d1 K res c 0 i j = K.add (K.add (c i j) (K.neg (res [j] [i, j] (c 0 j)))) (res [i] [i, j] (c 0 i)) := by
    show K.add (K.add (res [i, j] [0, i, j] (c i j)) (K.neg (res [0, j] [0, i, j] (c 0 j)))) (res [0, i] [0, i, j] (c 0 i)) = _
    rw [hid i j, hsh i j, hsh' i j]
  rw [h] at e
  show c i j = K.add (res [j] [i, j] (c 0 j)) (K.neg (res [i] [i, j] (c 0 i)))
  have f : c i j = K.add (K.add (K.add (c i j) (K.neg (res [j] [i, j] (c 0 j)))) (res [i] [i, j] (c 0 i)))
      (K.add (res [j] [i, j] (c 0 j)) (K.neg (res [i] [i, j] (c 0 i)))) := by lib_ring
  rw [f, ← e]
  lib_ring

/-- **δ2 c = 0 ⇒ c = δ1 (h c).** -/
theorem h2_cone (res : List Nat → List Nat → R → R)
    (hid : ∀ j k l a, res [j, k, l] [0, j, k, l] a = a)
    (hsh : ∀ j k l a, res [0, k, l] [0, j, k, l] a = res [k, l] [j, k, l] a)
    (hsh2 : ∀ j k l a, res [0, j, l] [0, j, k, l] a = res [j, l] [j, k, l] a)
    (hsh3 : ∀ j k l a, res [0, j, k] [0, j, k, l] a = res [j, k] [j, k, l] a)
    (c : Nat → Nat → Nat → R) (j k l : Nat) (h : d2 K res c 0 j k l = K.zero) :
    c j k l = d1 K res (fun a b => c 0 a b) j k l := by
  have e : d2 K res c 0 j k l = K.add (K.add (K.add (c j k l) (K.neg (res [k, l] [j, k, l] (c 0 k l))))
      (res [j, l] [j, k, l] (c 0 j l))) (K.neg (res [j, k] [j, k, l] (c 0 j k))) := by
    show K.add (K.add (K.add (res [j, k, l] [0, j, k, l] (c j k l)) (K.neg (res [0, k, l] [0, j, k, l] (c 0 k l))))
      (res [0, j, l] [0, j, k, l] (c 0 j l))) (K.neg (res [0, j, k] [0, j, k, l] (c 0 j k))) = _
    rw [hid j k l, hsh j k l, hsh2 j k l, hsh3 j k l]
  rw [h] at e
  show c j k l = K.add (K.add (res [k, l] [j, k, l] (c 0 k l)) (K.neg (res [j, l] [j, k, l] (c 0 j l))))
    (res [j, k] [j, k, l] (c 0 j k))
  have f : c j k l = K.add (K.add (K.add (K.add (c j k l) (K.neg (res [k, l] [j, k, l] (c 0 k l))))
      (res [j, l] [j, k, l] (c 0 j l))) (K.neg (res [j, k] [j, k, l] (c 0 j k))))
      (K.add (K.add (res [k, l] [j, k, l] (c 0 k l)) (K.neg (res [j, l] [j, k, l] (c 0 j l))))
        (res [j, k] [j, k, l] (c 0 j k))) := by lib_ring
  rw [f, ← e]
  lib_ring

end

end CechCone

#print axioms CechCone.h0_cone
#print axioms CechCone.h1_cone
#print axioms CechCone.h2_cone
