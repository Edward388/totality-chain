/-
  lib/EsymAdamsGL2.lean — T46 shared library: Adams operations on a GL2 parameter [a, b] are Chebyshev recursions.
    pj_psi      p_k(psi^j L) = p_(jk)(L)
    rec2        p_(n+2)[A, B] = (A + B) p_(n+1)[A, B] − A B p_n[A, B]
    adams_rec   p_(j(n+2))[a, b] = p_j[a, b] p_(j(n+1))[a, b] − (ab)^j p_(jn)[a, b]
    adams2, adams3   p_(2j) = p_j^2 − 2 (ab)^j,  p_(3j) = p_j^3 − 3 (ab)^j p_j
    su2_adams2, su2_adams3   the same with ab = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAdams
import lib.EsymAltKNewton

namespace LibEsymAdamsGL2
open DetChain LibRing LibNewton LibEsymAltKChar LibEsymAdams

section
variable {V : Type} (K : CRing V)

theorem pj_psi (j k : Nat) : ∀ L : List V, pj K (psi K j L) k = pj K L (j * k)
  | [] => rfl
  | x :: L => by
    show K.add (LibTlatUpPow.pw K (LibTlatUpPow.pw K x j) k) (pj K (psi K j L) k)
      = K.add (LibTlatUpPow.pw K x (j * k)) (pj K L (j * k))
    rw [pj_psi j k L, LibEsymAltKNewton.pw_pw]

theorem rec2 (A B : V) (n : Nat) :
    pj K [A, B] (n + 2) = K.add (K.mul (K.add A B) (pj K [A, B] (n + 1))) (K.neg (K.mul (K.mul A B) (pj K [A, B] n))) := by
  show K.add (K.mul (K.mul (LibTlatUpPow.pw K A n) A) A) (K.add (K.mul (K.mul (LibTlatUpPow.pw K B n) B) B) K.zero)
    = K.add (K.mul (K.add A B) (K.add (K.mul (LibTlatUpPow.pw K A n) A) (K.add (K.mul (LibTlatUpPow.pw K B n) B) K.zero)))
      (K.neg (K.mul (K.mul A B) (K.add (LibTlatUpPow.pw K A n) (K.add (LibTlatUpPow.pw K B n) K.zero))))
  lib_ring

theorem pj_two (a b : V) (j : Nat) : pj K [a, b] j = K.add (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j) := by
  show K.add (LibTlatUpPow.pw K a j) (K.add (LibTlatUpPow.pw K b j) K.zero) = _
  lib_ring

/-- **The Adams recursion for a GL2 parameter.** -/
theorem adams_rec (a b : V) (j n : Nat) :
    pj K [a, b] (j * (n + 2))
      = K.add (K.mul (pj K [a, b] j) (pj K [a, b] (j * (n + 1))))
          (K.neg (K.mul (LibTlatUpPow.pw K (K.mul a b) j) (pj K [a, b] (j * n)))) := by
  rw [← pj_psi, ← pj_psi, ← pj_psi]
  show pj K [LibTlatUpPow.pw K a j, LibTlatUpPow.pw K b j] (n + 2) = _
  rw [rec2, pj_two K a b j, pw_hom]
  rfl

theorem adams2 (a b : V) (j : Nat) :
    pj K [a, b] (j + j)
      = K.add (K.mul (pj K [a, b] j) (pj K [a, b] j)) (K.neg (K.add (LibTlatUpPow.pw K (K.mul a b) j) (LibTlatUpPow.pw K (K.mul a b) j))) := by
  have h := adams_rec K a b j 0
  rw [show j * (0 + 2) = j + j from by lib_nat, show j * (0 + 1) = j from by lib_nat] at h
  rw [h]
  show _ = K.add _ (K.neg (K.add _ _))
  have e : pj K [a, b] (j * 0) = K.add K.one (K.add K.one K.zero) := by
    show K.add (LibTlatUpPow.pw K a 0) (K.add (LibTlatUpPow.pw K b 0) K.zero) = _; rfl
  rw [e]; lib_ring

theorem adams3 (a b : V) (j : Nat) :
    pj K [a, b] (j + j + j)
      = K.add (K.mul (pj K [a, b] j) (K.mul (pj K [a, b] j) (pj K [a, b] j)))
          (K.neg (K.mul (K.add (K.add (LibTlatUpPow.pw K (K.mul a b) j) (LibTlatUpPow.pw K (K.mul a b) j)) (LibTlatUpPow.pw K (K.mul a b) j))
            (pj K [a, b] j))) := by
  have h := adams_rec K a b j 1
  rw [show j * (1 + 2) = j + j + j from by lib_nat, show j * (1 + 1) = j + j from by lib_nat,
    show j * 1 = j from by lib_nat, adams2] at h
  rw [h]; lib_ring

theorem pw_one' (j : Nat) : LibTlatUpPow.pw K K.one j = K.one := LibEsymAltKPow.pw_one K j

theorem su2_adams2 (a b : V) (hab : K.mul a b = K.one) (j : Nat) :
    pj K [a, b] (j + j) = K.add (K.mul (pj K [a, b] j) (pj K [a, b] j)) (K.neg (K.add K.one K.one)) := by
  rw [adams2, hab, pw_one']

theorem su2_adams3 (a b : V) (hab : K.mul a b = K.one) (j : Nat) :
    pj K [a, b] (j + j + j)
      = K.add (K.mul (pj K [a, b] j) (K.mul (pj K [a, b] j) (pj K [a, b] j)))
          (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (pj K [a, b] j))) := by
  rw [adams3, hab, pw_one']
end

end LibEsymAdamsGL2

#print axioms LibEsymAdamsGL2.pj_psi
#print axioms LibEsymAdamsGL2.rec2
#print axioms LibEsymAdamsGL2.pj_two
#print axioms LibEsymAdamsGL2.adams_rec
#print axioms LibEsymAdamsGL2.adams2
#print axioms LibEsymAdamsGL2.adams3
#print axioms LibEsymAdamsGL2.su2_adams2
#print axioms LibEsymAdamsGL2.su2_adams3

#print axioms LibEsymAdamsGL2.pw_one'
