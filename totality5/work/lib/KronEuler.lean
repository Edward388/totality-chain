/-
  lib/KronEuler.lean — T46 shared library, cycle 488 (G148, G149): local factors of A⊗I, I⊗B.

  Any commutative ring, A (n×n), B (m×m), n = n'+1, m = m'+1, flattening fl (m'+1):
    id_split     I_{pq} = I_{i(p)i(q)} · I_{j(p)j(q)}
    euler_AI     det(I − x·(A⊗I_m)) = det(I − xA)^m
    euler_IB     det(I − x·(I_n⊗B)) = det(I − xB)^n
  (I − x(A⊗I) = (I − xA)⊗I entrywise, KronDetGen.det_kron with the identity matrix (det = 1).
   Rankin–Selberg of GL_n × GL_1 (trivial) = m-fold L-factor.)
  Lean 4 core only, no axioms.
-/
import lib.SimInv

namespace LibKronEuler
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibDivModOwn LibKronDetGen LibEulerSum

variable {R : Type} (K : CRing R)

theorem id_split (m' p q : Nat) :
    idM K p q = K.mul (idM K (dm (m' + 1) p).1 (dm (m' + 1) q).1) (idM K (dm (m' + 1) p).2 (dm (m' + 1) q).2) := by
  show indK (toSemi K) (decide (p = q)) = K.mul (indK (toSemi K) (decide ((dm (m' + 1) p).1 = (dm (m' + 1) q).1)))
      (indK (toSemi K) (decide ((dm (m' + 1) p).2 = (dm (m' + 1) q).2)))
  have hp' := dm_inv m' p
  have hq' := dm_inv m' q
  cases Nat.decEq (dm (m' + 1) p).1 (dm (m' + 1) q).1 with
  | isTrue e1 =>
    cases Nat.decEq (dm (m' + 1) p).2 (dm (m' + 1) q).2 with
    | isTrue e2 =>
      have : p = q := by rw [← hp'.1, ← hq'.1, e1, e2]
      rw [decide_eq_true e1, decide_eq_true e2, decide_eq_true this]; show K.one = K.mul K.one K.one; lib_ring
    | isFalse e2 =>
      rw [decide_eq_false e2, decide_eq_false (fun (h : p = q) => e2 (by rw [h]))]
      show K.zero = K.mul _ K.zero; lib_ring
  | isFalse e1 =>
    rw [decide_eq_false e1, decide_eq_false (fun (h : p = q) => e1 (by rw [h]))]
    show K.zero = K.mul K.zero _; lib_ring

/-- **det(I − x(A⊗I_m)) = det(I − xA)^m.** -/
theorem euler_AI (A : Nat → Nat → R) (n' m' : Nat) (x : R) :
    det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K A (idM K))) x)
      = pw K (det K (n' + 1) (imx K A x)) (m' + 1) := by
  rw [show det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K A (idM K))) x)
      = det K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K (imx K A x) (idM K))) from
    det_ext K _ _ _ (fun p q _ _ => by
      show K.add (idM K p q) (K.neg (K.mul x (K.mul (A (dm (m' + 1) p).1 (dm (m' + 1) q).1) (idM K (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
        = K.mul (K.add (idM K (dm (m' + 1) p).1 (dm (m' + 1) q).1) (K.neg (K.mul x (A (dm (m' + 1) p).1 (dm (m' + 1) q).1))))
          (idM K (dm (m' + 1) p).2 (dm (m' + 1) q).2)
      rw [id_split K m' p q]; lib_ring)]
  rw [det_kron, det_ident, LibFinFourier.pw_one]; lib_ring

/-- **det(I − x(I_n⊗B)) = det(I − xB)^n.** -/
theorem euler_IB (B : Nat → Nat → R) (n' m' : Nat) (x : R) :
    det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K (idM K) B)) x)
      = pw K (det K (m' + 1) (imx K B x)) (n' + 1) := by
  rw [show det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K (idM K) B)) x)
      = det K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K (idM K) (imx K B x))) from
    det_ext K _ _ _ (fun p q _ _ => by
      show K.add (idM K p q) (K.neg (K.mul x (K.mul (idM K (dm (m' + 1) p).1 (dm (m' + 1) q).1) (B (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
        = K.mul (idM K (dm (m' + 1) p).1 (dm (m' + 1) q).1)
          (K.add (idM K (dm (m' + 1) p).2 (dm (m' + 1) q).2) (K.neg (K.mul x (B (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
      rw [id_split K m' p q]; lib_ring)]
  rw [det_kron, det_ident, LibFinFourier.pw_one]; lib_ring

end LibKronEuler

#print axioms LibKronEuler.id_split
#print axioms LibKronEuler.euler_AI
#print axioms LibKronEuler.euler_IB
