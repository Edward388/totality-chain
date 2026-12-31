/-
  lib/DirGL2.lean — T46 shared library, cycle 778 (G703–G705): global GL2 Hecke relation, GL1 (Dirichlet characters), ζ.

    gl2_pp          a(p^j) = χ_j(tr A_p, det A_p)
    gl2_hecke       a(p)·a(p^{k+1}) = a(p^{k+2}) + det(A_p)·a(p^k)      (a(p) means a(p^1))
    gl2_hecke0      a(p)² = a(p²) + det A_p
    Dm1             1×1: det(I − X·ι(c)) = 1 − cX;  gl1_pp: a(p^k) = χ(p)^k
    zeta_one        A_p = (1), a multiplicative ⇒ a(n) = 1 (all n > 0)
  Lean 4 core only, no axioms.
-/
import lib.DirPow

namespace LibDirGL2
open DetChain LibRing LibNewton LibTPoly LibTPChar LibTPInv LibTPDirichlet LibPrimePow

variable {R : Type} (K : CRing R)

theorem gl2_pp (A : Nat → Nat → R) (f : Nat → R) (p : Nat)
    (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 2 A)) j) (j : Nat) :
    f (p ^ j) = LibSU2Char.chi K (LibMat.trace (LibSum.toSemi K) 2 A) (LibDet.det K 2 A) j :=
  (hfl j j (Nat.le_refl j)).trans (LibTPHecke.coeff_hecke2 K j j (Nat.le_refl j) A)

/-- **Global GL2 Hecke relation (at primes).** -/
theorem gl2_hecke (A : Nat → Nat → R) (f : Nat → R) (p : Nat)
    (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 2 A)) j) (k : Nat) :
    K.mul (f (p ^ 1)) (f (p ^ (k + 1))) = K.add (f (p ^ (k + 2))) (K.mul (LibDet.det K 2 A) (f (p ^ k))) := by
  rw [gl2_pp K A f p hfl 1, gl2_pp K A f p hfl (k + 1), gl2_pp K A f p hfl (k + 2), gl2_pp K A f p hfl k,
    ← LibSU2Char.chi_t]
  show K.mul (K.add (K.mul _ K.one) (K.neg (K.mul _ K.zero))) _ = _
  generalize LibSU2Char.chi K (LibMat.trace (LibSum.toSemi K) 2 A) (LibDet.det K 2 A) (k + 1) = a
  generalize LibMat.trace (LibSum.toSemi K) 2 A = t; generalize LibDet.det K 2 A = d; lib_ring

theorem gl2_hecke0 (A : Nat → Nat → R) (f : Nat → R) (p : Nat)
    (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 2 A)) j) :
    K.mul (f (p ^ 1)) (f (p ^ 1)) = K.add (f (p ^ 2)) (LibDet.det K 2 A) := by
  have h := gl2_hecke K A f p hfl 0
  rw [gl2_pp K A f p hfl 0] at h
  rw [h]; show K.add _ (K.mul _ K.one) = _; generalize LibDet.det K 2 A = d; generalize f (p ^ (0 + 2)) = x; lib_ring

/-- 1×1: det(I − X·ιc) = 1 − cX. -/
theorem Dm1 (N : Nat) (c : R) : Dm K N 1 (fun _ _ => c) = LibTPLocal.fac K N c := by
  show (tpR K N).add (LibDet.idM (tpR K N) 0 0 |> fun e => (tpR K N).mul ((tpR K N).mul (LibDet.sg (tpR K N) 0)
      ((tpR K N).add e ((tpR K N).neg ((tpR K N).mul (X K N) (iota K N c))))) (tpR K N).one) (tpR K N).zero = _
  show _ = (tpR K N).add (tpR K N).one ((tpR K N).neg ((tpR K N).mul (iota K N c) (X K N)))
  show (tpR K N).add ((tpR K N).mul ((tpR K N).mul ((tpR K N).one) ((tpR K N).add (tpR K N).one ((tpR K N).neg ((tpR K N).mul (X K N) (iota K N c))))) (tpR K N).one) (tpR K N).zero = _
  generalize X K N = x; generalize iota K N c = a; generalize tpR K N = T; lib_ring

theorem gl1_pp (c : R) (f : Nat → R) (p : Nat)
    (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 1 (fun _ _ => c))) j) (k : Nat) :
    f (p ^ k) = pw K c k := by
  rw [hfl k k (Nat.le_refl k), Dm1, LibTPGeom.coeff_tinv_fac K k c k (Nat.le_refl k)]

/-- **ζ: A_p = (1) ⇒ a = 1.** -/
theorem zeta_one (f : Nat → R) (hf : LibDirConv.Mult K f)
    (hfl : ∀ p j N, Prime p → j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 1 (fun _ _ => K.one))) j) :
    ∀ x, 0 < x → f x = K.one := fun x hx =>
  LibMultUnique.mult_unique K f (fun _ => K.one) hf (fun _ _ _ _ _ => by show K.one = K.mul K.one K.one; lib_ring)
    (fun p k hp => (gl1_pp K K.one f p (fun j N hj => hfl p j N hp hj) k).trans (LibTPHomogOnes.pw_one K k)) x x (Nat.le_refl x) hx

end LibDirGL2

#print axioms LibDirGL2.gl2_hecke
#print axioms LibDirGL2.gl2_hecke0
#print axioms LibDirGL2.gl1_pp
#print axioms LibDirGL2.zeta_one

#print axioms LibDirGL2.gl2_pp
#print axioms LibDirGL2.Dm1
