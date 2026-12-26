/-
  lang/GalCohInd — LGL Shimura step, piece E4 (Shapiro's lemma for a cyclic group, degree one). Let F be the cyclic
  shift on the induced module M = R^(N+1) (functions on Z/(N+1)): (F x)_0 = x_N, (F x)_(i+1) = x_i. Then
      Σ_(i≤N) (x − F x)_i = 0                                  (norm_cob: coboundaries lie in the norm kernel)
      Σ_(i≤N) m_i = 0  ⇒  m = x − F x with x_i = Σ_(j≤i) m_j     (ind_h1)
  so H^1(Z/(N+1), M) = ker(norm)/(F − 1)M vanishes for induced modules (the Frobenius-cocycle form of lang/GalCohFrob).
    Fsh, tele, norm_cob, ind_h1
  Lean 4 core plus lang/CechH1N (finite sums); proofs by hand (lib_ring), no axioms.
-/
import lang.CechH1N

namespace GalCohInd

open DetChain LibRing CechH1N

section
variable {R : Type} (K : CRing R)

/-- the cyclic shift on R^(N+1). -/
def Fsh (N : Nat) (x : Nat → R) : Nat → R
  | 0 => x N
  | i + 1 => x i

theorem tele (N : Nat) (x : Nat → R) : ∀ r,
    S K (fun i => K.add (x i) (K.neg (Fsh N x i))) (r + 1) = K.add (x r) (K.neg (x N))
  | 0 => by
    show K.add K.zero (K.add (x 0) (K.neg (x N))) = K.add (x 0) (K.neg (x N))
    lib_ring
  | r + 1 => by
    show K.add (S K (fun i => K.add (x i) (K.neg (Fsh N x i))) (r + 1)) (K.add (x (r + 1)) (K.neg (x r)))
      = K.add (x (r + 1)) (K.neg (x N))
    rw [tele N x r]
    lib_ring

/-- **coboundaries (F − 1) x have norm zero.** -/
theorem norm_cob (N : Nat) (x : Nat → R) : S K (fun i => K.add (x i) (K.neg (Fsh N x i))) (N + 1) = K.zero := by
  rw [tele K N x N]
  lib_ring

/-- **H^1 of an induced module vanishes: every m of norm zero is x − F x.** -/
theorem ind_h1 (N : Nat) (m : Nat → R) (hN : S K m (N + 1) = K.zero) : ∀ i,
    K.add (S K m (i + 1)) (K.neg (Fsh N (fun j => S K m (j + 1)) i)) = m i
  | 0 => by
    show K.add (K.add K.zero (m 0)) (K.neg (S K m (N + 1))) = m 0
    rw [hN]
    lib_ring
  | i + 1 => by
    show K.add (K.add (S K m (i + 1)) (m (i + 1))) (K.neg (S K m (i + 1))) = m (i + 1)
    lib_ring

end

end GalCohInd

#print axioms GalCohInd.Fsh
#print axioms GalCohInd.tele
#print axioms GalCohInd.norm_cob
#print axioms GalCohInd.ind_h1
