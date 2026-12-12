/-
  lib/PtFrobIter.lean — T46 shared library: iterated Frobenius on R[x] in characteristic p.
    fr_add, fr_mul, fr_neg, fr_one   a ↦ a^p is a ring map of R
    compT_Xid                        f(x) composed with x is f
    pw_succ'                         (p)^(e+1) = p · p^e
    frobT_iter                       coefficients fixed by a ↦ a^p  ⇒  f^(p^e) = f(x^(p^e))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFrobDer

namespace LibPtFrobIter
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtComp LibPtMap LibPtMapComp LibPtPow LibPtFrob LibPtFrobRoot

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem compT_Xid_list : ∀ l : List R, compT K (Xp K) (emb K l) = emb K l
  | [] => rfl
  | c :: l => by rw [LibPtCompMonic.compT_cons, compT_Xid_list l, LibPtFactor.emb_cons]

theorem compT_Xid (f : Pt K) : compT K (Xp K) f = f := by
  rw [← LibPtDomain.emb_self K f, compT_Xid_list]

theorem pw_succ' (p : Nat) : ∀ e : Nat, p ^ (e + 1) = p * p ^ e
  | 0 => by show 1 * p = p * 1; lib_nat
  | e + 1 => by
    show p ^ (e + 1) * p = p * (p ^ e * p)
    rw [pw_succ' p e]; generalize p ^ e = u; lib_nat

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem fr_add (a b : R) : fr K k (K.add a b) = K.add (fr K k a) (fr K k b) := LibFrob.frob_add K k hp hc a b

omit [DecidableEq R] in
theorem fr_mul (a b : R) : fr K k (K.mul a b) = K.mul (fr K k a) (fr K k b) := LibEuler.mul_pw_r K a b (k + 1)

omit [DecidableEq R] in
include hp hc in
theorem fr_neg (a : R) : fr K k (K.neg a) = K.neg (fr K k a) := frob_neg K k hp hc a

omit [DecidableEq R] in
theorem fr_one : fr K k K.one = K.one := by
  show pw K K.one (k + 1) = K.one
  have : ∀ n, pw K K.one n = K.one := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => show K.mul (pw K K.one n) K.one = K.one; rw [ih]; lib_ring
  exact this (k + 1)

include hp hc in
/-- **Iterated Frobenius:** coefficients fixed by a ↦ a^p ⇒ f^(p^e) = f(x^(p^e)). -/
theorem frobT_iter (f : Pt K) (hf : ∀ j, fr K k (cf K f.1 j) = cf K f.1 j) :
    ∀ e : Nat, pw (polyR K) f ((k + 1) ^ e) = compT K (pw (polyR K) (Xp K) ((k + 1) ^ e)) f
  | 0 => by
    rw [show (k + 1) ^ 0 = 1 from rfl, pw_one, pw_one, compT_Xid]
  | e + 1 => by
    rw [pw_succ', LibEuler.pw_mul_r, LibEuler.pw_mul_r (polyR K) (Xp K), frobT_fixed K k hp hc f hf,
      pw_powT, ← compT_pow, ← pw_powT, frobT_iter f hf e, compT_assoc, pw_powT K (Xp K) ((k + 1) ^ e),
      compT_pow, compT_X, ← pw_powT]

end LibPtFrobIter

#print axioms LibPtFrobIter.compT_Xid_list
#print axioms LibPtFrobIter.compT_Xid
#print axioms LibPtFrobIter.pw_succ'
#print axioms LibPtFrobIter.fr_add
#print axioms LibPtFrobIter.fr_mul
#print axioms LibPtFrobIter.fr_neg
#print axioms LibPtFrobIter.fr_one
#print axioms LibPtFrobIter.frobT_iter
