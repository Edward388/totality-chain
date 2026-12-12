/-
  lib/TraceBridge.lean — T46 shared library: MatTrace in the LibMat form used by the character-polynomial files.
    tr_eq_trace             MatTrace.tr K n A = LibMat.trace (toSemi K) n A
    mcomp_eq_mmul           HomMod.mcomp K n A B = LibMat.mmul (toSemi K) n A B
    trace_mmul_comm         trace (A B) = trace (B A)              (square, LibMat form)
    trace_conj              P Q = I ⇒ trace (Q A P) = trace A
    c1_conj                 P Q = I ⇒ c₁(Q A P) = c₁(A)            (CharPolyC.c 1 = trace)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MatTrace
import lib.CharPolyC

namespace LibTraceBridge
open DetChain LibSemi LibSum LibMat LibHomMod LibMatTrace

variable {R : Type} (K : CRing R)

theorem tr_eq_trace (n : Nat) (A : Nat → Nat → R) : tr K n A = trace (toSemi K) n A := rfl

theorem mcomp_eq_mmul (n : Nat) (A B : Nat → Nat → R) : mcomp K n A B = mmul (toSemi K) n A B := rfl

/-- **trace (AB) = trace (BA).** -/
theorem trace_mmul_comm (n : Nat) (A B : Nat → Nat → R) :
    trace (toSemi K) n (mmul (toSemi K) n A B) = trace (toSemi K) n (mmul (toSemi K) n B A) :=
  tr_comm K n n A B

theorem trace_conj (n : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i l, i < n → l < n → mmul (toSemi K) n P Q i l = ident (toSemi K) i l) :
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n Q A) P) = trace (toSemi K) n A :=
  tr_conj K n A P Q hPQ

/-- **The coefficient c₁ of the characteristic polynomial is a similarity invariant.** -/
theorem c1_conj (n : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i l, i < n → l < n → mmul (toSemi K) n P Q i l = ident (toSemi K) i l) :
    LibCharPolyC.c K 1 n (mmul (toSemi K) n (mmul (toSemi K) n Q A) P) = LibCharPolyC.c K 1 n A := by
  exact (LibCharPolyC.c1 K n _).trans ((trace_conj K n A P Q hPQ).trans (LibCharPolyC.c1 K n A).symm)

end LibTraceBridge

#print axioms LibTraceBridge.tr_eq_trace
#print axioms LibTraceBridge.mcomp_eq_mmul
#print axioms LibTraceBridge.trace_mmul_comm
#print axioms LibTraceBridge.trace_conj
#print axioms LibTraceBridge.c1_conj
