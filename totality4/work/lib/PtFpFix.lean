/-
  lib/PtFpFix.lean — T46 shared library: the fixed points of the Frobenius are the prime field. In a ring R of
  characteristic p without zero divisors (1 ≠ 0):
    mem_or        a ∈ l or a differs from every entry (decidable equality)
    fix_prime     a^p = a ⇒ a = castN i for some i < p
    prime_fix     (castN i)^p = castN i
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtXpX

namespace LibPtFpFix
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibPtRoots LibCastNChar LibPtXpX

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem mem_or (a : R) : ∀ l : List R, a ∈ l ∨ ∀ b, b ∈ l → b ≠ a
  | [] => Or.inr (fun _ h => nomatch h)
  | c :: l =>
    if h : c = a then Or.inl (h ▸ List.Mem.head l)
    else match mem_or a l with
      | Or.inl hm => Or.inl (List.Mem.tail c hm)
      | Or.inr hn => Or.inr (fun b hb => by
          cases hb with
          | head => exact h
          | tail _ hb' => exact hn b hb')

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **a^p = a ⇒ a lies in the prime field {0, 1, …, p − 1}.** -/
theorem fix_prime (hK : NoZD K) (h10 : K.one ≠ K.zero) (a : R) (h : pw K a (k + 1) = a) :
    ∃ i, i < k + 1 ∧ a = castN K i := by
  cases mem_or a (fpl K (k + 1)) with
  | inl hm => exact mem_fpl K (k + 1) a hm
  | inr hn =>
    apply absurd _ (LibPtLagrange.evP_prodLin_ne K hK h10 a (fpl K (k + 1)) hn)
    rw [← xpx_split K k hp hc hK h10, evP_xpx, h]; generalize a = u; lib_ring

omit [DecidableEq R] in
include hp hc in
theorem prime_fix (i : Nat) : pw K (castN K i) (k + 1) = castN K i := LibFrobCastZ.castN_frob K k hp hc i

end LibPtFpFix

#print axioms LibPtFpFix.mem_or
#print axioms LibPtFpFix.fix_prime
#print axioms LibPtFpFix.prime_fix
