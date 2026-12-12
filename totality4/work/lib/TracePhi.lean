/-
  lib/TracePhi.lean — T46 shared library (G1631): traces in ℤ[ζ_ℓ] = ℤ[x]/(Φ_ℓ) (ℓ = n + 2, n ≥ 1).

    trP A        Tr(A) ∈ ℤ
    castN_int    castN m = m in ℤ
    trP_c        Tr(c) = (ℓ − 1)·c;   trP_one  Tr(1) = ℓ − 1
    trP_t        Tr(ζ) = −1
    trP_add, trP_cmul
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceQ
import lib.PhiRed

namespace LibTracePhi
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibQMono LibPhiRed LibTraceQ

/-- the trace ℤ[ζ_ℓ] → ℤ -/
def trP (n : Nat) (A : TP Int n) : Int := trQ LibInt.intR n (phig n) (phig_supp n) A

theorem castN_int : ∀ m : Nat, castN LibInt.intR m = Int.ofNat m
  | 0 => rfl
  | m + 1 => by
    show LibInt.intR.add 1 (castN LibInt.intR m) = Int.ofNat (m + 1)
    rw [castN_int m]
    show Int.ofNat (1 + m) = Int.ofNat (m + 1)
    rw [Nat.add_comm 1 m]

theorem trP_add (n : Nat) (A B : TP Int n) : trP n ((phiR n).add A B) = LibInt.intR.add (trP n A) (trP n B) :=
  tr_add LibInt.intR n (phig n) (phig_supp n) A B

theorem trP_cmul (n : Nat) (c : Int) (A : TP Int n) :
    trP n ((phiR n).mul (mono LibInt.intR n 0 c) A) = LibInt.intR.mul c (trP n A) :=
  tr_cmul LibInt.intR n (phig n) (phig_supp n) c A

/-- **Tr(c) = (ℓ − 1)·c.** -/
theorem trP_c (n : Nat) (hn : 1 ≤ n) (c : Int) : trP n (mono LibInt.intR n 0 c) = LibInt.intR.mul (Int.ofNat (n + 1)) c := by
  show trQ LibInt.intR n (phig n) (phig_supp n) _ = _
  rw [tr_c LibInt.intR n (phig n) (phig_supp n) hn c, castN_int]

/-- **Tr(1) = ℓ − 1.** -/
theorem trP_one (n : Nat) (hn : 1 ≤ n) : trP n (phiR n).one = Int.ofNat (n + 1) := by
  rw [show (phiR n).one = mono LibInt.intR n 0 1 from rfl, trP_c n hn 1]
  show LibInt.intR.mul (Int.ofNat (n + 1)) LibInt.intR.one = _
  generalize Int.ofNat (n + 1) = a; lib_ring

/-- **Tr(ζ) = −1.** -/
theorem trP_t (n : Nat) (hn : 1 ≤ n) : trP n (tt LibInt.intR n) = -1 := by
  show trQ LibInt.intR n (phig n) (phig_supp n) _ = _
  rw [tr_t LibInt.intR n (phig n) (phig_supp n) hn, phig_one n n (Nat.le_refl n)]
  rfl

end LibTracePhi

#print axioms LibTracePhi.castN_int
#print axioms LibTracePhi.trP_add
#print axioms LibTracePhi.trP_cmul
#print axioms LibTracePhi.trP_c
#print axioms LibTracePhi.trP_one
#print axioms LibTracePhi.trP_t
