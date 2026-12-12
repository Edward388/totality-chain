/-
  lib/ChebDvd.lean — T46 shared library: divisibility among Chebyshev polynomials of the second kind and
  commutation of Chebyshev compositions, over any commutative ring:
    cheb_comm     T_m ∘ T_n ≡ T_n ∘ T_m
    u_dvd         U_(m(n+1)+n) ≡ Q · U_n  for Q = U_m ∘ T_(n+1)
    u_dvd_ev      U_(m(n+1)+n)(x) = c · U_n(x) for some c, at every x
    demo_ud       U_1(3) = 6 divides U_5(3) = 6930 over Int
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebUComp
import lib.ResCoprimeDemo

namespace LibChebDvd
open DetChain LibRing LibPoly LibSylvRes LibCfMul LibResCoprime LibPolyComp LibChebPoly LibChebU LibChebComp LibChebUComp

variable {R : Type} (K : CRing R)

/-- **T_m ∘ T_n ≡ T_n ∘ T_m.** -/
theorem cheb_comm (m n : Nat) : CEq K (compP K (chT K n) (chT K m)) (compP K (chT K m) (chT K n)) := fun j => by
  rw [cheb_comp K m n j, cheb_comp K n m j, show m * n = n * m by lib_nat]

/-- **U_n divides U_(m(n+1)+n).** -/
theorem u_dvd (m n : Nat) : ∃ Q : List R, CEq K (chU K (m * (n + 1) + n)) (mulP K Q (chU K n)) :=
  ⟨compP K (chT K (n + 1)) (chU K m), fun j => (u_comp K m n j).symm⟩

theorem u_dvd_ev (m n : Nat) (x : R) : ∃ c : R, ev K (chU K (m * (n + 1) + n)) x = K.mul c (ev K (chU K n) x) := by
  obtain ⟨Q, hQ⟩ := u_dvd K m n
  exact ⟨ev K Q x, (LibResCoprimeDemo.ev_ceq K _ _ hQ x).trans (ev_mulP K x Q (chU K n))⟩

theorem demo_ud : ev LibInt.intR (chU LibInt.intR 1) 3 = 6 ∧ ev LibInt.intR (chU LibInt.intR 5) 3 = 6930 := by decide

end LibChebDvd

#print axioms LibChebDvd.cheb_comm
#print axioms LibChebDvd.u_dvd
#print axioms LibChebDvd.u_dvd_ev
#print axioms LibChebDvd.demo_ud
