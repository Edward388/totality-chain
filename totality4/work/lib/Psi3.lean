/-
  lib/Psi3.lean — T46 shared library (G1099): 3-dissection of Ramanujan's ψ.

    tri_3c1   tri(3c+1) = 3·p(c),   tri_3c2   tri(3c+2) = 1 + 9·tri(c+1),   tri_3c3   tri(3c+3) = 3·p(−(c+1))      (p = Cl6Term.C1)
    psi3      Σ_{i<3N} y^{tri(i+1)} = Σ_{c<N} y^{3p(c)} + Σ_{c<N} y^{3p(−(c+1))} + y·Σ_{c<N} y^{9·tri(c+1)}
              i.e. ψ(y) = Σ_{σ∈ℤ} y^{3σ(3σ+1)/2} + y·ψ(y⁹)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pent2Split

namespace LibPsi3
open DetChain LibRing LibSum LibSemi LibInt LibQuintTerm LibCl6Term LibQBinom LibQuintProd LibZSplit

theorem nat_half (a b : Nat) (h : a + a = b + b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact absurd h (Nat.ne_of_lt (Nat.add_lt_add hlt hlt))
  | inr hge =>
    cases Nat.lt_or_ge b a with
    | inl hlt => exact absurd h.symm (Nat.ne_of_lt (Nat.add_lt_add hlt hlt))
    | inr hge' => exact Nat.le_antisymm hge' hge

theorem C1_ofNat_dbl (c : Nat) : C1 (Int.ofNat c) + C1 (Int.ofNat c) = c * (3 * c + 1) := by
  apply nat_eq
  show Int.ofNat (C1 (Int.ofNat c)) + Int.ofNat (C1 (Int.ofNat c)) = Int.ofNat c * (3 * Int.ofNat c + 1)
  rw [show Int.ofNat (C1 (Int.ofNat c)) + Int.ofNat (C1 (Int.ofNat c)) = 2 * Int.ofNat (C1 (Int.ofNat c)) by lib_int, c2_C1]

theorem C1_neg_dbl (c : Nat) : C1 (- Int.ofNat (c + 1)) + C1 (- Int.ofNat (c + 1)) = (c + 1) * (3 * c + 2) := by
  apply nat_eq
  show Int.ofNat (C1 (- Int.ofNat (c + 1))) + Int.ofNat (C1 (- Int.ofNat (c + 1))) = Int.ofNat (c + 1) * (3 * Int.ofNat c + 2)
  rw [show Int.ofNat (C1 (- Int.ofNat (c + 1))) + Int.ofNat (C1 (- Int.ofNat (c + 1))) = 2 * Int.ofNat (C1 (- Int.ofNat (c + 1))) by lib_int, c2_C1]
  show -(Int.ofNat c + 1) * (3 * -(Int.ofNat c + 1) + 1) = (Int.ofNat c + 1) * (3 * Int.ofNat c + 2); lib_int

theorem tri_3c1 (c : Nat) : tri (3 * c + 1) = 3 * C1 (Int.ofNat c) := by
  apply nat_half
  rw [show 3 * C1 (Int.ofNat c) + 3 * C1 (Int.ofNat c) = 3 * (C1 (Int.ofNat c) + C1 (Int.ofNat c)) by lib_nat, C1_ofNat_dbl,
    show 3 * c + 1 = (3 * c) + 1 from rfl, tri_dbl (3 * c)]
  lib_nat

theorem tri_3c3 (c : Nat) : tri (3 * c + 3) = 3 * C1 (- Int.ofNat (c + 1)) := by
  apply nat_half
  rw [show 3 * C1 (- Int.ofNat (c + 1)) + 3 * C1 (- Int.ofNat (c + 1)) = 3 * (C1 (- Int.ofNat (c + 1)) + C1 (- Int.ofNat (c + 1))) by lib_nat, C1_neg_dbl,
    show 3 * c + 3 = (3 * c + 2) + 1 by lib_nat, tri_dbl (3 * c + 2)]
  lib_nat

theorem tri_3c2 (c : Nat) : tri (3 * c + 2) = 1 + 9 * tri (c + 1) := by
  apply nat_half
  rw [show 3 * c + 2 = (3 * c + 1) + 1 by lib_nat, tri_dbl (3 * c + 1),
    show 1 + 9 * tri (c + 1) + (1 + 9 * tri (c + 1)) = 2 + 9 * (tri (c + 1) + tri (c + 1)) by lib_nat, tri_dbl c]
  lib_nat

variable {R : Type} (K : CRing R) (y : R)

/-- **ψ 3-dissection**, finite form. -/
theorem psi3 (N : Nat) :
    sum (toSemi K) (fun i => pw K y (tri (i + 1))) (rng (3 * N))
      = K.add (K.add (sum (toSemi K) (fun c => pw K y (3 * C1 (Int.ofNat c))) (rng N))
                    (sum (toSemi K) (fun c => pw K y (3 * C1 (- Int.ofNat (c + 1)))) (rng N)))
          (K.mul y (sum (toSemi K) (fun c => pw K y (9 * tri (c + 1))) (rng N))) := by
  rw [sum_three K _ N]
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun c => ?_) _)
    (Eq.trans (sum_add (toSemi K) _ _ _) (congr (congrArg K.add (sum_add (toSemi K) _ _ _)) (mul_sum (toSemi K) _ _ _).symm))
  show K.add (K.add (pw K y (tri (3 * c + 1))) (pw K y (tri (3 * c + 1 + 1)))) (pw K y (tri (3 * c + 2 + 1)))
    = K.add (K.add (pw K y (3 * C1 (Int.ofNat c))) (pw K y (3 * C1 (- Int.ofNat (c + 1))))) (K.mul y (pw K y (9 * tri (c + 1))))
  rw [tri_3c1, show 3 * c + 1 + 1 = 3 * c + 2 from rfl, tri_3c2, show 3 * c + 2 + 1 = 3 * c + 3 from rfl, tri_3c3,
    LibLucasDbl.pw_add' K y 1 (9 * tri (c + 1))]
  show _ = K.add _ (K.mul y _)
  show K.add (K.add _ (K.mul (K.mul K.one y) _)) _ = _
  lib_ring

end LibPsi3

#print axioms LibPsi3.tri_3c1
#print axioms LibPsi3.tri_3c2
#print axioms LibPsi3.tri_3c3
#print axioms LibPsi3.psi3

#print axioms LibPsi3.nat_half
#print axioms LibPsi3.C1_ofNat_dbl
#print axioms LibPsi3.C1_neg_dbl
