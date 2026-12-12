/-
  lang/SCLamEig — SC_MAP step S11-B4c-4a (separating the strings in one degree): on a Lefschetz string of length
  m + 1 centred at the middle degree (m = 2j + s for the class e_j in degree d − s, so that L^s e_j = e_(m−j)),
  the algebraic operator Λ L acts on e_j by
      (Λ L v)_j = cc(m, j + 1) v_j,   cc(2j + s, j + 1) = (j + 1)(j + s)                              (lam_L, eig_center)
  and the eigenvalue f(j) = (j + 1)(j + s) is strictly increasing in j:
      f(j + r + 1) = f(j) + (r + 1)(2j + s + r + 2)                                                (eig_step)
      f(j) = f(j′) ⇒ j = j′                                                                         (eig_inj)
  So in each degree the strings are separated by the eigenvalues of Λ L, and the Lagrange projectors of
  lang/SCBC (polynomials in Λ L, algebraic when Λ is) split H^(d−s) by string; on each piece L^s is inverted by
  c^(−1) Λ^s (lang/SCLamPow).
    lam_L, eig_center, eig_step, add_succ_ne, eig_inj
  Lean 4 core plus lang/SCLam, lang/SCLamSum (dich), lib/IntRing (lib_int), lib/Semi (lib_nat); proofs by hand,
  no axioms.
-/
import lang.SCLam
import lang.SCLamSum
import lib.IntRing
import lib.Semi

namespace SCLamEig

open SCLam

/-- **Λ L is diagonal on the string.** -/
theorem lam_L (m : Int) (v : Nat → Int) (j : Nat) : Lam m (Lop v) j = cc m (Int.ofNat (j + 1)) * v j := rfl

/-- **the eigenvalue at the class e_j of a centred string.** -/
theorem eig_center (j s : Nat) : cc (Int.ofNat (2 * j + s)) (Int.ofNat (j + 1)) = Int.ofNat ((j + 1) * (j + s)) := by
  have e1 : Int.ofNat (2 * j + s) = Int.ofNat (j + 1) + Int.ofNat (j + s) - 1 := by
    have e2 : 2 * j + s + 1 = (j + 1) + (j + s) := by lib_nat
    have e3 : Int.ofNat (2 * j + s) + 1 = Int.ofNat (j + 1) + Int.ofNat (j + s) := congrArg Int.ofNat e2
    calc Int.ofNat (2 * j + s) = Int.ofNat (2 * j + s) + 1 - 1 := by lib_int
      _ = Int.ofNat (j + 1) + Int.ofNat (j + s) - 1 := by rw [e3]
  rw [e1]
  show Int.ofNat (j + 1) * (Int.ofNat (j + 1) + Int.ofNat (j + s) - 1 - Int.ofNat (j + 1) + 1)
    = Int.ofNat (j + 1) * Int.ofNat (j + s)
  lib_int

/-- **the eigenvalue grows strictly.** -/
theorem eig_step (j s r : Nat) :
    (j + r + 1 + 1) * (j + r + 1 + s) = (j + 1) * (j + s) + (r + 1) * (2 * j + s + r + 2) := by
  lib_nat

theorem add_succ_ne : ∀ x k : Nat, x + (k + 1) = x → False
  | 0, k, h => Nat.noConfusion (show Nat.succ (0 + k) = 0 from h)
  | x + 1, k, h => by
    have e : x + 1 + (k + 1) = (x + (k + 1)) + 1 := by lib_nat
    rw [e] at h
    exact add_succ_ne x k (Nat.succ.inj h)

/-- **different positions have different eigenvalues.** -/
theorem eig_inj (s j j' : Nat) (h : (j + 1) * (j + s) = (j' + 1) * (j' + s)) : j = j' := by
  cases SCLamSum.dich j j' with
  | inl hl =>
    obtain ⟨r, hr⟩ := hl
    cases r with
    | zero => exact hr.symm
    | succ r =>
      subst hr
      have h2 : (j + 1) * (j + s) = (j + r + 1 + 1) * (j + r + 1 + s) := h
      rw [eig_step j s r] at h2
      exact (add_succ_ne _ _ ((show (j + 1) * (j + s) + (r * (2 * j + s + r + 2) + (2 * j + s + r + 1) + 1)
        = (j + 1) * (j + s) + (r + 1) * (2 * j + s + r + 2) by lib_nat).trans h2.symm)).elim
  | inr hr =>
    obtain ⟨r, hr⟩ := hr
    rw [hr] at h
    rw [eig_step j' s r] at h
    exact (add_succ_ne _ _ ((show (j' + 1) * (j' + s) + (r * (2 * j' + s + r + 2) + (2 * j' + s + r + 1) + 1)
      = (j' + 1) * (j' + s) + (r + 1) * (2 * j' + s + r + 2) by lib_nat).trans h)).elim

end SCLamEig

#print axioms SCLamEig.lam_L
#print axioms SCLamEig.eig_center
#print axioms SCLamEig.eig_step
#print axioms SCLamEig.add_succ_ne
#print axioms SCLamEig.eig_inj
