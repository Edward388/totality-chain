/-
  lang/SCBExtDegBd — SC_MAP step S4c/S4d on the exterior model (degrees are bounded by 2g). In the basis e_s of
  Λ^*(R^(2g)) (lang/SCBExtEnc), the dual digit has degree equal to the defect (dgd_sd), so
      deg e_(σ s) = Df s                                                                           (deg_sig_df)
      deg e_s ≤ 2g                                                                                 (deg_le)
  with Df of lang/SCBExtTop: the cohomology of the exterior model lives in degrees 0 … 2g, and Poincaré duality σ sends
  degree i to the defect 2g − i (lang/SCBExtDeg).
    le_add, dgd_sd, deg_sig_df, deg_le
  Lean 4 core plus lang/SCBExtTop; proofs by structural recursion, no axioms.
-/
import lang.SCBExtTop

namespace SCBExtDegBd

open SCBExtMul SCBExtEnc SCBExtStar SCBExtPD SCBExtDeg SCBExtTop

theorem le_add (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (le_add a b)

theorem dgd_sd : ∀ d : Nat, d < 4 → dgd (sd d) = dft d
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | d + 4, h => (lt4_absurd d h).elim

/-- **deg e_(σ s) is the defect of s.** -/
theorem deg_sig_df : ∀ g s, Valid g s → D (sig s) = Df s
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: s, h => by
    have h' : d < 4 ∧ Valid g s := h
    show dgd (sd d) + D (sig s) = dft d + Df s
    rw [dgd_sd d h'.1, deg_sig_df g s h'.2]

/-- **deg e_s ≤ 2g.** -/
theorem deg_le (g : Nat) (s : List Nat) (h : Valid g s) : D s ≤ g + g := by
  rw [← deg_df g s h]
  exact le_add (D s) (Df s)

end SCBExtDegBd

#print axioms SCBExtDegBd.le_add
#print axioms SCBExtDegBd.dgd_sd
#print axioms SCBExtDegBd.deg_sig_df
#print axioms SCBExtDegBd.deg_le
