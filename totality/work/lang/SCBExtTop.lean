/-
  lang/SCBExtTop — SC_MAP step S4c on the exterior model (the top degree is one-dimensional). In the basis e_s of
  Λ^*(R^(2g)) = (Λ^*(R^2))^(⊗g) of lang/SCBExtEnc (digit lists s of length g, digits 0–3 of degrees 0, 1, 1, 2), the
  defect Df s = Σ (2 − deg digit) satisfies deg e_s + Df s = 2g (deg_df); so a basis vector of degree 2g has defect 0,
  all its digits are 3, and it is the top class e_top of lang/SCBExtPD:
      Valid g s,  deg e_s = 2g  ⇒  s = top g                                                       (top_unique)
      top g is valid of degree 2g                                                                 (top_valid, deg_top)
  the analogue of "H^(2g) is spanned by the fundamental class".
    dft, Df, ddft, deg_df, cancel0, add_eq_zero_l, dft_zero, top_of_df, top_unique, top_valid, deg_top
  Lean 4 core plus lang/SCBExtDeg; proofs by structural recursion, no axioms.
-/
import lang.SCBExtDeg

namespace SCBExtTop

open SCBExtMul SCBExtEnc SCBExtStar SCBExtPD SCBExtDeg

/-- the defect 2 − deg of a digit. -/
def dft : Nat → Nat
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | _ + 4 => 0

/-- the total defect of a digit list. -/
def Df : List Nat → Nat
  | [] => 0
  | a :: s => dft a + Df s

theorem ddft : ∀ d : Nat, d < 4 → dgd d + dft d = 2
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | d + 4, h => (lt4_absurd d h).elim

/-- **deg e_s + Df s = 2g.** -/
theorem deg_df : ∀ g s, Valid g s → D s + Df s = g + g
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: s, h => by
    have h' : d < 4 ∧ Valid g s := h
    show (dgd d + D s) + (dft d + Df s) = (g + 1) + (g + 1)
    rw [rearr, ddft d h'.1, deg_df g s h'.2, two_g g]

theorem cancel0 : ∀ n m : Nat, n + m = n → m = 0
  | 0, m, h => by
    rw [zadd m] at h
    exact h
  | n + 1, m, h => by
    rw [sadd n m] at h
    exact Nat.noConfusion h (fun e => cancel0 n m e)

theorem add_eq_zero_l : ∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0
  | _, 0, h => ⟨h, rfl⟩
  | _, _ + 1, h => Nat.noConfusion h

theorem dft_zero : ∀ d : Nat, d < 4 → dft d = 0 → d = 3
  | 0, _, h => Nat.noConfusion h
  | 1, _, h => Nat.noConfusion h
  | 2, _, h => Nat.noConfusion h
  | 3, _, _ => rfl
  | d + 4, h, _ => (lt4_absurd d h).elim

theorem top_of_df : ∀ g s, Valid g s → Df s = 0 → s = top g
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => False.elim h
  | _ + 1, [], h, _ => False.elim h
  | g + 1, d :: s, h, h0 => by
    have h' : d < 4 ∧ Valid g s := h
    have k := add_eq_zero_l (dft d) (Df s) h0
    show d :: s = 3 :: top g
    rw [dft_zero d h'.1 k.1, top_of_df g s h'.2 k.2]

/-- **a basis vector of degree 2g is the top class.** -/
theorem top_unique (g : Nat) (s : List Nat) (hv : Valid g s) (hd : D s = g + g) : s = top g := by
  have k := deg_df g s hv
  rw [hd] at k
  exact top_of_df g s hv (cancel0 (g + g) (Df s) k)

theorem top_valid : ∀ g, Valid g (top g)
  | 0 => trivial
  | g + 1 => ⟨Nat.le.refl, top_valid g⟩

theorem deg_top : ∀ g, D (top g) = g + g
  | 0 => rfl
  | g + 1 => by
    show 2 + D (top g) = (g + 1) + (g + 1)
    rw [deg_top g, two_g g]

end SCBExtTop

#print axioms SCBExtTop.dft
#print axioms SCBExtTop.Df
#print axioms SCBExtTop.ddft
#print axioms SCBExtTop.deg_df
#print axioms SCBExtTop.cancel0
#print axioms SCBExtTop.add_eq_zero_l
#print axioms SCBExtTop.dft_zero
#print axioms SCBExtTop.top_of_df
#print axioms SCBExtTop.top_unique
#print axioms SCBExtTop.top_valid
#print axioms SCBExtTop.deg_top
