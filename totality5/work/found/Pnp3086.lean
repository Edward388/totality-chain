/-
  T330 piece 3086. found/Pnp3086 -- H67 route (i), MagU piece MU3c-19c: the length of an invariant loop state.
  A state with the invariant InvL (BdS m PB) xs ys cR, where every seed has length at most L, every candidate at
  most K and every point code satisfying PB at most P, has length at most
  4|xs|(2L+2) + 4(12m+6+P) + 2|cR| + 2|ys|(2K+2) + 12 (invL_len, from state_le of Pnp3084 and ct_le of Pnp3085).
  This is the size hypothesis hL of the round loop as an explicit formula.
    * stBound, invL_len.
  CIC dependence: none.
-/
import found.Pnp3085
namespace Found.Pnp3086
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3080 (InvL)
open Found.Pnp3082 (BdS)
open Found.Pnp3084 (state_le)
open Found.Pnp3085 (ct_le)

variable {T : Ty}

/-- the length bound of a loop state. -/
def stBound (nx ny m L K P c : Nat) : Nat :=
  4 * (nx * (2 * L + 2)) + 4 * (12 * m + 6 + P) + 2 * c + 2 * (ny * (2 * K + 2)) + 12

theorem ar (a b B c d : Nat) (h : b <= B) : 4 * a + 4 * b + 2 * c + 2 * d + 12 <= 4 * a + 4 * B + 2 * c + 2 * d + 12 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 4 h))
    (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)

/-- **the length of an invariant loop state.** -/
theorem invL_len (m L K P : Nat) (PB : Ty.D T -> Prop) (hP : forall q, PB q -> (cV (vc T q)).length <= P)
    (xs ys : List (List Bool)) (cR s : List Bool)
    (hx : forall x, List.Mem x xs -> x.length <= L) (hy : forall y, List.Mem y ys -> y.length <= K)
    (h : InvL (BdS m PB) xs ys cR s) : s.length <= stBound xs.length ys.length m L K P cR.length :=
  match h with
  | Exists.intro y hy' => by
    rw [hy'.1]
    exact Nat.le_trans (state_le xs ys _ cR L K hx hy)
      (ar _ _ _ _ _ (ct_le m P PB hP y.1 y.2 hy'.2))

end Found.Pnp3086

#print axioms Found.Pnp3086.ar
#print axioms Found.Pnp3086.invL_len
