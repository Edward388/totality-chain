/-
  T330 piece 3095. found/Pnp3095 -- H67 route (i), MagU piece MU3c-22b: the point-code bound from the input.
  On a state with the invariant InvL the context cR is no longer than the state (cR_le_st, from inp_len of Pnp3084).
  So if the context holds at least |z| bits and the candidate point codes are bounded by a polynomial in |z|, they
  are bounded by the same polynomial in the state length (hPQ_of, by pe_mono). This discharges the hypothesis hPQ of
  cf_loopP (Pnp3093).
    * cR_le_st, hPQ_of.
  CIC dependence: none.
-/
import found.Pnp3094
namespace Found.Pnp3095
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp3028 (CT)
open Found.Pnp3080 (InvL)
open Found.Pnp3084 (inp_len)

variable {T : Ty}

theorem ar (a b c d : Nat) : c <= 4 * a + 4 * b + 2 * c + 2 * d + 12 := by
  have e : 4 * a + 4 * b + 2 * c + 2 * d + 12 = c + (4 * a + 4 * b + c + 2 * d + 12) := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem cR_le_st (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) :
    cR.length <= s.length :=
  match h with
  | Exists.intro _ hy => by
    rw [hy.1, inp_len]
    exact ar _ _ _ _

/-- **the point-code bound in the state length.** -/
theorem hPQ_of (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s z : List Bool) (h : InvL Bd xs ys cR s)
    (hz : z.length <= cR.length) (PF : Nat) (Qp : PE) (b6 : PF <= pe Qp z.length) : PF <= pe Qp s.length :=
  Nat.le_trans b6 (pe_mono _ _ (Nat.le_trans hz (cR_le_st Bd xs ys cR s h)) Qp)

end Found.Pnp3095

#print axioms Found.Pnp3095.ar
#print axioms Found.Pnp3095.cR_le_st
#print axioms Found.Pnp3095.hPQ_of
