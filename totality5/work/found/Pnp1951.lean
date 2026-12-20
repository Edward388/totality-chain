/-
  T330 piece 1951. found/Pnp1951 -- the record windows RecsAt (Pnp1431) from one instruction list (route (a)-2,
  concrete checker H10-k): record i is the window record list RecWinEL (Pnp1935) held at o + D * i and ending at
  o + D * (i + 1); every record has length D (hypothesis hD), and the inner label Y + 47 of each record differs
  from the outside label Nn (hypothesis hN, the side condition in the definition of RecWinE).

  recE, recE_len, RecsL, RecsAt_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1935
import found.Pnp1932

namespace Found.Pnp1951

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1932 (famL fam_at)

/-- Record i, held at x and ending at x + D. -/
def recE (k R T Nn D : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) (x i : Nat) : List IIns :=
  Found.Pnp1935.RecWinEL x k R i T (x + D) Nn (C0 i) (C1 i) (Ps i) (K0 i) (P1 i) (P2 i) (Hh i)

theorem recE_len (k R T Nn D : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool)
    (hD : forall i, 2 * (Hh i).length + 2 * (Ps i).length + (K0 i).length + (P1 i).length + (P2 i).length + 3 * (C0 i).length + 3 * (C1 i).length + 1938 = D) (x i : Nat) :
    (recE k R T Nn D C0 C1 Ps K0 P1 P2 Hh x i).length = D := by
  unfold recE
  rewrite [Found.Pnp1935.RecWinEL_len]
  exact hD i

/-- The n records as one list. -/
def RecsL (o k R T Nn D n : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) : List IIns :=
  famL (recE k R T Nn D C0 C1 Ps K0 P1 P2 Hh) o D n

theorem RecsAt_of_code (q : List IIns) (o k R T Nn D n : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool)
    (hD : forall i, 2 * (Hh i).length + 2 * (Ps i).length + (K0 i).length + (P1 i).length + (P2 i).length + 3 * (C0 i).length + 3 * (C1 i).length + 1938 = D)
    (hN : forall i, i < n -> Nat.beq (((o + D * i) + 2 * (Hh i).length + (K0 i).length + (P1 i).length + (P2 i).length + 2 * (C0 i).length + 2 * (C1 i).length + 1431) + 47) Nn = false)
    (h : CodeAt q o (RecsL o k R T Nn D n C0 C1 Ps K0 P1 P2 Hh)) :
    Found.Pnp1431.RecsAt q (fun i => o + D * i) k R T Nn n C0 C1 Ps K0 P1 P2 Hh := fun i hi => by
  have t := fam_at q (recE k R T Nn D C0 C1 Ps K0 P1 P2 Hh) o D n (recE_len k R T Nn D C0 C1 Ps K0 P1 P2 Hh hD) h i hi
  have u := Found.Pnp1935.RecWinE_of_code q (o + D * i) k R i T (o + D * i + D) Nn (C0 i) (C1 i) (Ps i) (K0 i) (P1 i) (P2 i) (Hh i) t (hN i hi)
  have eq : o + D * i + D = o + D * (i + 1) := Nat.add_assoc o (D * i) D
  rewrite [eq] at u
  exact u

end Found.Pnp1951

#print axioms Found.Pnp1951.recE
#print axioms Found.Pnp1951.recE_len
#print axioms Found.Pnp1951.RecsL
#print axioms Found.Pnp1951.RecsAt_of_code
