/-
  T330 piece 1744. found/Pnp1744 -- the checker's start of an honest item is the true start (route (a)-2,
  PNP_MAP note 91 progress 393, completeness step H6z-3b-8): the start of an item rebuilt by the checker,
  cI wc (Pnp1528), agrees with the true start tops sz (St (u + 1)) on the pc and the registers below T
  through a chain of four steps: cI wc and wc agree (cI_eqv, Pnp1737), wc built on the skeleton table
  agrees with the start built on the true skeleton (win_congr, Pnp1738), the start built on the table
  values agrees on registers below k with the start built on the true values when the values read alike
  (win_vals, Pnp1741; vals_read from mapFst_lookG and read_look, Pnp1742), and the start built on the
  true skeleton and values agrees with tops sz (St (u + 1)) (win_ok, Pnp1257). eqvK_chain composes the
  four steps for T <= k.

  eqvK_chain, vals_read.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1743

namespace Found.Pnp1744

set_option autoImplicit false

open Found.Pnp20 (Cfg Eqv)
open Found.Pnp690 (look)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0)
open Found.Pnp744 (EqvK)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1741 (ReadEq)
open Found.Pnp1742 (ValRd)

theorem eqvK_chain (T k : Nat) (a b c d e : Cfg) (hT : T <= k) (h1 : Eqv a b) (h2 : Eqv b c) (h3 : EqvK k c d)
    (h4 : EqvK k d e) : EqvK T a e :=
  ⟨h1.1.trans (h2.1.trans (h3.1.trans h4.1)), fun i hi =>
    (h1.2 i).trans ((h2.2 i).trans ((h3.2 i (Nat.lt_of_lt_of_le hi hT)).trans (h4.2 i (Nat.lt_of_lt_of_le hi hT))))⟩

theorem vals_read (F : Nat -> V2) (G : Nat -> Val) (k : Nat) (L : List Nat)
    (h : forall u, u ∈ L -> ValRd k (F u).1 (G u))
    (h0 : (nthA v0 (look (fun u => (F u).1) L) 0).1 = (nthA v0 (look G L) 0).1) :
    ReadEq k (mapFst (look F L)) (look G L) := by
  rw [Found.Pnp1742.mapFst_lookG F L]
  exact Found.Pnp1742.read_look (fun u => (F u).1) G k L h h0

end Found.Pnp1744

#print axioms Found.Pnp1744.eqvK_chain
#print axioms Found.Pnp1744.vals_read
