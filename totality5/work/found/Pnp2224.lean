/-
  T330 piece 2224. found/Pnp2224 -- the yes side of the gap form for the machine tableau (gap
  reduction, window 5 side, assembled).

  If the local machine delta (k bits per cell, width W) has an accepting run of T steps from a start
  configuration that is blank at cell W and agrees with the pins ps (the second direction of
  Pnp11.cook_levin_local), then some assignment s exists, and the proof table tabT s k W T of length
  (T + 1) ((W + 1) k) is accepted by the clause checker for every random string, whatever clause index
  ix r it reads (tab_yes). The no side needs the gap (distance of the encoding, window 4 P1-P4).
    * len_tabT, tab_yes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2223

namespace Found.Pnp2224

set_option autoImplicit false

open Found.Pnp9 (V)
open Found.Pnp10 (Conf runW)
open Found.Pnp11 (PinsOK full cook_levin_local)
open Found.Pnp237 (Mem)
open Found.Pnp2218 (clQ)
open Found.Pnp2219 (encC nthCl)
open Found.Pnp2220 (cnf_yesOn)
open Found.Pnp2223 (tabT eT tabT_at full_on len_tabFrom)

theorem len_tabT (s : V -> Bool) (k W T : Nat) : (tabT s k W T).length = (T + 1) * ((W + 1) * k) :=
  Found.Pnp2222.len_forR _ ((W + 1) * k)
    (fun _ => Found.Pnp2222.len_forR _ k (fun _ => len_tabFrom _ k 0) (W + 1)) (T + 1)

/-- An accepting run gives a proof table accepted by the clause checker for every random string. -/
theorem tab_yes (delta : List Bool -> Nat -> Bool) (k W T : Nat) (ps : List (Nat × (Nat × Bool)))
    (hk : 0 < k) (hps : forall q, Mem q ps -> q.1 <= W /\ q.2.1 < k) (ix : List Bool -> Nat)
    (hrun : Exists fun c0 : Conf => (forall b, b < k -> c0 W b = false) /\ PinsOK c0 ps /\
        runW delta k W T c0 0 0 = true) :
    Exists fun s : V -> Bool => forall z r : List Bool,
      clQ (fun _ r => encC (eT k W) (nthCl (0, (0, 0)) (full delta k W T ps) (ix r))) z r (tabT s k W T) = true :=
  match (cook_levin_local delta k W T hk ps).2 hrun with
  | Exists.intro s hs => Exists.intro s (fun z r =>
      cnf_yesOn (eT k W) (0, (0, 0)) (fun _ => full delta k W T ps) ix z (tabT s k W T) s
        (tabT_at s k W T (0, (0, 0)) (And.intro (Nat.zero_le T) (And.intro (Nat.zero_le W) hk)))
        (full_on s delta k W T ps hk hps) hs r)

end Found.Pnp2224

#print axioms Found.Pnp2224.len_tabT
#print axioms Found.Pnp2224.tab_yes
