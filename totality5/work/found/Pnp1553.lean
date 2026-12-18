/-
  T330 piece 1553. found/Pnp1553 -- the Sigma_2 form of acceptance (route (a)-2, PNP_MAP note 91
  progress 186, step (c2-d)): with the concrete acceptance test accPc a (Pnp1549), the test on the
  true value of block N is the statement that the machine is at the accepting pc a after block N,
  that is at time b (N + 1) (acc_v2). ppst_acc is ppst_cert (Pnp1288) with Acc := accPc a: the
  machine is at pc a after block N iff some skeleton, set J, values on J and claims pass every
  universal check, with the goal block cell Qc using the acceptance test accPc a, which the
  acceptance check run (AccAt, Pnp1552) decides.

  beq_iff, acc_v2, ppst_acc.
    * acc_v2, ppst_acc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1288
import found.Pnp1549

namespace Found.Pnp1553

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp741 (prH)
open Found.Pnp752 (V2)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2 v2)
open Found.Pnp1277 (qOf)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc ppst_list)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (tp prP trueC prP_eq cl_true)
open Found.Pnp1244 (St)
open Found.Pnp1549 (accPc)

theorem beq_iff (x a : Nat) : Nat.beq x a = true <-> x = a :=
  Iff.intro Nat.eq_of_beq_eq_true (fun h => by rw [h]; exact Found.Pnp20.beq_refl' a)

/-- The acceptance test on the true value of block N. -/
theorem acc_v2 (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k N a : Nat) :
    accPc a (v2 mw xw p b sz c k N) = true <-> (St mw xw p b c (N + 1)).pc = a :=
  beq_iff _ a

/-- Acceptance at the accepting pc in Sigma_2 form. -/
theorem ppst_acc (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M : Nat) (a : Nat) (hq : 4 <= qOf (k + k + 1) (N + 1))
    (hM : forall x, qOf (k + k + 1) (N + 1) * x <= N + 1 -> x + 1 <= M) :
    (St mw xw p b c (N + 1)).pc = a <->
      Exists fun H : Nat -> List (Prod Nat Nat) => Exists fun J : Nat -> Bool => Exists fun g : Nat -> V2 =>
      Exists fun C : Nat -> Nat -> Nat -> Prod Bool Nat =>
        H 0 = skT mw xw p b sz c k 0 /\
        (forall j r e w', r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w') /\
        (forall j, j < N + 1 -> forall l, Up (prP k C) J j l -> Inc l -> l.length <= M) /\
        (forall j, j < N + 1 -> forall w, w.length <= (k + k + 1) * M ->
          Cons d (prP k C) (F2 mw xw p b sz c k H) J g w -> CovW (prP k C) J w j ->
          Qc (F2 mw xw p b sz c k H) J g H (accPc a) N j
            (valW d (prP k C) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prP k C j))) :=
  (acc_v2 mw xw p b sz c k N a).symm.trans (Found.Pnp1288.ppst_cert mw xw p b sz hsz hb c k hok d N M (accPc a) hq hM)

end Found.Pnp1553

#print axioms Found.Pnp1553.beq_iff
#print axioms Found.Pnp1553.acc_v2
#print axioms Found.Pnp1553.ppst_acc
