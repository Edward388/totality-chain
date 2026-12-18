/-
  T330 piece 1767. found/Pnp1767 -- the goal cells below give the true skeleton (route (a)-2, PNP_MAP
  note 91 progress 416, completeness step H6z-15b): in the strong induction at j0 = m + 1 the goal cells
  Qc j (Pnp1285) hold through every consistent covering witness list for the blocks j <= m. By chk_iff
  (Pnp1283) they hold for the recomputed values uJ, so every block j'' <= m passes its local rule on J
  and its skeleton entry; the bounded soundness full_sound_b (Pnp1266) makes the recomputed value of
  block j'' the true value v2 j'' (Pnp1261), and the skeleton entry H (j'' + 1) is its skeleton part.
  With H 0 true, the skeleton H of y is the true skeleton on every block up to m + 1 (sk_ind, through
  sk_below of Pnp1766), when m is below the last block N of the goal.

  sk_ind.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1285
import found.Pnp1266
import found.Pnp1766

namespace Found.Pnp1767

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp755 (uJ)
open Found.Pnp741 (prH prH_lt)
open Found.Pnp752 (V2)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2 v2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW chk_iff)
open Found.Pnp1285 (Qc)

theorem sk_ind (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B m : Nat) (Acc : V2 -> Bool) (hmN : m < N)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < m + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M)
    (hchk : forall j, j < m + 1 -> forall w, w.length <= B ->
      Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
      Qc (F2 mw xw p b sz c k H) J g H Acc N j
        (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) :
    forall u, u <= m + 1 -> H u = skT mw xw p b sz c k u := by
  have q := (chk_iff d (prH sz k H) (F2 mw xw p b sz c k H) J g (prH_lt sz k H) m M B hB hcone
    (Qc (F2 mw xw p b sz c k H) J g H Acc N)).mpr hchk
  apply Found.Pnp1766.sk_below mw xw p b sz c k H (m + 1) h0
  intro j' hj'
  have hle : j' <= m := Nat.le_of_lt_succ hj'
  have hjN : j' < N := Nat.lt_of_le_of_lt hle hmN
  have fs := Found.Pnp1266.full_sound_b mw xw p b sz hsz hb c k hok d j' H J g
    (fun j hj hJ => (q j (Nat.lt_of_lt_of_le hj (Nat.succ_le_succ hle))).1 hJ)
    (fun j hj => (q j (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hj hle))).2.1 (Nat.lt_trans hj hjN))
    h0
  rw [(q j' hj').2.1 hjN, fs]

end Found.Pnp1767

#print axioms Found.Pnp1767.sk_ind
