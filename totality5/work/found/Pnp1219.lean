/-
  T330 piece 1219. found/Pnp1219 -- the class S of the diagonal (route (a)-2, PNP_MAP note 91 progress
  22, step (v-1): a language L is in SL when a normal-form program nf (wN P') K a c P' with a closed body
  (Pnp1215), body registers below K, a register-free instruction at 2 (Pnp1216), c >= K, a time bound t
  with d (t n + 1) <= n for all large n (time o(n)) and a stable answer after t (the pc-2 test is the
  same at every time from t |x| on) decides L in the Sigma_2 form: L [x] holds exactly when some y up to
  |x| has every z up to |x| + |y| give a run on [x, y, z] that is not at 2 at time t |x|. On the input
  list [x, y, z, s] of the diagonal, every read of nf agrees with the same read on [x, y, z] (rd_auto),
  so the replay hypothesis of diag_unif holds by itself).

  oSmall, Rej, Stable, SL; rd_auto.
    * oSmall, Rej, Stable, SL; rd_auto.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1216
import found.Pnp1215
import found.Pnp925
import found.Pnp1109

namespace Found.Pnp1219

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun strAt)
open Found.Pnp1109 (tot)
open Found.Pnp1193 (nf)
open Found.Pnp1211 (wN)
open Found.Pnp1213 (nf0)
open Found.Pnp1215 (Closed)
open Found.Pnp925 (RdAgree)

/-- Time o(n). -/
def oSmall (t : Nat -> Nat) : Prop := forall d, Exists fun N => forall n, N <= n -> d * (t n + 1) <= n

/-- The run on [x, y, z] is at 2 at time T. -/
def Rej (K a c : Nat) (P' : List IIns) (T : Nat) (x y z : List Bool) : Prop :=
  (irun [x, y, z] (nf (wN P') K a c P') T (Cfg.mk 0 (fun _ => []))).pc = 2

/-- The pc-2 test does not change after t |x|. -/
def Stable (K a c : Nat) (P' : List IIns) (t : Nat -> Nat) : Prop :=
  forall x y z T, t x.length <= T -> (Rej K a c P' T x y z <-> Rej K a c P' (t x.length) x y z)

/-- The class S of the diagonal. -/
def SL (L : List (List Bool) -> Bool) : Prop :=
  Exists fun P' : List IIns => Exists fun K => Exists fun a => Exists fun c => Exists fun t : Nat -> Nat =>
    Closed P' /\ Found.Pnp793.RegsLt (nf0 P') K /\
    (Exists fun iH : IIns => inthI (nf0 P') 2 = some iH /\ Found.Pnp825.regE (Found.Pnp825.effOf (some iH)) = none) /\
    K <= c /\ oSmall t /\ Stable K a c P' t /\
    forall x : List Bool, L [x] = true <->
      Exists fun y : List Bool => y.length <= 1 * tot [x] + 0 /\
        forall z : List Bool, z.length <= 1 * tot ([x] ++ [y]) + 0 -> Not (Rej K a c P' (t x.length) x y z)

theorem rd_auto (x y z s : List Bool) : forall ins : IIns, RdAgree [x, y, z, s] [x, y, z] 0 1 2 5 ins
  | .base _ => True.intro
  | .rdx 0 _ _ _ _ => fun _ => rfl
  | .rdx 1 _ _ _ _ => fun _ => rfl
  | .rdx 2 _ _ _ _ => fun _ => rfl
  | .rdx (_ + 3) _ _ _ _ => fun _ => rfl

end Found.Pnp1219

#print axioms Found.Pnp1219.rd_auto
