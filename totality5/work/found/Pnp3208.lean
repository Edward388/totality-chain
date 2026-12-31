/-
  T330 piece 3208. found/Pnp3208 -- H67 route (i), MagU piece MU3c-28b-6r12c: the agreement hypothesis from the state.
  SShP is the loop-state description SSh of Pnp3192 with every candidate point of the right length 2^|y| = |T| (no
  empty point); it implies SSh (sshP_ssh). At such a state the state readers give the seed list, the context with the
  current point and the candidate list (st_inp, xsS_val, c0S_val, ysS_val), so the candidate lists of the widened and
  the old query agree (us_agree of Pnp3206; hU_shP), which is the hypothesis hU of cf_loopG3 (Pnp3207).
    * SShP, sshP_ssh, hU_shP.
  CIC dependence: none.
-/
import found.Pnp3207
namespace Found.Pnp3208
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3069 (st)
open Found.Pnp3075 (InvP)
open Found.Pnp3078 (xsS c0S ysS xsS_val c0S_val ysS_val)
open Found.Pnp3102 (usOf2)
open Found.Pnp3108 (revL)
open Found.Pnp3109 (revL_revL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)
open Found.Pnp3187 (st_inp)
open Found.Pnp3192 (TP SSh)
open Found.Pnp3206 (us_agree)

/-- a loop state with the invariant whose candidate points all have the right length. -/
def SShP (s : List Bool) : Prop :=
  Exists fun M : Nat => Exists fun T : List Bool => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
  Exists fun hh : Nat => Exists fun gs : List (List Bool) => Exists fun rest : List Bool =>
  Exists fun ys : List (List Bool) => Exists fun Bd : Ty.D (CT TP) -> Prop =>
    M <= gs.length /\ 0 < gs.length /\
    (forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws) /\
    (forall y, y ∈ ys -> pow2 y.length = T.length) /\
    (forall y, Bd y -> forall q, List.Mem q (revL y.2) -> pow2 q.length = T.length) /\
    InvP Bd (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
      (enc (cList (fun x => x) ys) []) s

theorem sshP_ssh (s : List Bool) (h : SShP s) : SSh s :=
  match h with
  | ⟨M, T, n, L, l, hh, gs, rest, ys, Bd, hMg, hg0, hsel, hys, hBd, hinv⟩ =>
    ⟨M, T, n, L, l, hh, gs, rest, ys, Bd, hMg, hg0, hsel, fun y hy => Or.inr (hys y hy), hBd, hinv⟩

/-- **at such a state the widened and the old candidate lists agree.** -/
theorem hU_shP {TT : Ty} (pt : List Bool -> Ty.D TT) (s : List Bool) (h : SShP s) :
    usOf2 QF0 pt (c0S s) (xsS s) (ysS s) = usOf2 QF pt (c0S s) (xsS s) (ysS s) :=
  match h with
  | ⟨M, T, n, L, l, hh, gs, rest, ys, Bd, hMg, _, hsel, hys, hBd, hinv⟩ => by
    have ⟨y, e, hb⟩ := hinv
    subst e
    rw [st_inp, xsS_val, c0S_val, ysS_val]
    exact us_agree pt y (revL y.2) (revL_revL y.2).symm T n L l hh M gs rest hMg hsel (hBd y hb) ys hys

end Found.Pnp3208

#print axioms Found.Pnp3208.sshP_ssh
#print axioms Found.Pnp3208.hU_shP
