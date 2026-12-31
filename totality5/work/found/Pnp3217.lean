/-
  T330 piece 3217. found/Pnp3217 -- H67 route (i), MagU piece MU3c-28b-6r15a: the candidate count of a loop state. A
  state with the description SShP (Pnp3208) has the list shape InvL (Pnp3080) for its seed list and candidate list
  (invL_shP), so its state readers return them (dec_invL, Pnp3088) and both lists are at most as long as the state
  (xs_le_st, ys_le_st, Pnp3092). Hence the candidate list usOf2 of the round has at most |s| entries, which is the
  hypothesis hK of cf_loopG5 (Pnp3213) with the count polynomial x (hK_shP), and the seed list read from the state has at
  most |s| entries (xs_shP).
    * invL_shP, usOf2_len, hK_shP, xs_shP.
  CIC dependence: none.
-/
import found.Pnp3213
import found.Pnp3092
namespace Found.Pnp3217
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3080 (InvL)
open Found.Pnp3102 (usOf2)
open Found.Pnp3112 (seedL)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)

/-- **a state with SShP has the list shape for its seed and candidate lists.** -/
theorem invL_shP (s : List Bool) (h : SShP s) :
    Exists fun Bd : Ty.D (CT TP) -> Prop => Exists fun M : Nat => Exists fun ys : List (List Bool) =>
      Exists fun cR : List Bool => InvL Bd (seedL tr M) ys cR s :=
  match h with
  | ⟨M, _, _, _, _, _, _, _, ys, Bd, _, _, _, _, _, hinv⟩ => ⟨Bd, M, ys, _, hinv⟩

theorem usOf2_len {TT : Ty} (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D TT) (c0 : List Bool)
    (xs ys : List (List Bool)) : (usOf2 qf pt c0 xs ys).length = ys.length :=
  Found.Pnp3088.map_len _ ys

/-- **the round's candidate list has at most |s| entries.** -/
theorem hK_shP {TT : Ty} (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D TT) (s : List Bool) (h : SShP s) :
    (usOf2 qf pt (c0S s) (xsS s) (ysS s)).length <= s.length :=
  match invL_shP s h with
  | ⟨Bd, M, ys, cR, hL⟩ => by
    rw [usOf2_len, (Found.Pnp3088.dec_invL Bd (seedL tr M) ys cR s hL).2]
    exact Found.Pnp3092.ys_le_st Bd (seedL tr M) ys cR s hL

/-- **the seed list read from the state has at most |s| entries.** -/
theorem xs_shP (s : List Bool) (h : SShP s) : (xsS s).length <= s.length :=
  match invL_shP s h with
  | ⟨Bd, M, ys, cR, hL⟩ => by
    rw [(Found.Pnp3088.dec_invL Bd (seedL tr M) ys cR s hL).1]
    exact Found.Pnp3092.xs_le_st Bd (seedL tr M) ys cR s hL

end Found.Pnp3217

#print axioms Found.Pnp3217.invL_shP
#print axioms Found.Pnp3217.usOf2_len
#print axioms Found.Pnp3217.hK_shP
#print axioms Found.Pnp3217.xs_shP
