/-
  T330 piece 2200. found/Pnp2200 -- the advice-bit language on a well-formed input (4th cell, hNo step H10:
  on encU, L5 of Pnp2197 is the search over all witnesses of length 2^|jb| for one that passes the
  advice-bit check and has bit 1 at place valM jb).

  chkB5 is the advice-bit check with the codeword bit bitG5 of Pnp2199: K is at most the agreement count with
  the table tg, and the witness agrees with the advice. anyS depends on its test only through its values
  (anyS_congr). On encU with two tables of N rows of length N, entries below N, i0, i1 below N, and
  2^|jb| <= |encU ...|, L5 is anyS of chkB5 together with the bit at valM jb over allBits (2^|jb|) (l5_u).
    * chkB5, anyS_congr, c5_u, wl5_u, l5_u.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2199

namespace Found.Pnp2200

set_option autoImplicit false

open Found.Pnp2186 (lkI)
open Found.Pnp2192 (agrH bitAt)
open Found.Pnp2193 (agreeB agC_val)
open Found.Pnp2194 (wl_le)
open Found.Pnp2195 (valM)
open Found.Pnp2196
open Found.Pnp2197 (c5 chk5 wl5 L5)
open Found.Pnp2198
open Found.Pnp2199 (bitG5 agr5_u)
open Found.Pnp2180 (anyS)

/-- The advice-bit check with the codeword bit bitG5. -/
def chkB5 (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs z : List Bool) : Bool :=
  Nat.ble K (agrH (bitG5 t N B ta tm i0 i1 z) (bitAt tg) 0 tg.length) && agreeB A bs z

theorem anyS_congr (c c' : List Bool -> Bool) (h : forall w, c w = c' w) : forall l : List (List Bool),
    anyS c l = anyS c' l
  | [] => rfl
  | w :: l => by
    show (c w || anyS c l) = (c' w || anyS c' l)
    rw [h w, anyS_congr c c' h l]

section
variable (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
  (bs jb : List Bool) (hA : ta.length = N) (hwA : WfT N ta) (hM : tm.length = N) (hwM : WfT N tm)
  (hTA : forall a b, a < N -> b < N -> lkI ta a b < N) (hTM : forall a b, a < N -> b < N -> lkI tm a b < N)
  (h0 : i0 < N) (h1 : i1 < N)
include hA hwA hM hwM hTA hTM h0 h1

theorem c5_u (w : List Bool) :
    c5 (encU t N B ta tm i0 i1 tg K A bs jb) w = (chkB5 t N B ta tm i0 i1 tg K A bs w && bitAt w (valM jb)) := by
  unfold c5 chk5 chkB5
  rw [agr5_u t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM hTA hTM h0 h1,
    u_fK t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM, u_faR t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM,
    u_fbs t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM, u_fnA t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM,
    u_fjb t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM, agC_val]

omit hTA hTM h0 h1 in
theorem wl5_u (hm : 2 ^ jb.length <= (encU t N B ta tm i0 i1 tg K A bs jb).length) :
    wl5 (encU t N B ta tm i0 i1 tg K A bs jb) = 2 ^ jb.length := by
  unfold wl5
  rw [u_fjb t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM]
  exact wl_le _ _ hm

/-- The advice-bit language on a well-formed input. -/
theorem l5_u (hm : 2 ^ jb.length <= (encU t N B ta tm i0 i1 tg K A bs jb).length) :
    L5 (encU t N B ta tm i0 i1 tg K A bs jb) =
      anyS (fun z => chkB5 t N B ta tm i0 i1 tg K A bs z && bitAt z (valM jb)) (Found.Pnp8.allBits (2 ^ jb.length)) := by
  unfold L5
  rw [wl5_u t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM hm]
  exact anyS_congr _ _ (fun w => c5_u t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM hTA hTM h0 h1 w) _

end

end Found.Pnp2200
#print axioms Found.Pnp2200.chkB5
#print axioms Found.Pnp2200.anyS_congr
#print axioms Found.Pnp2200.c5_u
#print axioms Found.Pnp2200.wl5_u
#print axioms Found.Pnp2200.l5_u
