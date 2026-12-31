/-
  T330 piece 3373. found/Pnp3373 -- chain 3, step 18t-11h-20l: value bounds for the bit-repeat registers.
  The front registers 11, 12, 13 and 57 of dec_front are repT k b of Pnp3356 (b repeated k times), and register 51 is the
  reverse of such a list. vb_repT: if the count term k has value bound W and value at most K, and the code bound cB K of
  K booleans (Pnp3013) is at most W, then repT k b has value bound W. vb_X11T, vb_X13T, vb_X57T and vb_X51T apply it to
  the register terms of Pnp3359 and Pnp3365.
    * len_rep, vb_bitT, vb_repT, vb_X11T, vb_X13T, vb_X57T, vb_X51T.
  CIC dependence: none.
-/
import found.Pnp3365
import found.Pnp3013
namespace Found.Pnp3373
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2999 (nil_len)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (bb)
open Found.Pnp3004 (vb_rev)
open Found.Pnp3013 (cB codeB)
open Found.Pnp3356 (repT bitT den_bitT nrec_rep den_repT)

theorem len_rep (b : Bool) : forall k : Nat, (Found.Pnp2869.rep k b).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_rep b k)

theorem vb_bitT {G : List Ty} (W : Nat) (h8 : 8 <= W) (b : Bool) (r : Env G) : VB W (bitT b) r := by
  cases b with
  | true => exact bb W h8 true
  | false => exact bb W h8 false

/-- **value bound for repT.** -/
theorem vb_repT {G : List Ty} (W K : Nat) (h8 : 8 <= W) (hW : cB K <= W) (k : Tm G .nat) (b : Bool) (r : Env G)
    (hk : VB W k r) (hK : Nat.le (den k r) K) : VB W (repT k b) r := by
  refine ⟨?_, hk, Nat.le_trans (Nat.le_of_eq nil_len) (Nat.le_trans (Nat.le_add_left 2 _) hW), fun j hj => ?_⟩
  · exact Eq.mpr (congrArg (fun v : List Bool => (cV (vc (.list .bool) v)).length <= W) (den_repT k b r))
      (Nat.le_trans (codeB K _ (Nat.le_trans (Nat.le_of_eq (len_rep b (den k r))) hK)) hW)
  · have hjK : j + 1 <= K := Nat.le_trans hj hK
    refine ⟨?_, vb_bitT W h8 b _, ?_⟩
    · exact Eq.mpr (congrArg (fun v : List Bool => (cV (vc (.list .bool) v)).length <= W) (nrec_rep r b (j + 1)))
        (Nat.le_trans (codeB K _ (Nat.le_trans (Nat.le_of_eq (len_rep b (j + 1))) hjK)) hW)
    · exact Eq.mpr (congrArg (fun v : List Bool => (cV (vc (.list .bool) v)).length <= W) (nrec_rep r b j))
        (Nat.le_trans (codeB K _ (Nat.le_trans (Nat.le_of_eq (len_rep b j)) (Nat.le_trans (Nat.le_succ j) hjK))) hW)

theorem vb_X11T {H : List Ty} (W K : Nat) (h8 : 8 <= W) (hW : cB K <= W) (n : Tm H .nat) (r : Env H)
    (hn : VB W n r) (hK : Nat.le (den n r) K) : VB W (Found.Pnp3365.X11T n) r :=
  vb_repT W K h8 hW n false r hn hK

theorem vb_X13T {G : List Ty} (W K : Nat) (h8 : 8 <= W) (hW : cB K <= W) (w : Tm (.nat :: G) .nat) (r : Env (.nat :: G))
    (hw : VB W w r) (hwV : (cV (vc .nat (den (.succ w) r))).length <= W) (hK : Nat.succ (den w r) <= K) :
    VB W (Found.Pnp3359.X13T w) r :=
  vb_repT W K h8 hW (.succ w) true r ⟨hwV, hw⟩ hK

theorem vb_X57T {G : List Ty} (W K : Nat) (h8 : 8 <= W) (hW : cB K <= W) (k1 : Tm (.nat :: G) .nat) (r : Env (.nat :: G))
    (hk : VB W k1 r) (hkV : (cV (vc .nat (den (.succ k1) r))).length <= W) (hK : Nat.succ (den k1 r) <= K) :
    VB W (Found.Pnp3359.X57T k1) r :=
  vb_repT W K h8 hW (.succ k1) false r ⟨hkV, hk⟩ hK

theorem vb_X51T {H : List Ty} (W K : Nat) (h8 : 8 <= W) (hW : cB K <= W) (Ls : Tm H (.list Found.Pnp3356.lvTy))
    (r : Env H) (hL : VB W (Found.Pnp2989.lenT Ls) r) (hK : (den Ls r).length <= K) : VB W (Found.Pnp3365.X51T Ls) r :=
  vb_rev W (Found.Pnp3356.repT (Found.Pnp2989.lenT Ls) false) r (vb_repT W K h8 hW (Found.Pnp2989.lenT Ls) false r hL
    (Nat.le_trans (Nat.le_of_eq (Found.Pnp2989.den_len Ls r)) hK))

end Found.Pnp3373

#print axioms Found.Pnp3373.len_rep
#print axioms Found.Pnp3373.vb_bitT
#print axioms Found.Pnp3373.vb_repT
#print axioms Found.Pnp3373.vb_X11T
#print axioms Found.Pnp3373.vb_X13T
#print axioms Found.Pnp3373.vb_X57T
#print axioms Found.Pnp3373.vb_X51T
