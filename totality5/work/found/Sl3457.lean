/-
  T330 generated piece Sl3457 (gen_seedless.py from found/Pnp3457, seedless count of Pnp3613/Pnp3614). found/Sl3457 -- H67 route (i), near-linear decider, step (c4g-14c-8e-1): the block lengths.
  A round body placed at z ends at eB z m s F + 11 (Pnp3391.bodyL_len). Hence o + |roundAt o ...| = exA o s m F (len_roundAt), o + |roundBlk o ...| = exA (o + 17) s m F (len_roundBlk) and
  z + |callAt z ...| = eB z m s F + 11 (len_callAt). These place the blocks of the loop program next to each other.
    * len_roundAt, len_roundBlk, len_callAt.
  CIC dependence: none.
-/
import found.Sl3456
import found.Pnp3401
import found.Pnp3403
import found.Pnp3088
import lib.Semi
import found.Pnp3614
namespace Found.Sl3457
set_option autoImplicit false
open Found.Pnp20 (Ins move)
open Found.Pnp21 (emit shift)
open Found.Pnp67 (relocP)
open Found.Owf126 (onesC)
open Found.Owf127 (maxR)
open Found.Owf162 (blkF)
open Found.Owf169 (clrA rng)
open Found.Owf170 (e1)
open Found.Pnp3362 (eB)
open Found.Pnp3391 (bodyL)
open Found.Pnp3400 (roundAt exA z1A)
open Found.Pnp3401 (roundBlk)
open Found.Pnp3403 (callAt)
open Found.Pnp2360 (dupP)
open Found.Pnp2467 (len_app)

/-- **the round program ends at its exit address.** -/
theorem len_roundAt (o s S T C Tc U Tb m : Nat) (F : List Ins) : o + (roundAt o s S T C Tc U Tb m F).length = exA o s m F := by
  have h1 := Found.Pnp3391.bodyL_len o (o + 1) s S T C Tc U m F false
  have h2 := Found.Pnp3391.bodyL_len o (z1A o s m F) s S T C Tc U m F true
  show o + ((bodyL o (o + 1) s S T C Tc U m F false ++ bodyL o (z1A o s m F) s S T C Tc U m F true).length + 1) = exA o s m F
  rw [len_app]
  have e : o + ((bodyL o (o + 1) s S T C Tc U m F false).length + (bodyL o (z1A o s m F) s S T C Tc U m F true).length + 1) =
      z1A o s m F + (bodyL o (z1A o s m F) s S T C Tc U m F true).length := by
    show o + ((bodyL o (o + 1) s S T C Tc U m F false).length + (bodyL o (z1A o s m F) s S T C Tc U m F true).length + 1) =
      eB (o + 1) m s F + 11 + (bodyL o (z1A o s m F) s S T C Tc U m F true).length
    rw [← h1]
    lib_nat
  rw [e, h2]
  rfl

/-- **the copy-and-round block ends at its exit address.** -/
theorem len_roundBlk (o Tsrc T1 T2 s S T C Tc U Tb m : Nat) (F : List Ins) :
    o + (roundBlk o Tsrc T1 T2 s S T C Tc U Tb m F).length = exA (o + 17) s m F := by
  unfold roundBlk
  rw [len_app, Found.Pnp3088.map_len, Found.Pnp3401.len_dup]
  have h := len_roundAt (o + 17) s S T C Tc U Tb m F
  rw [← h]
  lib_nat

/-- **the update call ends at its exit address.** -/
theorem len_callAt (z s S T C Tc U m : Nat) (F : List Ins) : z + (callAt z s S T C Tc U m F).length = eB z m s F + 11 :=
  Found.Pnp3391.bodyL_len _ z s S T C Tc U m F false

end Found.Sl3457

#print axioms Found.Sl3457.len_roundAt
#print axioms Found.Sl3457.len_roundBlk
#print axioms Found.Sl3457.len_callAt
