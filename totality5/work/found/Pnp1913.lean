/-
  T330 piece 1913. found/Pnp1913 -- the honest-table facts read the skeleton only at their node (route
  (a)-2, PNP_MAP note 91 progress 583, completeness step H9d1e25-10i): TFH (Pnp1877) at node v uses its
  skeleton argument only through the table value tv at v (Pnp1479), which carries the skeleton at v. So
  two skeletons that agree at v give the same facts (tv_sk, tfh_sk). With skH_agr (Pnp1902) this
  carries the facts chk_stepY (Pnp1912) concludes with the skeleton of the block string over to the
  skeleton of the y copy, so the induction property of the frame ind_frameTB (Pnp1908) can be fixed.

  tv_sk, tfh_sk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1877

namespace Found.Pnp1913

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)

theorem tv_sk (xs : List (List Bool)) (k W K : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (sk sk' : Nat -> List (Prod Nat Nat)) (v : Nat) (h : sk v = sk' v) :
    Found.Pnp1479.tv xs k W K Ps pcT sk v = Found.Pnp1479.tv xs k W K Ps pcT sk' v := by
  unfold Found.Pnp1479.tv
  rw [h]

theorem tfh_sk (xs xs0 : List (List Bool)) (h k s T K : Nat) (C0 C1 Ps psC : Nat -> List Bool) (cw : Cfg)
    (m b : Nat) (ps psPd : List Bool) (Pg : List IIns) (sk sk' : Nat -> List (Prod Nat Nat)) (v : Nat)
    (he : sk v = sk' v) (hT : Found.Pnp1877.TFH xs xs0 h k s T K C0 C1 Ps psC cw m b ps psPd Pg sk v) :
    Found.Pnp1877.TFH xs xs0 h k s T K C0 C1 Ps psC cw m b ps psPd Pg sk' v := by
  refine ⟨?_, hT.2⟩
  rw [<- tv_sk xs k (2 * (h + 1)) K Ps _ sk sk' v he]
  exact hT.1

end Found.Pnp1913

#print axioms Found.Pnp1913.tv_sk
#print axioms Found.Pnp1913.tfh_sk
