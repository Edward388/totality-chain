/-
  T330 piece 1013. found/Pnp1013 -- the parts of V0c and its bit read (route (a)-3, toward V0c in
  P_RM: V0c of Pnp992 reads x, p, q, d', d from z by splitE = (fET, sET) and reads the bit of p at
  idxB (tkL (m |x|) x); the parts are computed on every string and are no longer than z, and the
  bit read is computed when m is computed in unary and pow2 (m n) is polynomially bounded).

  fET_le, sET_le: the parts are no longer. cf_fs: compositions of fET and sET are computed.
  tkL_tk: tkL is tk. bf_read: the bit read of V0c is a computed one-bit test.
    * fET_le, sET_le, cf_fs, tkL_tk, bf_read.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1010
import found.Pnp992
import found.Pnp973
import found.Pnp208

namespace Found.Pnp1013

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp261 (fET cf_fET)
open Found.Pnp965 (sET cf_sET)
open Found.Pnp775 (idxB tkL)
open Found.Pnp1010 (BF)

theorem fET_le (z : List Bool) : (fET z).length <= z.length := by
  rw [Found.Pnp261.fET_val]
  exact Found.Pnp968.unE_len z

theorem sET_le (z : List Bool) : (sET z).length <= z.length := Found.Owf192.len_dp_le _ z

theorem cf_fs (g h : List Bool -> List Bool) (cg : CompF (fun _ => True) g) (ch : CompF (fun _ => True) h) :
    CompF (fun _ => True) (fun z => h (g z)) :=
  cf_comp (fun _ => True) (fun _ => True) g h cg ch (fun _ _ => True.intro)

theorem tkL_tk : forall (n : Nat) (l : List Bool), tkL n l = tk n l
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, a :: l => by
    show a :: tkL n l = a :: tk n l
    rw [tkL_tk n l]

theorem bf_read (m : Nat -> Nat) (X P : List Bool -> List Bool) (cX : CompF (fun _ => True) X)
    (cP : CompF (fun _ => True) P) (hX : forall z, (X z).length <= z.length)
    (cm : CompF (fun _ => True) (fun z => tr (m z.length))) (B : PE)
    (hb : forall n, pow2 (m n) + pow2 (m n) + m n + m n + 8 <= pe B n) :
    BF (fun _ => True) (fun z => Found.Pnp679.rdW (P z) (idxB (tkL (m (X z).length) (X z)))) := by
  have cmX : CompF (fun _ => True) (fun z => tr (m (X z).length)) := cf_fs X _ cX cm
  have cY : CompF (fun _ => True) (fun z => tkL (m (X z).length) (X z)) :=
    cf_ext _ _ _ (Found.Owf275.cf_tk2 _ _ X cmX cX (fun z => m (X z).length) (fun _ _ => rfl))
      (fun z _ => tkL_tk _ _)
  have cI : CompF (fun _ => True) (fun z => tr (idxB (tkL (m (X z).length) (X z)))) :=
    Found.Pnp1007.cf_idxU _ _ cY B (fun z _ => by
      have hy : (tkL (m (X z).length) (X z)).length <= m (X z).length := by
        rw [tkL_tk]; exact Found.Pnp973.tk_le_n _ _
      have hp := Found.Pnp208.pow2_mono _ _ hy
      refine Nat.le_trans ?_ (Nat.le_trans (hb (X z).length) (pe_mono _ _ (hX z) B))
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp hp) hy) hy) 8)
  exact Found.Pnp935.cf_rdW _ P _ (fun z => idxB (tkL (m (X z).length) (X z))) cP cI (fun _ _ => rfl)

end Found.Pnp1013

#print axioms Found.Pnp1013.fET_le
#print axioms Found.Pnp1013.sET_le
#print axioms Found.Pnp1013.cf_fs
#print axioms Found.Pnp1013.tkL_tk
#print axioms Found.Pnp1013.bf_read
