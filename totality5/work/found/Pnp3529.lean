/-
  T330 piece 3529. found/Pnp3529 -- chain 3, step c5d-13q: the code of a suffix of the layer list.
  The code of a cons is enc of the codes of head and tail, so its length is 2|h| + 2 + |t| (Owf140.enc_len) and the
  tail code is not longer (tl_code). Hence every suffix tlN j L of a list has code at most the code of L (tlN_code):
  the first field of every msOf state is bounded by the code of the input layer list.
    * tl_code, tlN_code.
  CIC dependence: none.
-/
import found.Pnp3514
import found.Pnp2965
import found.Owf140
namespace Found.Pnp3529
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3514 (tlN)

theorem tl_code (T : Ty) : forall l : List (Ty.D T),
    (cV (vc (.list T) (lcase [] (fun _ t => t) l))).length <= (cV (vc (.list T) l)).length
  | [] => Nat.le_refl _
  | a :: t => by
    show (cV (vc (.list T) t)).length <= (Found.Pnp4.enc (cV (vc T a)) (cV (vc (.list T) t))).length
    rw [Found.Owf140.enc_len]
    exact Nat.le_add_left _ _

/-- **every suffix has code at most the code of the list.** -/
theorem tlN_code (T : Ty) (L : List (Ty.D T)) : forall j, (cV (vc (.list T) (tlN j L))).length <= (cV (vc (.list T) L)).length
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (tl_code T (tlN j L)) (tlN_code T L j)

end Found.Pnp3529

#print axioms Found.Pnp3529.tl_code
#print axioms Found.Pnp3529.tlN_code
