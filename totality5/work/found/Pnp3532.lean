/-
  T330 piece 3532. found/Pnp3532 -- chain 3, step c5d-13t: the bound-list field of the msOf states.
  tlB drops the head of a bound list, and the code of a cons is 2|h| + 2 + |t| (Owf140.enc_len), so tlB does not make
  the code longer (tlB_code). The bound field of the j-th dnS state is tlB applied j times to the input list, so its code
  is at most that of the input (dnS_code), and by msSt_fields (Pnp3514) the same holds for the msOf states (bd_code).
    * tlB_code, dnS_code, bd_code.
  CIC dependence: none.
-/
import found.Pnp3514
import found.Owf140
namespace Found.Pnp3532
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3306 (glTy)
open Found.Pnp3512 (msSt)
open Found.Pnp3514 (dnS msSt_fields)
variable {G : List Ty}

theorem tlB_code : forall l : List (Nat × Nat),
    (cV (vc (.list (.prod .nat .nat)) (LibAccDepthBd.tlB l))).length <= (cV (vc (.list (.prod .nat .nat)) l)).length
  | [] => Nat.le_refl _
  | a :: t => by
    show (cV (vc (.list (.prod .nat .nat)) t)).length <=
      (Found.Pnp4.enc (cV (vc (.prod .nat .nat) a)) (cV (vc (.list (.prod .nat .nat)) t))).length
    rw [Found.Owf140.enc_len]
    exact Nat.le_add_left _ _

theorem dnS_code (B : List (Nat × Nat)) (D N : Nat) : forall j,
    (cV (vc (.list (.prod .nat .nat)) (dnS B D N j).1)).length <= (cV (vc (.list (.prod .nat .nat)) B)).length
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (tlB_code (dnS B D N j).1) (dnS_code B D N j)

/-- **the bound field of every msOf state is no longer than the input bound list.** -/
theorem bd_code (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G) (j : Nat) :
    (cV (vc (.list (.prod .nat .nat)) (msSt Gt Bt Dt Nt r j).2.1)).length <= (cV (vc (.list (.prod .nat .nat)) (den Bt r))).length := by
  rw [(msSt_fields Gt Bt Dt Nt r j).2.1]
  exact dnS_code (den Bt r) (den Dt r) (den Nt r) j

end Found.Pnp3532

#print axioms Found.Pnp3532.tlB_code
#print axioms Found.Pnp3532.dnS_code
#print axioms Found.Pnp3532.bd_code
