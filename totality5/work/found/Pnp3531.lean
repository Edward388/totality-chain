/-
  T330 piece 3531. found/Pnp3531 -- chain 3, step c5d-13s: the moduli field of the msOf states.
  Each msOf step appends one modulus qOf s (the sqNat of the head layer bound and depth2 N) to the moduli field
  (mod_step), and the start state has the empty field. So if the modulus of every state i < J is at most M, then
  for every j <= J the moduli field of the j-th state has length j and every entry has code at most 6M + 2
  (mod_inv), hence its code is at most j (2 (6M + 2) + 2) + 2 (mod_code).
    * qOf, allLe_app (len_app1 of Pnp3005 reused), mod_step, mod_inv, mod_code.
  CIC dependence: none.
-/
import found.Pnp3514
import found.Pnp2999
import found.Pnp3005
namespace Found.Pnp3531
set_option autoImplicit false
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (AllLe vcL_le cvN_len)
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy stepMT stepM den_stepMT)
open Found.Pnp3512 (msSt)
variable {G : List Ty}

/-- the modulus appended by one step. -/
def qOf (s : Ty.D msTy) : Nat :=
  LibAccEvalI.sqNat (Nat.succ (lcase ((([] : List (Ty.D Found.Pnp3304.lgTy)), ((0 : Nat), ((0 : Nat), (0 : Nat)))) : Ty.D glTy)
    (fun x _ => x) s.1).2.1) (LibAccDepth2.depth2 s.2.2.2.1)

theorem allLe_app {A : Type} (f : A -> V) (m : Nat) (b : A) (hb : (cV (f b)).length <= m) :
    forall l : List A, AllLe f m l -> AllLe f m (List.append l [b])
  | [], _ => ⟨hb, trivial⟩
  | _ :: l, ⟨ha, hl⟩ => ⟨ha, allLe_app f m b hb l hl⟩

theorem mod_step (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G) (j : Nat) :
    (msSt Gt Bt Dt Nt r (j + 1)).2.2.2.2 = List.append (msSt Gt Bt Dt Nt r j).2.2.2.2 [qOf (msSt Gt Bt Dt Nt r j)] := by
  have e : msSt Gt Bt Dt Nt r (j + 1) = stepM (msSt Gt Bt Dt Nt r j) := den_stepMT _ j r
  rw [e]; rfl

theorem mod_inv (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G)
    (M J : Nat) (hq : forall i, i < J -> qOf (msSt Gt Bt Dt Nt r i) <= M) :
    forall j, j <= J -> AllLe (vc .nat) (6 * M + 2) (msSt Gt Bt Dt Nt r j).2.2.2.2 /\
      (msSt Gt Bt Dt Nt r j).2.2.2.2.length = j
  | 0, _ => ⟨trivial, rfl⟩
  | j + 1, hj => by
    have ih := mod_inv Gt Bt Dt Nt r M J hq j (Nat.le_of_succ_le hj)
    rw [mod_step]
    have hb : (cV (vc .nat (qOf (msSt Gt Bt Dt Nt r j)))).length <= 6 * M + 2 := by
      show (cV (vcN (qOf (msSt Gt Bt Dt Nt r j)))).length <= 6 * M + 2
      rw [cvN_len]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hq j hj)) 2
    exact ⟨allLe_app (vc .nat) (6 * M + 2) _ hb _ ih.1, (Found.Pnp3005.len_app1 _ _).trans (congrArg Nat.succ ih.2)⟩

/-- **the code of the moduli field.** -/
theorem mod_code (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G)
    (M J : Nat) (hq : forall i, i < J -> qOf (msSt Gt Bt Dt Nt r i) <= M) (j : Nat) (hj : j <= J) :
    (cV (vc (.list .nat) (msSt Gt Bt Dt Nt r j).2.2.2.2)).length <= j * ((6 * M + 2) + (6 * M + 2) + 2) + 2 := by
  have h := mod_inv Gt Bt Dt Nt r M J hq j hj
  have c := vcL_le (vc .nat) (6 * M + 2) _ h.1
  rw [h.2] at c
  exact c

end Found.Pnp3531

#print axioms Found.Pnp3531.allLe_app
#print axioms Found.Pnp3531.mod_step
#print axioms Found.Pnp3531.mod_inv
#print axioms Found.Pnp3531.mod_code
