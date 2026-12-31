/-
  T330 piece 3533. found/Pnp3533 -- chain 3, step c5d-13u: the code hypothesis of the msOf loop.
  For j <= J = |Gt| the j-th msOf state has: layer field a suffix of the input layers (tlN_code, Pnp3529), bound field
  a tail of the input bounds (bd_code, Pnp3532), D_j <= D_J <= M and N_j <= N_J <= M (dnS_le, Pnp3520, with
  msSt_fields), and a moduli field of length j with entries at most M (mod_code, Pnp3531). With the state code bound
  st_code (Pnp3530) every state code is at most the explicit number HC (hcode_of), which is the hypothesis hcode of
  vb_msOfP (Pnp3525) once HC <= V.
    * nat_code, mul_le_r, HC, hcode_of.
  CIC dependence: none.
-/
import found.Pnp3530
import found.Pnp3531
import found.Pnp3532
import found.Pnp3520
namespace Found.Pnp3533
set_option autoImplicit false
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy)
open Found.Pnp3512 (msSt)
open Found.Pnp3514 (dnS msSt_fields)
open Found.Pnp3531 (qOf)
variable {G : List Ty}

theorem nat_code (a M : Nat) (h : a <= M) : (cV (vc .nat a)).length <= 6 * M + 2 := by
  show (cV (Found.Pnp2968.vcN a)).length <= 6 * M + 2
  rw [Found.Pnp2999.cvN_len]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 2

/-- the state code bound. -/
def HC (cG cB M J : Nat) : Nat :=
  cG + cG + 2 + (cB + cB + 2 + ((6 * M + 2) + (6 * M + 2) + 2 + ((6 * M + 2) + (6 * M + 2) + 2 +
    (J * ((6 * M + 2) + (6 * M + 2) + 2) + 2))))

/-- **the code hypothesis of the msOf loop.** -/
theorem hcode_of (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G)
    (M : Nat) (hH : Found.Pnp3518.HdOk (den Bt r) (den Dt r) (den Nt r) (den Gt r).length)
    (hDJ : (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.1 <= M)
    (hNJ : (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.2 <= M)
    (hq : forall i, i < (den Gt r).length -> qOf (msSt Gt Bt Dt Nt r i) <= M) :
    forall j, Nat.le j (den Gt r).length ->
      (cV (vc msTy (msSt Gt Bt Dt Nt r j))).length <=
        HC (cV (vc (.list glTy) (den Gt r))).length (cV (vc (.list (.prod .nat .nat)) (den Bt r))).length M (den Gt r).length := by
  intro j hj
  obtain ⟨f1, f2, f3, f4⟩ := msSt_fields Gt Bt Dt Nt r j
  obtain ⟨d1, d2⟩ := Found.Pnp3520.dnS_le (den Bt r) (den Dt r) (den Nt r) (den Gt r).length hH j (den Gt r).length hj (Nat.le_refl _)
  have c5 := Found.Pnp3531.mod_code Gt Bt Dt Nt r M (den Gt r).length hq j hj
  have c5' : (cV (vc (.list .nat) (msSt Gt Bt Dt Nt r j).2.2.2.2)).length <=
      (den Gt r).length * ((6 * M + 2) + (6 * M + 2) + 2) + 2 :=
    Nat.le_trans c5 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) 2)
  exact Found.Pnp3530.st_code _ _ _ _ _ _
    (Found.Pnp3530.st_code_tl (den Gt r) _ j f1)
    (Found.Pnp3532.bd_code Gt Bt Dt Nt r j)
    (nat_code _ M (by rw [f3]; exact Nat.le_trans d1 hDJ))
    (nat_code _ M (by rw [f4]; exact Nat.le_trans d2 hNJ))
    c5'

end Found.Pnp3533

#print axioms Found.Pnp3533.nat_code
#print axioms Found.Pnp3533.hcode_of
