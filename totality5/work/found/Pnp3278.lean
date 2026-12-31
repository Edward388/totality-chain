/-
  T330 piece 3278. found/Pnp3278 -- chain 3, step C3-7 s4 (18t-7c-1): the code of a number as a program. The TL code of
  n is cV (vcN n) = enc NIL (enc NIL (... NIL)). n steps of x |-> enc NIL x from NIL give it (iter_nStep), each state
  has length 6 i + 2 (len_iter), so when n is given in unary and n <= |z| the code is one program (cf_vcN).
    * nStep, cf_nStep, iter_nStep, len_iter, BN, cf_vcN.
  CIC dependence: none.
-/
import found.Pnp3275
import found.Owf272
namespace Found.Pnp3278
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_ext)
open Found.Owf215 (iterL)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)

/-- one step: put NIL in front. -/
def nStep (x : List Bool) : List Bool := enc NIL x

theorem cf_nStep : CompF (fun _ => True) nStep := cf_cons2 _ _ _ (cf_const _ NIL) (Found.Owf219.cf_id _)

/-- **n steps give the code of n.** -/
theorem iter_nStep : forall n : Nat, iterL nStep n NIL = cV (vcN n)
  | 0 => rfl
  | n + 1 => by
    rw [Found.Owf272.iterL_snoc, iter_nStep n]
    rfl

theorem len_iter : forall i : Nat, (iterL nStep i NIL).length = 6 * i + 2
  | 0 => rfl
  | i + 1 => by
    rw [Found.Owf272.iterL_snoc]
    show (enc NIL (iterL nStep i NIL)).length = 6 * (i + 1) + 2
    rw [enc_len, len_iter i]
    show 2 + 2 + 2 + (6 * i + 2) = 6 * (i + 1) + 2
    lib_nat

/-- the trajectory polynomial 6x + 2. -/
def BN : PE := .add (.mul (.c 6) .x) (.c 2)

/-- **the code of a number given in unary is one program.** -/
theorem cf_vcN (R : List Bool -> Prop) (nf : List Bool -> List Bool) (nz : List Bool -> Nat) (cn : CompF R nf)
    (hn : forall z, R z -> nf z = tr (nz z)) (hle : forall z, R z -> nz z <= z.length) :
    CompF R (fun z => cV (vcN (nz z))) := by
  have cI : CompF R (fun z => iterL nStep (nz z) ((fun _ => NIL) z)) :=
    Found.Owf229.cf_iterG R (fun _ => True) nStep (fun _ => NIL) nf nz cf_nStep (cf_const R NIL) cn hn BN
      (fun z hz i hi => by
        refine ⟨True.intro, ?_⟩
        rw [len_iter]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans (Nat.le_of_lt hi) (hle z hz))) 2)
  exact cf_ext R _ _ cI (fun z _ => (iter_nStep (nz z)).symm)

end Found.Pnp3278

#print axioms Found.Pnp3278.cf_nStep
#print axioms Found.Pnp3278.iter_nStep
#print axioms Found.Pnp3278.len_iter
#print axioms Found.Pnp3278.cf_vcN
