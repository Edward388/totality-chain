/-
  T330 piece 1932. found/Pnp1932 -- the run of pushes of ones and blocks of equal length (route (a)-2,
  PNP_MAP note 91 progress 609, concrete checker H10-h): the list of a pushes of true to u (OnesKL) with its
  length and the layout OnesK of Pnp1551 from a program holding it; for a family of blocks E x r of the
  same length D placed one after another (famL), its length D n and each block at o + D r from a program
  holding the family (fam_at).

  OnesKL, OnesKL_len, OnesK_of_code, famL, famL_len, fam_at.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1929
import found.Pnp1551

namespace Found.Pnp1932

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1924 (rep)

def OnesKL (u a : Nat) : List IIns := rep (fun _ => [.base (.push u true)]) a

theorem OnesKL_len (u a : Nat) : (OnesKL u a).length = 1 * a :=
  Found.Pnp1929.rep_lenC _ 1 a (fun _ => rfl)

theorem OnesK_of_code (q : List IIns) (o u a : Nat) (h : CodeAt q o (OnesKL u a)) : Found.Pnp1551.OnesK q o u a :=
  fun i hi => by
    have t := Found.Pnp1925.code_repC q o (fun _ => [.base (.push u true)]) 1 (fun _ => rfl) a i hi h 0 _ rfl
    rw [Nat.one_mul, Nat.add_zero] at t
    exact t

/-- Blocks E (o + D r) r for r < n, one after another. -/
def famL (E : Nat -> Nat -> List IIns) (o D n : Nat) : List IIns := rep (fun r => E (o + D * r) r) n

theorem famL_len (E : Nat -> Nat -> List IIns) (o D n : Nat) (hE : forall x r, (E x r).length = D) :
    (famL E o D n).length = D * n :=
  Found.Pnp1929.rep_lenC _ D n (fun r => hE (o + D * r) r)

theorem fam_at (q : List IIns) (E : Nat -> Nat -> List IIns) (o D n : Nat) (hE : forall x r, (E x r).length = D)
    (h : CodeAt q o (famL E o D n)) (r : Nat) (hr : r < n) : CodeAt q (o + D * r) (E (o + D * r) r) :=
  Found.Pnp1925.code_repC q o (fun r => E (o + D * r) r) D (fun r => hE (o + D * r) r) n r hr h

end Found.Pnp1932

#print axioms Found.Pnp1932.OnesKL
#print axioms Found.Pnp1932.OnesKL_len
#print axioms Found.Pnp1932.OnesK_of_code
#print axioms Found.Pnp1932.famL
#print axioms Found.Pnp1932.famL_len
#print axioms Found.Pnp1932.fam_at
