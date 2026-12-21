/-
  T330 piece 2184. found/Pnp2184 -- reversing a string is computed (4th cell, hNo step H4: the Horner
  value evI of the advice-bit checker takes the coefficients from the last one, so the witness bits are
  read in reverse).

  The step gR moves the first bit of the second part of a pair to the front of the first part; on a
  pair with an empty second part it changes nothing (gR_cons, gR_nil). |r| steps from enc a r give
  enc (rvO r a) [] (iterR), every intermediate state is a pair whose two parts have the same total
  length (iter_inv), so the iteration is computed (cf_revT: revT z = rvO z [] on every string).
    * rvO, gR, gR_cons, gR_nil, iter_inv, iterR, cf_gR, revT, revT_val, cf_revT, len_rvO.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2183
import lib.Semi

namespace Found.Pnp2184

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_comp cf_ext cf_id)

def rvO : List Bool -> List Bool -> List Bool
  | [], a => a
  | c :: r, a => rvO r (c :: a)

theorem len_rvO : forall (r a : List Bool), (rvO r a).length = r.length + a.length
  | [], a => (Nat.zero_add a.length).symm
  | c :: r, a => by
    show (rvO r (c :: a)).length = r.length + 1 + a.length
    rw [len_rvO r (c :: a)]
    show r.length + (a.length + 1) = r.length + 1 + a.length
    lib_nat

def gR (s : List Bool) : List Bool := enc (tk 1 (sE s) ++ fE s) (dp 1 (sE s))

theorem gR_cons (a : List Bool) (c : Bool) (r : List Bool) : gR (enc a (c :: r)) = enc (c :: a) r := by
  unfold gR
  rw [fE_enc, sE_enc]
  cases r with
  | nil => rfl
  | cons _ _ => rfl

theorem gR_nil (a : List Bool) : gR (enc a []) = enc a [] := by
  unfold gR
  rw [fE_enc, sE_enc]
  rfl

theorem iter_inv : forall (i : Nat) (a r : List Bool), Exists fun a' => Exists fun r' =>
    iterL gR i (enc a r) = enc a' r' /\ a'.length + r'.length = a.length + r.length
  | 0, a, r => Exists.intro a (Exists.intro r (And.intro rfl rfl))
  | i + 1, a, [] => by
    show Exists fun a' => Exists fun r' => iterL gR i (gR (enc a [])) = enc a' r' /\ _
    rw [gR_nil]
    exact iter_inv i a []
  | i + 1, a, c :: r => by
    show Exists fun a' => Exists fun r' => iterL gR i (gR (enc a (c :: r))) = enc a' r' /\ _
    rw [gR_cons]
    have ⟨a', r', h1, h2⟩ := iter_inv i (c :: a) r
    refine Exists.intro a' (Exists.intro r' (And.intro h1 ?_))
    rw [h2]
    show a.length + 1 + r.length = a.length + (r.length + 1)
    lib_nat

theorem iterR : forall (r a : List Bool) (n : Nat), r.length <= n -> iterL gR n (enc a r) = enc (rvO r a) []
  | [], a, n, _ => Found.Pnp261.iter_fix gR _ (gR_nil a) n
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | c :: r, a, n + 1, h => by
    show iterL gR n (gR (enc a (c :: r))) = _
    rw [gR_cons]
    exact iterR r (c :: a) n (Nat.le_of_succ_le_succ h)

theorem cf_gR : CompF IsE gR := by
  have cS : CompF IsE sE := cf_drop
  have cT : CompF IsE (fun s => tk 1 (sE s)) :=
    Found.Owf275.cf_tk2 IsE (fun _ => tr 1) sE (Found.Owf274.cf_one IsE) cS (fun _ => 1) (fun _ _ => rfl)
  have cD : CompF IsE (fun s => dp 1 (sE s)) :=
    Found.Owf275.cf_dp2 IsE (fun _ => tr 1) sE (Found.Owf274.cf_one IsE) cS (fun _ => 1) (fun _ _ => rfl)
  have cA : CompF IsE (fun s => tk 1 (sE s) ++ fE s) := Found.Owf274.cf_app2 IsE _ _ cT cf_fst
  exact Found.Owf274.cf_cons2 IsE _ _ cA cD

def revT (z : List Bool) : List Bool := fE (iterL gR z.length (enc [] z))

theorem revT_val (z : List Bool) : revT z = rvO z [] := by
  unfold revT
  rw [iterR z [] z.length (Nat.le_refl _), fE_enc]

theorem cf_revT : CompF (fun _ => True) revT := by
  have cI : CompF (fun _ => True) (fun z => iterL gR z.length (enc [] z)) := by
    refine Found.Owf229.cf_iterG (fun _ => True) IsE gR (fun z => enc [] z) (fun z => tr z.length) (fun z => z.length) cf_gR
      (Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil _) (cf_id _)) (Found.Owf222.cf_len _) (fun _ _ => rfl)
      (.add (.add .x .x) (.c 2)) ?_
    intro z _ i _
    have ⟨a', r', h1, h2⟩ := iter_inv i [] z
    rw [h1]
    refine And.intro (Exists.intro a' (Exists.intro r' rfl)) ?_
    rw [Found.Owf140.enc_len]
    show a'.length + a'.length + 2 + r'.length <= z.length + z.length + 2
    have e : z.length = a'.length + r'.length := by rw [h2]; exact (Nat.zero_add _).symm
    rw [e]
    have e2 : a'.length + a'.length + 2 + r'.length + r'.length = a'.length + r'.length + (a'.length + r'.length) + 2 := by
      lib_nat
    rw [<- e2]
    exact Nat.le_add_right _ _
  have c := cf_comp (fun _ => True) IsE _ fE cI cf_fst (fun z _ => by
    have ⟨a', r', h1, _⟩ := iter_inv z.length [] z
    rw [h1]
    exact Exists.intro a' (Exists.intro r' rfl))
  exact c

end Found.Pnp2184

#print axioms Found.Pnp2184.rvO
#print axioms Found.Pnp2184.len_rvO
#print axioms Found.Pnp2184.gR
#print axioms Found.Pnp2184.gR_cons
#print axioms Found.Pnp2184.gR_nil
#print axioms Found.Pnp2184.iter_inv
#print axioms Found.Pnp2184.iterR
#print axioms Found.Pnp2184.cf_gR
#print axioms Found.Pnp2184.revT
#print axioms Found.Pnp2184.revT_val
#print axioms Found.Pnp2184.cf_revT
