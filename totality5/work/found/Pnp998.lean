/-
  T330 piece 998. found/Pnp998 -- the list code of all strings of length m is computed from m
  (route (a)-3, toward V0c in P_RM: the doubling step of Pnp995 iterated m times, with the length
  of the code of allBits i equal to pow2 i * (i + i + 2), so the trajectory is bounded by its last
  value).

  clLen_map: putting a bit in front of every member adds two per member. clLen: the code of
  allBits i has length pow2 i * (i + i + 2). clLen_mono: it grows with i. cf_allC: if m is
  computed in unary and pow2 m * (m + m + 2) is at most pe B of the input length, then the code of
  allBits m is computed.
    * e1, e2, clLen_map, clLen, clLen_mono, cf_allC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp995
import found.Pnp765
import lib.Semi

namespace Found.Pnp998

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits mapC)
open Found.Pnp9 (pow2 length_allBits length_mapC)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_ext)
open Found.Pnp614 (cList)

theorem e1 (x R n : Nat) : (x + 1) + (x + 1) + 2 + (R + n + n) = (x + x + 2 + R) + (n + 1) + (n + 1) := by lib_nat

theorem clLen_map (b : Bool) : forall xs : List (List Bool),
    (cList (fun x => x) (mapC b xs)).length = (cList (fun x => x) xs).length + xs.length + xs.length
  | [] => rfl
  | x :: xs => by
    show (enc (b :: x) (cList (fun x => x) (mapC b xs))).length = (enc x (cList (fun x => x) xs)).length + (xs.length + 1) + (xs.length + 1)
    rw [Found.Owf140.enc_len, Found.Owf140.enc_len, clLen_map b xs]
    exact e1 x.length _ xs.length

theorem e2 (P i : Nat) : (P * (i + i + 2) + P + P) + (P * (i + i + 2) + P + P) = (P + P) * ((i + 1) + (i + 1) + 2) := by lib_nat

theorem clLen : forall i : Nat, (cList (fun x => x) (allBits i)).length = pow2 i * (i + i + 2)
  | 0 => rfl
  | i + 1 => by
    show (cList (fun x => x) (mapC false (allBits i) ++ mapC true (allBits i))).length = (pow2 i + pow2 i) * _
    rw [Found.Pnp995.cl_app, Found.Pnp9.length_app, clLen_map, clLen_map, clLen i, length_allBits]
    exact e2 (pow2 i) i

theorem clLen_mono (i : Nat) : forall j : Nat, (cList (fun x => x) (allBits i)).length <= (cList (fun x => x) (allBits (i + j))).length
  | 0 => Nat.le_refl _
  | j + 1 => by
    refine Nat.le_trans (clLen_mono i j) ?_
    show _ <= (cList (fun x => x) (mapC false (allBits (i + j)) ++ mapC true (allBits (i + j)))).length
    rw [Found.Pnp995.cl_app, Found.Pnp9.length_app, clLen_map]
    exact Nat.le_trans (Nat.le_add_right _ (allBits (i + j)).length) (Nat.le_trans (Nat.le_add_right _ (allBits (i + j)).length)
      (Nat.le_add_right _ _))

theorem cf_allC (R : List Bool -> Prop) (m : List Bool -> Nat) (cm : CompF R (fun z => tr (m z))) (B : PE)
    (hb : forall z, R z -> pow2 (m z) * (m z + m z + 2) <= pe B z.length) :
    CompF R (fun z => cList (fun x => x) (allBits (m z))) := by
  have c := Found.Owf229.cf_iterG R Found.Pnp995.IsCL Found.Pnp995.dstep (fun _ => cList (fun x => x) [[]])
    (fun z => tr (m z)) m Found.Pnp995.cf_dstep (Found.Pnp271.cf_const R _) cm (fun _ _ => rfl) B (fun z hz i hi => by
      rw [Found.Pnp995.allC_val]
      refine ⟨⟨_, rfl⟩, ?_⟩
      have ⟨j, ej⟩ := Found.Pnp765.le_ex i (m z) (Nat.le_of_lt hi)
      refine Nat.le_trans (clLen_mono i j) ?_
      rw [← ej, clLen]
      exact hb z hz)
  exact cf_ext R _ _ c (fun z _ => (Found.Pnp995.allC_val (m z)).symm)

end Found.Pnp998

#print axioms Found.Pnp998.e1
#print axioms Found.Pnp998.clLen_map
#print axioms Found.Pnp998.e2
#print axioms Found.Pnp998.clLen
#print axioms Found.Pnp998.clLen_mono
#print axioms Found.Pnp998.cf_allC
