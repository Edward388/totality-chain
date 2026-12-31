/-
  T330 piece 243. found/Pnp243 -- reading a register from a coded register list is computed
  (route W, W3 step U2 (c2)).

  A register list rs is coded as the enc chain encR rs = enc r0 (enc r1 (... [])). On
  enc (1^r) (encR rs) with r < |rs|, dropping r entries and taking the first gives register r
  (Pnp239.nthR); by Owf229.cf_iterG this is computed (Owf219.CompF).
    * encR, dropR, iter_sE: iterL sE i (encR rs) = encR (dropR i rs) for i <= |rs|;
    * ise_drop, fst_drop: the entry at i < |rs|;
    * len_dropR: the intermediate strings are no longer than the input;
    * RR, readF, read_val, cf_read.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp242
import found.Pnp239

namespace Found.Pnp243

open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp)
open Found.Owf229 (cf_iterG)
open Found.Pnp238 (len_app')
open Found.Pnp239 (nthR)
open Found.Pnp242 (len_enc)

def encR : List (List Bool) -> List Bool
  | [] => []
  | v :: rs => enc v (encR rs)

def dropR : Nat -> List (List Bool) -> List (List Bool)
  | 0, rs => rs
  | _ + 1, [] => []
  | n + 1, _ :: rs => dropR n rs

theorem iter_sE : forall (i : Nat) (rs : List (List Bool)), i <= rs.length -> iterL sE i (encR rs) = encR (dropR i rs)
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, v :: rs, h => by
    show iterL sE i (sE (enc v (encR rs))) = encR (dropR i rs)
    rw [sE_enc]
    exact iter_sE i rs (Nat.le_of_succ_le_succ h)

theorem ise_drop : forall (i : Nat) (rs : List (List Bool)), i < rs.length -> IsE (encR (dropR i rs))
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, v :: rs, _ => Exists.intro v (Exists.intro (encR rs) rfl)
  | i + 1, _ :: rs, h => ise_drop i rs (Nat.lt_of_succ_lt_succ h)

theorem fst_drop : forall (i : Nat) (rs : List (List Bool)), i < rs.length -> fE (encR (dropR i rs)) = nthR rs i
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, v :: rs, _ => fE_enc v (encR rs)
  | i + 1, _ :: rs, h => fst_drop i rs (Nat.lt_of_succ_lt_succ h)

theorem len_dropR : forall (i : Nat) (rs : List (List Bool)), (encR (dropR i rs)).length <= (encR rs).length
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | i + 1, v :: rs => Nat.le_trans (len_dropR i rs) (len_enc v (encR rs))

def RR (z : List Bool) : Prop :=
  Exists fun r : Nat => Exists fun rs : List (List Bool) => r < rs.length /\ z = enc (tr r) (encR rs)

def walkF (z : List Bool) : List Bool := iterL sE (fE z).length (sE z)
def readF (z : List Bool) : List Bool := fE (walkF z)

theorem walk_val (r : Nat) (rs : List (List Bool)) (h : r <= rs.length) :
    walkF (enc (tr r) (encR rs)) = encR (dropR r rs) := by
  show iterL sE (fE (enc (tr r) (encR rs))).length (sE (enc (tr r) (encR rs))) = _
  rw [fE_enc, sE_enc, tr_len]
  exact iter_sE r rs h

theorem read_val (r : Nat) (rs : List (List Bool)) (h : r < rs.length) :
    readF (enc (tr r) (encR rs)) = nthR rs r := by
  show fE (walkF (enc (tr r) (encR rs))) = _
  rw [walk_val r rs (Nat.le_of_lt h)]
  exact fst_drop r rs h

theorem rr_isE (z : List Bool) (h : RR z) : IsE z :=
  match h with
  | Exists.intro r (Exists.intro rs hr) => Exists.intro (tr r) (Exists.intro (encR rs) hr.2)

theorem cf_walk : CompF RR walkF := by
  refine cf_iterG RR IsE sE sE fE (fun z => (fE z).length) cf_drop (cf_mono IsE RR sE cf_drop rr_isE)
    (cf_mono IsE RR fE cf_fst rr_isE) ?_ .x ?_
  · intro z hz
    have ⟨r, rs, _, he⟩ := hz
    rw [he, fE_enc, tr_len]
  · intro z hz i hi
    have ⟨r, rs, hr, he⟩ := hz
    rw [he, fE_enc, tr_len] at hi
    rw [he, sE_enc, iter_sE i rs (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_of_lt hr))]
    exact And.intro (ise_drop i rs (Nat.lt_trans hi hr))
      (Nat.le_trans (len_dropR i rs) (len_enc (tr r) (encR rs)))

theorem cf_read : CompF RR readF :=
  cf_comp RR IsE walkF fE cf_walk cf_fst (fun z hz =>
    match hz with
    | Exists.intro r (Exists.intro rs hr) => by
      rw [hr.2, walk_val r rs (Nat.le_of_lt hr.1)]
      exact ise_drop r rs hr.1)

end Found.Pnp243

#print axioms Found.Pnp243.iter_sE
#print axioms Found.Pnp243.ise_drop
#print axioms Found.Pnp243.fst_drop
#print axioms Found.Pnp243.len_dropR
#print axioms Found.Pnp243.walk_val
#print axioms Found.Pnp243.read_val
#print axioms Found.Pnp243.cf_walk
#print axioms Found.Pnp243.cf_read
#print axioms Found.Pnp243.rr_isE
