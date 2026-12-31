/-
  T330 piece 242. found/Pnp242 -- fetching the code from instruction pc on is computed (route W,
  W3 step U2 (c): the universal interpreter finds the instruction at pc).

  On enc (1^pc) (encP P) with pc <= |P|, skipping pc instruction codes leaves encP (dropI pc P);
  by Owf229.cf_iterG this is computed (Owf219.CompF), with every intermediate string a suffix
  of the input that begins with an instruction code.
    * dropI, iter_skip: iterL skipI n (encP P) = encP (dropI n P) for n <= |P|;
    * code_drop: encP (dropI n P) begins with an instruction code for n < |P|;
    * len_drop, len_enc: the intermediate strings are no longer than the input;
    * FR, fetchF, fetch_val, cf_fetch.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp241

namespace Found.Pnp242

open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono)
open Found.Owf229 (cf_iterG)
open Found.Pnp238 (encI encP len_app')
open Found.Pnp241 (skipI skip_enc Code cf_skip)

def dropI : Nat -> List Ins -> List Ins
  | 0, P => P
  | _ + 1, [] => []
  | n + 1, _ :: P => dropI n P

theorem iter_skip : forall (n : Nat) (P : List Ins), n <= P.length -> iterL skipI n (encP P) = encP (dropI n P)
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, i :: P, h => by
    show iterL skipI n (skipI (encI i ++ encP P)) = encP (dropI n P)
    rw [skip_enc]
    exact iter_skip n P (Nat.le_of_succ_le_succ h)

theorem code_drop : forall (n : Nat) (P : List Ins), n < P.length -> Code (encP (dropI n P))
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, i :: P, _ => Exists.intro i (Exists.intro (encP P) rfl)
  | n + 1, _ :: P, h => code_drop n P (Nat.lt_of_succ_lt_succ h)

theorem len_drop : forall (n : Nat) (P : List Ins), (encP (dropI n P)).length <= (encP P).length
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, i :: P => by
    refine Nat.le_trans (len_drop n P) ?_
    show (encP P).length <= (encI i ++ encP P).length
    rw [len_app']
    exact Nat.le_add_left _ _

theorem len_enc (x w : List Bool) : w.length <= (enc x w).length := by
  show w.length <= (dbl x ++ (true :: true :: w)).length
  rw [len_app']
  exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_add_left _ _)

def FR (z : List Bool) : Prop :=
  Exists fun pc : Nat => Exists fun P : List Ins => pc <= P.length /\ z = enc (tr pc) (encP P)

def fetchF (z : List Bool) : List Bool := iterL skipI (fE z).length (sE z)

theorem fetch_val (pc : Nat) (P : List Ins) (h : pc <= P.length) :
    fetchF (enc (tr pc) (encP P)) = encP (dropI pc P) := by
  show iterL skipI (fE (enc (tr pc) (encP P))).length (sE (enc (tr pc) (encP P))) = _
  rw [fE_enc, sE_enc, tr_len]
  exact iter_skip pc P h

theorem fr_isE (z : List Bool) (h : FR z) : IsE z :=
  match h with
  | Exists.intro pc (Exists.intro P hP) => Exists.intro (tr pc) (Exists.intro (encP P) hP.2)

theorem cf_fetch : CompF FR fetchF := by
  refine cf_iterG FR Code skipI sE fE (fun z => (fE z).length) cf_skip (cf_mono IsE FR sE cf_drop fr_isE)
    (cf_mono IsE FR fE cf_fst fr_isE) ?_ .x ?_
  · intro z hz
    have ⟨pc, P, _, he⟩ := hz
    rw [he, fE_enc, tr_len]
  · intro z hz i hi
    have ⟨pc, P, hpc, he⟩ := hz
    rw [he, fE_enc, tr_len] at hi
    rw [he, sE_enc, iter_skip i P (Nat.le_trans (Nat.le_of_lt hi) hpc)]
    exact And.intro (code_drop i P (Nat.lt_of_lt_of_le hi hpc))
      (Nat.le_trans (len_drop i P) (len_enc (tr pc) (encP P)))

end Found.Pnp242

#print axioms Found.Pnp242.iter_skip
#print axioms Found.Pnp242.code_drop
#print axioms Found.Pnp242.len_drop
#print axioms Found.Pnp242.len_enc
#print axioms Found.Pnp242.fetch_val
#print axioms Found.Pnp242.cf_fetch
#print axioms Found.Pnp242.fr_isE
