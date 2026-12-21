/-
  T330 piece 2333. found/Pnp2333 -- a padding always exists, so one register's level checks are one sorted pass (cell
  3, local check of a run record).

  padL B L m lists the keys kb 4 (kb B (L + i) 0) 0 for i < m: the key of a write at step 0 of the levels L, L + 1, ...
  Every such list is strictly increasing, lies at or above the first key of level L, consists of write keys and starts
  at level L (pad_ok). For every key list K there is a power of two 2^k at least |K| (le_pow, le_ex), so a padding of
  length 2^k - |K| exists (pad_exists), and reg_check states the per-register level condition as one sorted pass on a
  list of length 2^k with no further hypothesis on the padding.
    * padL, len_padL, le_ex, le_pow, PadOk, pad_ok, pad_exists, reg_check.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2332

namespace Found.Pnp2333

set_option autoImplicit false

open Found.Pnp2303 (Op)
open Found.Pnp2305 (Ev lev chkE)
open Found.Pnp2310 (srt)
open Found.Pnp2311 (srtB)
open Found.Pnp2323 (kb kb_hi)
open Found.Pnp2324 (evI)
open Found.Pnp2325 (AllGe srt_cons)
open Found.Pnp2326 (kA LvLt base_le)
open Found.Pnp2328 (cK PadW HeadGe decK_key)
open Found.Pnp2332 (reg_sorted)
open Found.Pnp650 (len_app)

def padL (B : Nat) : Nat -> Nat -> List Nat
  | _, 0 => []
  | L, m + 1 => kb 4 (kb B L 0) 0 :: padL B (L + 1) m

theorem len_padL (B : Nat) : forall (L m : Nat), (padL B L m).length = m
  | _, 0 => rfl
  | L, m + 1 => congrArg Nat.succ (len_padL B (L + 1) m)

theorem le_ex : forall (a b : Nat), a <= b -> Exists fun m => a + m = b
  | 0, b, _ => ⟨b, Nat.zero_add b⟩
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => match le_ex a b (Nat.le_of_succ_le_succ h) with
    | ⟨m, hm⟩ => ⟨m, by rw [Nat.succ_add, hm]⟩

theorem le_pow : forall n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have ih := le_pow n
    show n + 1 < 2 ^ n * 2
    rw [Nat.mul_two]
    exact Nat.add_lt_add_of_lt_of_le ih (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le n) ih))

def PadOk (B L : Nat) (pad : List Nat) : Prop :=
  srt pad = true /\ AllGe (kb 4 (kb B L 0) 0) pad /\ PadW pad /\ HeadGe B L pad

theorem pad_ok (B : Nat) (hB : 0 < B) : forall (L m : Nat), PadOk B L (padL B L m)
  | _, 0 => ⟨rfl, True.intro, True.intro, True.intro⟩
  | L, m + 1 => by
    have ih := pad_ok B hB (L + 1) m
    have hlt : kb 4 (kb B L 0) 0 < kb 4 (kb B (L + 1) 0) 0 :=
      kb_hi 4 _ _ 0 0 (kb_hi B L (L + 1) 0 0 (Nat.lt_succ_self L) hB) (Nat.zero_lt_succ 3)
    refine ⟨srt_cons _ _ _ ih.1 ih.2.1 hlt, ⟨Nat.le_refl _, ?_⟩, ⟨⟨kb B L 0, rfl⟩, ih.2.2.1⟩, ?_⟩
    · exact Found.Pnp2325.ge_mono _ _ (base_le B L) _ ih.2.1
    · show L <= (Found.Pnp2328.decK B (kb 4 (kb B L 0) (Found.Pnp2325.code (Ev.W false)))).1
      rw [decK_key B L 0 (Ev.W false) hB]
      exact Nat.le_refl L

theorem pad_exists (B L : Nat) (hB : 0 < B) (K : List Nat) :
    Exists fun k : Nat => Exists fun pad : List Nat => (K ++ pad).length = 2 ^ k /\ PadOk B L pad :=
  match le_ex K.length (2 ^ K.length) (Nat.le_of_lt (le_pow K.length)) with
  | ⟨m, hm⟩ => ⟨K.length, padL B L m, by rw [len_app, len_padL]; exact hm, pad_ok B hB L m⟩

/-- One register: for a padding of the right shape and length, the sorted pass is the level condition. -/
theorem reg_check (B L : Nat) (hB : 0 < B) (ini : Nat -> Option Bool) (A : List (Op × Nat))
    (hA : 0 + A.length <= B) (hL : LvLt L (evI 0 A)) :
    Exists fun k : Nat => Exists fun pad : List Nat =>
      Iff (cK B ini none none (srtB k (kA B (evI 0 A) ++ pad)) = true)
        (forall l, l < L -> chkE (ini l) (lev l A) = true) :=
  match pad_exists B L hB (kA B (evI 0 A)) with
  | ⟨k, pad, hlen, hp⟩ => ⟨k, pad, reg_sorted k B L ini A pad hlen hA hL hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩

end Found.Pnp2333
#print axioms Found.Pnp2333.padL
#print axioms Found.Pnp2333.len_padL
#print axioms Found.Pnp2333.le_ex
#print axioms Found.Pnp2333.le_pow
#print axioms Found.Pnp2333.PadOk
#print axioms Found.Pnp2333.pad_ok
#print axioms Found.Pnp2333.pad_exists
#print axioms Found.Pnp2333.reg_check
