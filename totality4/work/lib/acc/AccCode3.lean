import lib.ModN
/-
  lib/acc/AccCode3.lean — T46 shared library, P vs NP cell 5' (round 440, Smolensky lemma part 4: base-3 codes).
  enc c M packs the residues mod 3 of c 0 .. c (M-1) into a number below 3^M (enc_lt); dec j m reads digit m
  (dec_lt). Decoding an encoding gives the residues back (dec_enc), encoding the digits of i < 3^K gives i
  (enc_dec), and enc only sees residues (enc_congr). Uses LibMod.dv/md, no core division.
    dec_lt, enc_lt, dec_enc, enc_dec, enc_congr
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccCode3
open LibMod

def dec (j : Nat) : Nat → Nat
  | 0 => md 3 j
  | m + 1 => dec (dv 3 j) m

def enc (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => md 3 (c 0) + 3 * enc (fun m => c (m + 1)) M

theorem dec_lt : ∀ (m j : Nat), dec j m < 3
  | 0, j => md_lt (by decide : 0 < 3) j
  | m + 1, j => dec_lt m (dv 3 j)

theorem enc_lt : ∀ (M : Nat) (c : Nat → Nat), enc c M < 3 ^ M
  | 0, _ => Nat.zero_lt_one
  | M + 1, c => by
    show md 3 (c 0) + 3 * enc (fun m => c (m + 1)) M < 3 ^ M * 3
    have h1 : enc (fun m => c (m + 1)) M + 1 ≤ 3 ^ M := enc_lt M _
    have h2 : md 3 (c 0) < 3 := md_lt (by decide : 0 < 3) _
    have h3 : 3 * (enc (fun m => c (m + 1)) M + 1) ≤ 3 * 3 ^ M := Nat.mul_le_mul_left 3 h1
    have h4 : md 3 (c 0) + 3 * enc (fun m => c (m + 1)) M < 3 * (enc (fun m => c (m + 1)) M + 1) := by
      have e : 3 * (enc (fun m => c (m + 1)) M + 1) = 3 + 3 * enc (fun m => c (m + 1)) M := by
        generalize enc (fun m => c (m + 1)) M = a
        lib_nat
      rw [e]
      exact Nat.add_lt_add_right h2 _
    exact Nat.lt_of_lt_of_le h4 (Nat.le_trans h3 (Nat.le_of_eq (Nat.mul_comm 3 _)))

theorem dec_enc : ∀ (M : Nat) (c : Nat → Nat) (m : Nat), m < M → dec (enc c M) m = md 3 (c m)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | M + 1, c, m, h => by
    have u := md_unique (md_lt (by decide : 0 < 3) (c 0))
      (show md 3 (c 0) + 3 * enc (fun m => c (m + 1)) M = 3 * enc (fun m => c (m + 1)) M + md 3 (c 0) from
        Nat.add_comm _ _)
    match m, h with
    | 0, _ =>
      show md 3 (md 3 (c 0) + 3 * enc (fun m => c (m + 1)) M) = md 3 (c 0)
      exact u.1
    | m' + 1, h' =>
      show dec (dv 3 (md 3 (c 0) + 3 * enc (fun m => c (m + 1)) M)) m' = md 3 (c (m' + 1))
      rw [u.2]
      exact dec_enc M (fun m => c (m + 1)) m' (Nat.lt_of_succ_lt_succ h')

theorem enc_dec : ∀ (K i : Nat), i < 3 ^ K → enc (dec i) K = i
  | 0, 0, _ => rfl
  | 0, k + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero k)
  | K + 1, i, h => by
    show md 3 (md 3 i) + 3 * enc (dec (dv 3 i)) K = i
    have hs := spec 3 i
    have hq : dv 3 i < 3 ^ K := by
      have a : 3 * dv 3 i < 3 * 3 ^ K := by
        have b : 3 * dv 3 i ≤ i := by
          have : 3 * dv 3 i ≤ 3 * dv 3 i + md 3 i := Nat.le_add_right _ _
          exact Nat.le_trans this (Nat.le_of_eq hs.symm)
        exact Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le h (Nat.le_of_eq (Nat.mul_comm _ 3)))
      match Nat.lt_or_ge (dv 3 i) (3 ^ K) with
      | .inl l => exact l
      | .inr g => exact absurd a (Nat.not_lt_of_le (Nat.mul_le_mul_left 3 g))
    rw [md_md (by decide : 0 < 3), enc_dec K (dv 3 i) hq, Nat.add_comm]
    exact hs.symm

theorem enc_congr : ∀ (M : Nat) (c d : Nat → Nat), (∀ m, m < M → md 3 (c m) = md 3 (d m)) → enc c M = enc d M
  | 0, _, _, _ => rfl
  | M + 1, c, d, h => by
    show md 3 (c 0) + 3 * enc (fun m => c (m + 1)) M = md 3 (d 0) + 3 * enc (fun m => d (m + 1)) M
    rw [h 0 (Nat.zero_lt_succ M), enc_congr M _ _ (fun m hm => h (m + 1) (Nat.succ_lt_succ hm))]

end LibAccCode3

#print axioms LibAccCode3.dec_lt
#print axioms LibAccCode3.enc_lt
#print axioms LibAccCode3.dec_enc
#print axioms LibAccCode3.enc_dec
#print axioms LibAccCode3.enc_congr
