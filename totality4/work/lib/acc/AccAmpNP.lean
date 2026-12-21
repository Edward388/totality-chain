/-
  lib/acc/AccAmpNP.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification (II) in the NP form (AmpNP,
  agreed with window 5 on 2026-12-19 21:42 PST). The hard table y (n bits) is encoded by encA y = encW K (t+1)
  (bits of y as Reed–Solomon coefficients over Z/K, K prime, inner Hadamard over t+1 bits). For every word fw of the
  code length (K+1)·2^(t+1) and every a with 2a ≥ |fw| and a ≤ agr (encA y) fw there are advice positions A and a list
  size L with |A| + 1 ≤ L, L obeying the Johnson bound with pairwise agreement b (2^t·(K+1+n) ≤ b+1), and every n-bit
  z with a ≤ agr (encA z) fw that agrees with y on A equals y (amp_np). Window 5 turns the uniqueness into an NP
  language and applies the ACC hypothesis once.
    encA, mpN_bitv_inj, mem_mpN_bitv, len_encA, encA_pair, amp_np
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEncW

namespace LibAccAmpNP
open LibAccNWGen LibAccConcatPos LibAccJohnson1 LibAccAdvice LibAccEncW LibZp

def encA (K t : Nat) (y : List Bool) : List Bool := encW K (t + 1) (mpN bitv y)

theorem mpN_bitv_inj : ∀ (z1 z2 : List Bool), mpN bitv z1 = mpN bitv z2 → z1 = z2
  | [], [], _ => rfl
  | [], b :: z2, h => nomatch (show ([] : List Nat) = bitv b :: mpN bitv z2 from h)
  | a :: z1, [], h => nomatch (show bitv a :: mpN bitv z1 = ([] : List Nat) from h)
  | a :: z1, b :: z2, h => by
    have h' := List.cons.inj h
    rw [bitv_inj a b h'.1, mpN_bitv_inj z1 z2 h'.2]

theorem mem_mpN_bitv : ∀ (z : List Bool) (c : Nat), c ∈ mpN bitv z → c < 2
  | [], _, h => nomatch h
  | b :: z, c, h => by
    cases h with
    | head => exact bitv_lt b
    | tail _ h2 => exact mem_mpN_bitv z c h2

theorem len_encA (K t : Nat) (y : List Bool) : (encA K t y).length = (K + 1) * 2 ^ (t + 1) := len_encW K (t + 1) _

theorem encA_pair (m : Nat) (hp : Prime1 (LibEulerCrit.k m)) (hK : 2 ≤ LibEulerCrit.k m + 1) (n t b : Nat)
    (hT : LibEulerCrit.k m + 1 ≤ 2 ^ (t + 1)) (hb : 2 ^ t * (LibEulerCrit.k m + 1 + n) ≤ b + 1)
    (z1 z2 : List Bool) (h1 : z1.length = n) (h2 : z2.length = n) (hne : z1 ≠ z2) :
    agr (encA (LibEulerCrit.k m) t z1) (encA (LibEulerCrit.k m) t z2) ≤ b := by
  have h := encW_ne m hp n t hT (mpN bitv z1) (mpN bitv z2) ((len_mpN bitv z1).trans h1) ((len_mpN bitv z2).trans h2)
    (fun c hc => Nat.lt_of_lt_of_le (mem_mpN_bitv z1 c hc) hK) (fun c hc => Nat.lt_of_lt_of_le (mem_mpN_bitv z2 c hc) hK)
    (fun e => hne (mpN_bitv_inj z2 z1 e).symm)
  exact Nat.le_of_succ_le_succ (Nat.le_trans h hb)

/-- **AmpNP: the hard table is the unique candidate under short advice.** -/
theorem amp_np (m : Nat) (hp : Prime1 (LibEulerCrit.k m)) (hK : 2 ≤ LibEulerCrit.k m + 1) (n t a b : Nat)
    (hT : LibEulerCrit.k m + 1 ≤ 2 ^ (t + 1)) (hb : 2 ^ t * (LibEulerCrit.k m + 1 + n) ≤ b + 1)
    (fw y : List Bool) (hfw : fw.length = (LibEulerCrit.k m + 1) * 2 ^ (t + 1)) (ha : fw.length ≤ 2 * a)
    (hy : y.length = n) (hya : a ≤ agr (encA (LibEulerCrit.k m) t y) fw) :
    ∃ (A : List Nat) (L : Nat), A.length + 1 ≤ L ∧
      L * (2 * (a * a)) + L * (fw.length * fw.length) + fw.length * b
        ≤ fw.length * fw.length + L * (fw.length * b) + L * (2 * fw.length * a) ∧
      ∀ z, z.length = n → a ≤ agr (encA (LibEulerCrit.k m) t z) fw → agreeOn A y z = true → z = y :=
  amp_unique (encA (LibEulerCrit.k m) t) n a b fw y (fun z _ => (len_encA _ t z).trans hfw.symm)
    (fun z1 z2 h1 h2 hne => encA_pair m hp hK n t b hT hb z1 z2 h1 h2 hne) ha hy hya

end LibAccAmpNP

#print axioms LibAccAmpNP.mpN_bitv_inj
#print axioms LibAccAmpNP.mem_mpN_bitv
#print axioms LibAccAmpNP.len_encA
#print axioms LibAccAmpNP.encA_pair
#print axioms LibAccAmpNP.amp_np
