/-
  lib/acc/AccPairMany3D.lean — T46 shared library, P vs NP cell 5' (round 520). Exponent form of AccPairMany3: a product
  of powers pq (fun g => m^(e g)) S q is m^(sum of e g over gates not in S) (pq_pow, pow_add'), so for a depth-3
  MOD_m circuit computing fkM B and a block pair b < c, 2^B <= m * m^N with N = sum over middle gates reaching both
  blocks of (1 + x_g) (pair_many3E); if m * m^j < 2^B for j < D then D <= N (pair_many3D).
    pow_add', pq_congr, pq_pow, gsum_jR, pair_many3E, pair_many3D
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairMany3
namespace LibAccPairMany3D
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccPairAbsC (jR)
open LibAccPairAbsV (pq)
open LibAccPairModM (fkM)
open LibAccPairModM3 (C3M)
open LibAccPairMany3 (crossS reachB pair_many3)

theorem pow_add' (m a : Nat) : ∀ b, Nat.pow m (a + b) = Nat.pow m a * Nat.pow m b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show Nat.pow m (a + b) * m = Nat.pow m a * (Nat.pow m b * m)
    rw [pow_add' m a b]
    generalize Nat.pow m a = P
    generalize Nat.pow m b = Q
    lib_nat

theorem pq_congr (q q' : Nat → Nat) (S : Nat → Bool) : ∀ r, (∀ g, g < r → q g = q' g) → pq q S r = pq q' S r
  | 0, _ => rfl
  | r + 1, h => by
    show cond (S r) (pq q S r) (pq q S r * q r) = cond (S r) (pq q' S r) (pq q' S r * q' r)
    rw [pq_congr q q' S r (fun g hg => h g (Nat.lt_trans hg (Nat.lt_succ_self r))), h r (Nat.lt_succ_self r)]

theorem pq_pow (m : Nat) (e : Nat → Nat) (S : Nat → Bool) :
    ∀ r, pq (fun g => Nat.pow m (e g)) S r = Nat.pow m (gsum (fun g => cond (S g) 0 (e g)) r)
  | 0 => rfl
  | r + 1 => by
    show cond (S r) (pq (fun g => Nat.pow m (e g)) S r) (pq (fun g => Nat.pow m (e g)) S r * Nat.pow m (e r))
      = Nat.pow m (gsum (fun g => cond (S g) 0 (e g)) r + cond (S r) 0 (e r))
    rw [pq_pow m e S r]
    cases S r
    · exact (pow_add' m _ _).symm
    · rfl

theorem gsum_jR (S : Nat → Bool) : ∀ r, gsum (fun g => cond (S g) 0 1) r = jR S r
  | 0 => rfl
  | r + 1 => by
    show gsum (fun g => cond (S g) 0 1) r + cond (S r) 0 1 = jR S r + cond (S r) 0 1
    rw [gsum_jR S r]

/-- **Depth-3 MOD_m, exponent form: 2^B <= m * m^N, N = sum over crossing middle gates of 1 + x_g.** -/
theorem pair_many3E (m B : Nat) (hpos : 0 < m) (n r q k : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM B x k) (b c : Nat) (hbc : b < c) (hck : c < k) :
    Nat.pow 2 B ≤ m * Nat.pow m (gsum (fun g => cond (!reachB m B n r c a cw g || !reachB m B n r b a cw g) 0
      (jR (crossS m B n b c a cw g) r + 1)) q) := by
  have p := pair_many3 m B hpos n r q k a hb cw hm T hC b c hbc hck
  have e1 : ∀ g, m * pq (fun _ => m) (crossS m B n b c a cw g) r = Nat.pow m (jR (crossS m B n b c a cw g) r + 1) := by
    intro g
    have i1 : pq (fun _ => m) (crossS m B n b c a cw g) r = pq (fun _ => Nat.pow m 1) (crossS m B n b c a cw g) r :=
      pq_congr _ _ _ r (fun _ _ => (Nat.one_mul m).symm)
    rw [i1, pq_pow m (fun _ => 1) _ r, gsum_jR]
    exact Nat.mul_comm _ _
  have e2 : pq (fun g => m * pq (fun _ => m) (crossS m B n b c a cw g) r)
      (fun g => !reachB m B n r c a cw g || !reachB m B n r b a cw g) q
      = pq (fun g => Nat.pow m (jR (crossS m B n b c a cw g) r + 1))
      (fun g => !reachB m B n r c a cw g || !reachB m B n r b a cw g) q :=
    pq_congr _ _ _ q (fun g _ => e1 g)
  rw [e2, pq_pow] at p
  exact p

/-- **Depth-3 MOD_m: with m * m^j < 2^B for j < D, each block pair has sum over crossing middle gates of 1 + x_g >= D.** -/
theorem pair_many3D (m B : Nat) (hpos : 0 < m) (n r q k D : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM B x k) (hD : ∀ j, j < D → m * Nat.pow m j < Nat.pow 2 B)
    (b c : Nat) (hbc : b < c) (hck : c < k) :
    D ≤ gsum (fun g => cond (!reachB m B n r c a cw g || !reachB m B n r b a cw g) 0
      (jR (crossS m B n b c a cw g) r + 1)) q := by
  have p := pair_many3E m B hpos n r q k a hb cw hm T hC b c hbc hck
  match Nat.lt_or_ge (gsum (fun g => cond (!reachB m B n r c a cw g || !reachB m B n r b a cw g) 0
      (jR (crossS m B n b c a cw g) r + 1)) q) D with
  | .inr g => exact g
  | .inl l => exact absurd p (Nat.not_le_of_gt (hD _ l))

end LibAccPairMany3D

#print axioms LibAccPairMany3D.pow_add'
#print axioms LibAccPairMany3D.pq_congr
#print axioms LibAccPairMany3D.pq_pow
#print axioms LibAccPairMany3D.gsum_jR
#print axioms LibAccPairMany3D.pair_many3E
#print axioms LibAccPairMany3D.pair_many3D
