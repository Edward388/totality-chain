/-
  bsd/GenocchiFamily.lean — T39 cycle 84: assembly of the Genocchi family n = pq, p ≡ q ≡ 3 (mod 8).

  Lean 4 core plus bsd/Genocchi1, Genocchi2, Genocchi3. For primes P = 8j + 3, Q = 8k + 3, P ≠ Q, every
  descent class outside the torsion images ({±1, ±PQ} on E, {1} on E') has no primitive solution:
    E : y² = x³ − (PQ)²x   d = ±P, ±Q          M, e both even                     (Genocchi1, mod 16)
    E': y² = x³ + 4(PQ)²x  d = 2                P ∣ M and P ∣ e                     (Genocchi2)
                           d = P, 2P, PQ, 2PQ  P ∣ M and P ∣ e                     (Genocchi3)
                           d = Q, 2Q           Q ∣ M and Q ∣ e                     (Genocchi3, roles exchanged)
                           d < 0               no real solution                     (BSDChain.real_insoluble)
  With the cited exact sequence 0 → E'(Q)/φE(Q) → Q*/Q*² … (Silverman X.4.9) this is rank E_{PQ}(Q) = 0:
  PQ is not a congruent number (Genocchi). The local content above is all in Lean.
-/
import bsd.Genocchi1
import bsd.Genocchi2
import bsd.Genocchi3

namespace GenocchiFamily
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent Mod16

def P8 (j : Nat) : Nat := (j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1

theorem two_nd (j : Nat) : ¬ Dv (P8 j) 2 := fun d =>
  not_dv_of_lt _ 2 (Nat.zero_lt_succ 1)
    (Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))) d

/-- **The Genocchi family: every non-torsion class is empty (locally).** -/
theorem genocchi (j k : Nat) (hp : Pr (P8 j)) (hq : Pr (P8 k))
    (hpq : ¬ Dv (P8 j) (P8 k)) (hqp : ¬ Dv (P8 k) (P8 j)) (N M e : Nat) :
    -- E side, d = P and d = −P (and the same with Q)
    (N * N + P8 j * (P8 k * P8 k) * Mod16.q4 e = P8 j * Mod16.q4 M → odd16 (r16 M) = false ∧ odd16 (r16 e) = false) ∧
    (N * N + P8 j * Mod16.q4 M = P8 j * (P8 k * P8 k) * Mod16.q4 e → odd16 (r16 M) = false ∧ odd16 (r16 e) = false) ∧
    (N * N + P8 k * (P8 j * P8 j) * Mod16.q4 e = P8 k * Mod16.q4 M → odd16 (r16 M) = false ∧ odd16 (r16 e) = false) ∧
    (N * N + P8 k * Mod16.q4 M = P8 k * (P8 j * P8 j) * Mod16.q4 e → odd16 (r16 M) = false ∧ odd16 (r16 e) = false) ∧
    -- E' side, d = 2
    (N * N = 2 * BSDChain.q4 M + 2 * ((P8 j * P8 k) * (P8 j * P8 k)) * BSDChain.q4 e → Dv (P8 j) M ∧ Dv (P8 j) e) ∧
    -- E' side, d = P, 2P, PQ, 2PQ
    (N * N = P8 j * (M * M * (M * M)) + 4 * P8 j * (P8 k * P8 k) * (e * e * (e * e)) → Dv (P8 j) M ∧ Dv (P8 j) e) ∧
    (N * N = 2 * P8 j * (M * M * (M * M)) + 2 * P8 j * (P8 k * P8 k) * (e * e * (e * e)) → Dv (P8 j) M ∧ Dv (P8 j) e) ∧
    (N * N = P8 j * P8 k * (M * M * (M * M)) + 4 * P8 j * P8 k * (e * e * (e * e)) → Dv (P8 j) M ∧ Dv (P8 j) e) ∧
    (N * N = 2 * P8 j * P8 k * (M * M * (M * M)) + 2 * P8 j * P8 k * (e * e * (e * e)) → Dv (P8 j) M ∧ Dv (P8 j) e) ∧
    -- E' side, d = Q, 2Q
    (N * N = P8 k * (M * M * (M * M)) + 4 * P8 k * (P8 j * P8 j) * (e * e * (e * e)) → Dv (P8 k) M ∧ Dv (P8 k) e) ∧
    (N * N = 2 * P8 k * (M * M * (M * M)) + 2 * P8 k * (P8 j * P8 j) * (e * e * (e * e)) → Dv (P8 k) M ∧ Dv (P8 k) e) :=
  ⟨fun h => Genocchi1.desc_p _ _ N M e (Genocchi1.r16_38 j) (Genocchi1.r16_38 k) h,
   fun h => Genocchi1.desc_mp _ _ N M e (Genocchi1.r16_38 j) (Genocchi1.r16_38 k) h,
   fun h => Genocchi1.desc_p _ _ N M e (Genocchi1.r16_38 k) (Genocchi1.r16_38 j) h,
   fun h => Genocchi1.desc_mp _ _ N M e (Genocchi1.r16_38 k) (Genocchi1.r16_38 j) h,
   fun h => Genocchi2.desc2_pq j (P8 k) hp hpq N M e h,
   fun h => Genocchi3.class_p (j + j) (P8 k) N M e hp (two_nd j) hpq h,
   fun h => Genocchi3.class_2p (j + j) (P8 k) N M e hp (two_nd j) hpq h,
   fun h => Genocchi3.class_pq (j + j) (P8 k) N M e hp (two_nd j) hpq h,
   fun h => Genocchi3.class_2pq (j + j) (P8 k) N M e hp (two_nd j) hpq h,
   fun h => Genocchi3.class_p (k + k) (P8 j) N M e hq (two_nd k) hqp h,
   fun h => Genocchi3.class_2p (k + k) (P8 j) N M e hq (two_nd k) hqp h⟩

end GenocchiFamily

#print axioms GenocchiFamily.two_nd
#print axioms GenocchiFamily.genocchi
