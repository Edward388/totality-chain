/-
  hodge/QFam.lean — T41 cycle 764 (goal G470c): the μ_q-orbit family. For m = q·k (q, k ≥ 1) and 0 < a < k the
  character [a + i·k (i < q)] ⊔ [qk − qa] is balanced. q = 1: complementary pair; q = 2: Triple; q = 3: ThirdFam;
  computation: every q ≤ 7, k < 15.

  Lean 4 core plus hodge/PermSum (perm_sum, gl), hodge/OrbitSum (redq, sumF), hodge/ScaleBal (gcd_down),
  hodge/UnitMul (unit_mul), hodge/PairBal (not_dv), hodge/InductiveStep (pair_m), hodge/TwistBal, lib/Semi.
    tsum_gl     T_t(gl g q) = Σ_{i<q} ⟨t·g i⟩
    tri_id      Σ_{i<q} i + Σ_{i<q} i + q = q·q
    qfam_bal    the statement
-/
import hodge.PermSum
import hodge.ScaleBal

namespace QFam
open FTAChain Indecomp HalfGeneral GcdHand ModHand TwistBal PairBal UnitMul OrbitSum PermSum

theorem tsum_gl (m t : Nat) (g : Nat → Nat) : ∀ q, tsum m t (gl g q) = sumF (fun i => (t * g i) % m) q
  | 0 => rfl
  | q + 1 => by
    show (t * g q) % m + tsum m t (gl g q) = sumF (fun i => (t * g i) % m) q + (t * g q) % m
    rw [tsum_gl m t g q, Nat.add_comm]

theorem tri_id : ∀ q, sumF (fun i => i) q + sumF (fun i => i) q + q = q * q
  | 0 => rfl
  | q + 1 => by
    show sumF (fun i => i) q + q + (sumF (fun i => i) q + q) + (q + 1) = (q + 1) * (q + 1)
    have ih := tri_id q
    have e : sumF (fun i => i) q + q + (sumF (fun i => i) q + q) + (q + 1)
        = (sumF (fun i => i) q + sumF (fun i => i) q + q) + (q + q + 1) := by lib_nat
    rw [e, ih]; lib_nat

theorem len_gl (g : Nat → Nat) (q : Nat) : (gl g q ++ [0]).length = q + 1 := by
  rw [BalAppend.len_app, gl_len]; rfl

theorem qfam_bal (q k a : Nat) (hq : 0 < q) (ha0 : 0 < a) (hak : a < k) :
    bal (q * k) (gl (fun i => a + i * k) q ++ [q * k - q * a]) = true := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le a) hak
  have hM : 0 < q * k := Nat.mul_pos hq hk
  have hqa : q * a ≤ q * k := Nat.mul_le_mul_left q (Nat.le_of_lt hak)
  generalize hz : q * k - q * a = z
  have hza : z + q * a = q * k := by rw [← hz]; exact sub_add' _ _ hqa
  have hz0 : 0 < z := by
    cases z with
    | zero =>
      rw [Nat.zero_add] at hza
      have := Nat.le_of_mul_le_mul_left (Nat.le_of_eq hza.symm) hq
      exact absurd this (Nat.not_le_of_lt hak)
    | succ z => exact Nat.succ_pos z
  have hzm : z < q * k := by
    rw [← hza]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hq ha0)
  unfold bal FermatPrime.units
  apply all_fr_intro
  intro t _ hp
  have hg : Nat.gcd t (q * k) = 1 := Nat.eq_of_beq_eq_true hp
  -- t mod q is a unit of q
  have hgq : Nat.gcd t q = 1 := ScaleBal.gcd_down t k q (by rw [Nat.mul_comm]; exact hg)
  have hu1 : Nat.gcd ((1 * t) % q) q = 1 := unit_mul 1 t q hq (APPairIrrGen.gcd_one q) hgq
  rw [Nat.one_mul] at hu1
  have ⟨s, hs⟩ := div_mod q hq (t + 1) t (Nat.lt_succ_self t)
  generalize t % q = e at hs hu1
  -- ta = u + k j + (q k) p
  have ⟨p, hp0⟩ := div_mod (q * k) hM (t * a + 1) (t * a) (Nat.lt_succ_self _)
  have hrm : (t * a) % (q * k) < q * k := Nat.mod_lt _ hM
  generalize (t * a) % (q * k) = r at hp0 hrm
  have ⟨j, hj⟩ := div_mod k hk (r + 1) r (Nat.lt_succ_self _)
  have hu : r % k < k := Nat.mod_lt _ hk
  generalize r % k = u at hj hu
  -- the q orbit residues
  have orb : sumF (fun i => (t * (a + i * k)) % (q * k)) q = q * u + k * sumF (fun i => i) q := by
    have e1 : sumF (fun i => (t * (a + i * k)) % (q * k)) q = sumF (fun i => u + k * ((j + e * i) % q)) q :=
      sumF_ext _ _ q (fun i _ => by
        rw [show t * (a + i * k) = (u + k * (j + e * i)) + (p + s * i) * (q * k) by
          rw [show t * (a + i * k) = t * a + t * i * k by lib_nat, hp0, hj, hs]; lib_nat,
          add_mul_mod' _ _ hM, Nat.mul_comm q k, ← Nat.mul_comm q k, redq q k u hq hu])
    rw [e1, sum_lin, perm_sum q e j hq hu1]
  have hm' : ∃ m', q * k = m' + 1 := by
    cases hqk : q * k with
    | zero => rw [hqk] at hM; exact absurd hM (Nat.lt_irrefl 0)
    | succ m' => exact ⟨m', rfl⟩
  have ⟨m', hm'e⟩ := hm'
  have pm : (t * z) % (q * k) + (t * (q * a)) % (q * k) = q * k := by
    rw [hm'e] at hza hzm hg ⊢
    exact InductiveStep.pair_m m' t z (q * a) hza (not_dv m' t z hg hz0 hzm)
  have mq : (t * (q * a)) % (q * k) = q * u := by
    rw [show t * (q * a) = q * u + (j + q * p) * (q * k) by
      rw [show t * (q * a) = q * (t * a) by lib_nat, hp0, hj]; lib_nat, add_mul_mod' _ _ hM]
    exact mod_lt' _ _ (Nat.mul_lt_mul_of_pos_left hu hq)
  rw [mq] at pm
  show Nat.beq (tsum (q * k) t (gl (fun i => a + i * k) q ++ [z]) + tsum (q * k) t (gl (fun i => a + i * k) q ++ [z]))
    ((gl (fun i => a + i * k) q ++ [z]).length * (q * k)) = true
  rw [BalAppend.tsum_app, BalAppend.len_app, gl_len, tsum_gl, orb]
  show Nat.beq (q * u + k * sumF (fun i => i) q + ((t * z) % (q * k) + 0)
      + (q * u + k * sumF (fun i => i) q + ((t * z) % (q * k) + 0))) ((q + 1) * (q * k)) = true
  generalize (t * z) % (q * k) = w at pm ⊢
  have ti := tri_id q
  have key : q * u + k * sumF (fun i => i) q + (w + 0) + (q * u + k * sumF (fun i => i) q + (w + 0))
      = (q + 1) * (q * k) := by
    apply BalAppend.add_cancel (k * q)
    have l : k * q + (q * u + k * sumF (fun i => i) q + (w + 0) + (q * u + k * sumF (fun i => i) q + (w + 0)))
        = (w + q * u) + (w + q * u) + k * (sumF (fun i => i) q + sumF (fun i => i) q + q) := by lib_nat
    rw [l, pm, ti]; lib_nat
  rw [key]; exact beq_self _

end QFam

#print axioms QFam.tsum_gl
#print axioms QFam.tri_id
#print axioms QFam.len_gl
#print axioms QFam.qfam_bal
