import lib.acc.AccInvPrime
import lib.acc.AccDep3Sub
/-
  lib/acc/AccDep3ZsSub.lean — T46 shared library, P vs NP cell 5' (round 405, wall W60/depth 3: zero-sum bound on a
  restriction). Fixing the inputs outside X to 0 (emb) turns a depth-3 MOD_6 circuit computing MOD_q on n bits into
  one on |X| bits (AccDep3Sub.sub_circ) whose bad bottom gates are those with two nonzero X-positions (BdX); with
  q prime > 10(s_X + 1), s_X = cntS (BdX X n ab) R, the zero-sum bound of AccInvPrime applies on |X| bits
  (dep3_zs_sub): some K has |X| div L ≤ (L+1)(K+1) q and 2KJ ≤ 8(12+2(q-1)) W_m + K when 8(12+2(q-1)) 2^J ≤ K.
    bad_two, s_le_wires, dep3_zs_sub, dep3_zs_wires
  dep3_zs_wires: since a bad gate has two wires into X, 2 s_X is at most the number W_X of bottom wires into X, so
  5 W_X + 10 < q suffices.
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3ZsSub
open LibMod (md dv)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)
open LibAccDep3Sub (abX BdX sub_circ sub_good)
open LibAccScaleSum (bad)
open LibAccDep2Wire (Ns)

theorem bad_two (N X : Nat → Bool) (n : Nat) : cond (bad N X n) 2 0 ≤ cX (fun j => N j && X j) n := by
  show cond (Nat.ble 2 (cX (fun j => N j && X j) n)) 2 0 ≤ _
  cases h : Nat.ble 2 (cX (fun j => N j && X j) n) with
  | false => exact Nat.zero_le _
  | true => exact Nat.le_of_ble_eq_true h

/-- **Bad gates are paid by wires:** 2 s_X ≤ W_X. -/
theorem s_le_wires (X : Nat → Bool) (n : Nat) (ab : Nat → Nat → Nat) : ∀ R,
    2 * cntS (BdX X n ab) R ≤ gsum (fun t => cX (fun j => Ns ab t j && X j) n) R
  | 0 => Nat.le_refl 0
  | R + 1 => by
    show 2 * (cntS (BdX X n ab) R + cond (BdX X n ab R) 1 0)
      ≤ gsum (fun t => cX (fun j => Ns ab t j && X j) n) R + cX (fun j => Ns ab R j && X j) n
    have hb := bad_two (fun j => Ns ab R j) X n
    have ih := s_le_wires X n ab R
    have e : 2 * (cntS (BdX X n ab) R + cond (BdX X n ab R) 1 0) = 2 * cntS (BdX X n ab) R + cond (BdX X n ab R) 2 0 := by
      cases BdX X n ab R with
      | false => rfl
      | true => rfl
    rw [e]
    exact Nat.add_le_add ih hb

/-- **Zero-sum depth-3 bound on the restriction to X.** -/
theorem dep3_zs_sub (Q' : Nat) (hp : LibZp.Prime1 (Q' + 1)) (n R r : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (X : Nat → Bool) (hX : 0 < cntS X n) (hL : 10 * (cntS (BdX X n ab) R + 1) < Q' + 2)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q' + 2) (sw (fun _ => 1) x n)) 0) :
    ∃ K, dv (10 * (cntS (BdX X n ab) R + 1)) (cntS X n) ≤ (10 * (cntS (BdX X n ab) R + 1) + 1) * ((K + 1) * (Q' + 2)) ∧
      ∀ J, 8 * (12 + 2 * (Q' + 1)) * 2 ^ J ≤ K →
        2 * K * J ≤ 8 * (12 + 2 * (Q' + 1)) * gsum (fun i => cX (Nm (wm i)) R) r + K :=
  LibAccInvPrime.dep3_zs_prime Q' hp (cntS X n) R r (abX X n ab) hb wm hm T (BdX X n ab) hX hL
    (fun t hB _ => sub_good X n ab t hB) (sub_circ (Q' + 1) n R r ab hb wm hm T X hc)

/-- **Zero-sum depth-3 bound when few bottom wires enter X.** -/
theorem dep3_zs_wires (Q' : Nat) (hp : LibZp.Prime1 (Q' + 1)) (n R r : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (X : Nat → Bool) (hX : 0 < cntS X n)
    (hW : 5 * gsum (fun t => cX (fun j => Ns ab t j && X j) n) R + 10 < Q' + 2)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q' + 2) (sw (fun _ => 1) x n)) 0) :
    ∃ K, dv (10 * (cntS (BdX X n ab) R + 1)) (cntS X n) ≤ (10 * (cntS (BdX X n ab) R + 1) + 1) * ((K + 1) * (Q' + 2)) ∧
      ∀ J, 8 * (12 + 2 * (Q' + 1)) * 2 ^ J ≤ K →
        2 * K * J ≤ 8 * (12 + 2 * (Q' + 1)) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  apply dep3_zs_sub Q' hp n R r ab hb wm hm T X hX _ hc
  have h2 := Nat.mul_le_mul_left 5 (s_le_wires X n ab R)
  have e : 10 * (cntS (BdX X n ab) R + 1) = 5 * (2 * cntS (BdX X n ab) R) + 10 := by
    generalize cntS (BdX X n ab) R = s
    lib_nat
  rw [e]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h2 10) hW

end LibAccDep3ZsSub

#print axioms LibAccDep3ZsSub.bad_two
#print axioms LibAccDep3ZsSub.s_le_wires
#print axioms LibAccDep3ZsSub.dep3_zs_sub
#print axioms LibAccDep3ZsSub.dep3_zs_wires
