/-
  lib/LiftZero.lean — T46 shared library (G1670, G1671): the local–global lifting principle for ℤ[ζ_ℓ]
  (ℓ = n + 2 prime, n ≥ 1): an element that reduces to 0 at every primitive ℓ-th root of unity of some residue field
  of every large odd characteristic is 0.

    zero_of_big   x ∈ pℤ for all odd primes p > B ⇒ x = 0
    lift_zero     X ∈ ℤ[ζ_ℓ]; for every odd prime p > B, p ≠ ℓ, some field of characteristic p with w of order ℓ has
                  red_{w^(j+1)}(X) = 0 for all j < ℓ − 1  ⇒  X = 0
    lift_eq       the same for X = Y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TrPos
import lib.TraceFF
import lib.IntZeroAllP

namespace LibLiftZero
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibTracePhi LibHeckeHom
  LibIntZeroAllP

/-- **x ∈ pℤ for every odd prime p > B ⇒ x = 0.** -/
theorem zero_of_big (x : Int) (B : Nat)
    (h : ∀ m, LibZp.Prime1 (LibEulerCrit.k m) → B < LibEulerCrit.k m + 1 →
      ∃ q : Int, x = LibInt.intR.mul q (Int.ofNat (LibEulerCrit.k m + 1))) : x = 0 := by
  obtain ⟨p, hp, hB⟩ := big_prime (x.natAbs + B + 2)
  have h2 : 2 < p := Nat.lt_of_le_of_lt (Nat.le_add_left 2 _) hB
  have hl : B < p := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left B x.natAbs) (Nat.le_add_right _ 2)) hB
  have hx : x.natAbs < p := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ B) (Nat.le_add_right _ 2)) hB
  obtain ⟨m, hm, hpm⟩ := odd_form p hp h2
  rw [hm] at hl hx
  obtain ⟨q, hq⟩ := h m hpm hl
  exact small_mul (LibEulerCrit.k m) x q hx hq

variable (n : Nat)

/-- **Local–global lifting in ℤ[ζ_ℓ].** -/
theorem lift_zero (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (X : TP Int n) (B : Nat)
    (h : ∀ m, LibZp.Prime1 (LibEulerCrit.k m) → B < LibEulerCrit.k m + 1 → LibEulerCrit.k m + 1 ≠ n + 2 →
      ∃ T : Type, ∃ G : LibKumTower.FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ w : T, pw G.K w (n + 2) = G.K.one ∧
        (∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one) ∧
        ∀ j, j < n + 1 → redP G.K n (pw G.K w (j + 1)) X = G.K.zero) : X = (phiR n).zero := by
  refine LibTrPos.tr_zero_imp n hn hl X (zero_of_big _ (B + (n + 2)) (fun m hp hB => ?_))
  have hB1 : B < LibEulerCrit.k m + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right B (n + 2)) hB
  have hne : LibEulerCrit.k m + 1 ≠ n + 2 := fun e => by
    rw [e] at hB; exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left (n + 2) B) hB)
  obtain ⟨T, G, hpG, w, hw, ho, hX⟩ := h m hp hB1 hne
  have hs := LibTraceFF.trace_sum_phi G.K G.nozd G.one_ne n hn w hw ho ((phiR n).mul X (sig n (n + 1) X))
  have h0 : sum (toSemi G.K) (fun j => redP G.K n (pw G.K w (j + 1)) ((phiR n).mul X (sig n (n + 1) X))) (rng (n + 1)) = G.K.zero := by
    refine (sum_ext_mem (toSemi G.K) _ (fun _ => G.K.zero) (rng (n + 1)) (fun j hj => ?_)).trans (sum_zero (toSemi G.K) _)
    have hw1 : pw G.K w (j + 1) ≠ G.K.one := ho (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ (LibBinom.mem_rng hj))
    have hwj : pw G.K (pw G.K w (j + 1)) (n + 2) = G.K.one := by
      rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hw]; exact LibFermat.pw_one G.K _
    rw [(redP_hom G.K G.nozd n _ hwj hw1).2.2.2, hX j (LibBinom.mem_rng hj)]
    generalize redP G.K n _ (sig n (n + 1) X) = u; lib_ring
  rw [h0] at hs
  obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd G.K G.p1 G.hp G.hch G.one_ne _ hs
  rw [hpG] at hc
  exact ⟨c, hc⟩

/-- **X = Y from equal reductions.** -/
theorem lift_eq (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (X Y : TP Int n) (B : Nat)
    (h : ∀ m, LibZp.Prime1 (LibEulerCrit.k m) → B < LibEulerCrit.k m + 1 → LibEulerCrit.k m + 1 ≠ n + 2 →
      ∃ T : Type, ∃ G : LibKumTower.FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ w : T, pw G.K w (n + 2) = G.K.one ∧
        (∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one) ∧
        ∀ j, j < n + 1 → redP G.K n (pw G.K w (j + 1)) X = redP G.K n (pw G.K w (j + 1)) Y) : X = Y := by
  have hz := lift_zero n hn hl ((phiR n).add X ((phiR n).neg Y)) B (fun m hp hB hne => by
    obtain ⟨T, G, hpG, w, hw, ho, hXY⟩ := h m hp hB hne
    refine ⟨T, G, hpG, w, hw, ho, fun j hj => ?_⟩
    have hw1 : pw G.K w (j + 1) ≠ G.K.one := ho (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
    have hwj : pw G.K (pw G.K w (j + 1)) (n + 2) = G.K.one := by
      rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hw]; exact LibFermat.pw_one G.K _
    have hh := redP_hom G.K G.nozd n _ hwj hw1
    rw [hh.2.2.1, LibFrobCyc.hom_neg (phiR n) G.K _ hh, hXY j hj]; lib_ring)
  have e : X = (phiR n).add ((phiR n).add X ((phiR n).neg Y)) Y := by lib_ring
  rw [e, hz]; lib_ring

end LibLiftZero

#print axioms LibLiftZero.zero_of_big
#print axioms LibLiftZero.lift_zero
#print axioms LibLiftZero.lift_eq
