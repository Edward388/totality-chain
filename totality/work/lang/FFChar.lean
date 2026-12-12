/-
  lang/FFChar — T49 (residue fields of degree f > 1): **the characteristic of a finite field of the interface**.
  Translation x ↦ x + 1 permutes the element list, so |F|·1 = 0; if |F| = q^(N+1) then (q·1)^(N+1) = 0 and, without
  zero divisors, q·1 = 0. This is the hypothesis p·1 = 0 of lang/FpEmb for the fields 𝔽_(q^(2^k)) of lang/FieldTower.
    len_count     Σ_(x∈l) 1 = |l| in ℤ
    sum_one       Σ_(x∈l) 1 = |l|·1 in any ring
    nsm_pow_any   (a^e)·1 = (a·1)^e
    pw_zero_eq    x^(N+1) = 0 ⇒ x = 0          (no zero divisors)
    char_card     |F|·1 = 0
    char_q        |F| = q^(N+1) ⇒ q·1 = 0
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.FinPowerSum
import lib.RingTac

namespace FFChar

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius FinField

theorem len_count {A : Type} : ∀ l : List A, sumK LibInt.intR (fun _ => (1 : Int)) l = Int.ofNat l.length
  | [] => rfl
  | _ :: as => by
    show LibInt.intR.add 1 (sumK LibInt.intR (fun _ => (1 : Int)) as) = Int.ofNat (as.length + 1)
    rw [len_count as]
    exact LibInt.intR.add_comm _ _

theorem sum_one {R : Type} (K : CRing R) {A : Type} : ∀ l : List A, sumK K (fun _ => K.one) l = nsm K l.length K.one
  | [] => rfl
  | _ :: as => by
    show K.add K.one (sumK K (fun _ => K.one) as) = K.add (nsm K as.length K.one) K.one
    rw [sum_one K as]
    exact K.add_comm _ _

theorem nsm_pow_any {R : Type} (K : CRing R) (a : Nat) : ∀ e, nsm K (a ^ e) K.one = pw K (nsm K a K.one) e
  | 0 => by
    show nsm K 1 K.one = K.one
    exact nsm_one K K.one
  | e + 1 => by
    show nsm K (a ^ e * a) K.one = K.mul (pw K (nsm K a K.one) e) (nsm K a K.one)
    rw [nsm_mul_nat K (a ^ e) K.one a, nsm_eq_mul K a (nsm K (a ^ e) K.one), nsm_pow_any K a e]
    exact K.mul_comm _ _

theorem pw_zero_eq {R : Type} (K : CRing R) (hK : NoZD K) (x : R) : ∀ N, pw K x (N + 1) = K.zero → x = K.zero
  | 0, h => by
    have e : pw K x 1 = K.mul K.one x := rfl
    rw [e, K.one_mul] at h
    exact h
  | N + 1, h => by
    cases hK (pw K x (N + 1)) x h with
    | inl h1 => exact pw_zero_eq K hK x N h1
    | inr h2 => exact h2

variable {R : Type} [DecidableEq R] (F : FF R)

/-- **|F|·1 = 0**. -/
theorem char_card : nsm F.K (2 * F.h + 1) F.K.one = F.K.zero := by
  have hlen : F.els.length = 2 * F.h + 1 := Int.ofNat.inj ((len_count F.els).symm.trans F.card)
  have hr := reindex F.K F.els (FinPowerSum.compK F) (fun x => F.K.add x F.K.one) (fun y => F.K.add y (F.K.neg F.K.one))
    (fun x => by
      show F.K.add (F.K.add x F.K.one) (F.K.neg F.K.one) = x
      lib_ring) (fun y => by
      show F.K.add (F.K.add y (F.K.neg F.K.one)) F.K.one = y
      lib_ring) (fun x => x)
  have hs : sumK F.K (fun x => F.K.add x F.K.one) F.els = F.K.add (sumK F.K (fun x => x) F.els) (sumK F.K (fun _ => F.K.one) F.els) :=
    sumK_add F.K (fun x => x) (fun _ => F.K.one) F.els
  rw [sum_one F.K F.els, hlen] at hs
  have h2 : F.K.add (sumK F.K (fun x => x) F.els) (nsm F.K (2 * F.h + 1) F.K.one) = sumK F.K (fun x => x) F.els :=
    hs.symm.trans hr
  generalize sumK F.K (fun x => x) F.els = S at h2
  generalize nsm F.K (2 * F.h + 1) F.K.one = c at h2 ⊢
  calc c = F.K.add (F.K.add S c) (F.K.neg S) := by lib_ring
    _ = F.K.add S (F.K.neg S) := by rw [h2]
    _ = F.K.zero := F.K.add_neg _

/-- **|F| = q^(N+1) ⇒ q·1 = 0**. -/
theorem char_q (q N : Nat) (hq : 2 * F.h + 1 = q ^ (N + 1)) : nsm F.K q F.K.one = F.K.zero := by
  have h := char_card F
  rw [hq, nsm_pow_any F.K q (N + 1)] at h
  exact pw_zero_eq F.K F.nozd _ N h

end FFChar

#print axioms FFChar.len_count
#print axioms FFChar.sum_one
#print axioms FFChar.nsm_pow_any
#print axioms FFChar.pw_zero_eq
#print axioms FFChar.char_card
#print axioms FFChar.char_q
