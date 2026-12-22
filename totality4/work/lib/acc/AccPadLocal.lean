/-
  lib/acc/AccPadLocal.lean — T46 shared library, P vs NP cell 5' (round 49a): padding is local. The padded language
  padL L k N x = L(x_0 … x_{k−1}) ∧ x_k = … = x_{k+N−1} = false (the magnification by padding) is computed by an AND
  of N + 1 gates with one oracle per gate (AccLocGen): one gate reading the k real bits with oracle L, and one gate
  per padding bit. So its fan-in is k + 1 = polylog in the length when k = (log N)^{1/δ}, and padding gives no
  magnification outside the local-upper-bound shape (CHOPRS observation; contrast AccSig3OF.sig3_no_local_of).
    pad_local    evGs x (padGs L k N) = padL L k N x
    pad_fan      FanLe (k + 1) (padGs L k N)
    pad_len      (padGs L k N).length = N + 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLocGen

namespace LibAccPadLocal
open LibAccLocGen

def rngFrom : Nat → Nat → List Nat
  | _, 0 => []
  | a, k + 1 => a :: rngFrom (a + 1) k

theorem len_rngFrom : ∀ a k, (rngFrom a k).length = k
  | _, 0 => rfl
  | a, k + 1 => congrArg (· + 1) (len_rngFrom (a + 1) k)

def neg1 : List Bool → Bool
  | [] => true
  | c :: _ => !c

def zG : Nat → Nat → List Gate
  | _, 0 => []
  | a, N + 1 => ([a], neg1) :: zG (a + 1) N

def allZ (x : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | a, N + 1 => (!x a) && allZ x (a + 1) N

theorem ev_zG (x : Nat → Bool) : ∀ a N, evGs x (zG a N) = allZ x a N
  | _, 0 => rfl
  | a, N + 1 => by
    show ((!x a) && evGs x (zG (a + 1) N)) = ((!x a) && allZ x (a + 1) N)
    rw [ev_zG x (a + 1) N]

def padL (L : List Bool → Bool) (k N : Nat) (x : Nat → Bool) : Bool := L (vmap x (rngFrom 0 k)) && allZ x k N

def padGs (L : List Bool → Bool) (k N : Nat) : List Gate := (rngFrom 0 k, L) :: zG k N

/-- **Padding is local.** -/
theorem pad_local (L : List Bool → Bool) (k N : Nat) (x : Nat → Bool) : evGs x (padGs L k N) = padL L k N x := by
  show (L (vmap x (rngFrom 0 k)) && evGs x (zG k N)) = (L (vmap x (rngFrom 0 k)) && allZ x k N)
  rw [ev_zG]

theorem fan_zG (ℓ : Nat) (h : 1 ≤ ℓ) : ∀ a N, FanLe ℓ (zG a N)
  | _, 0 => trivial
  | a, N + 1 => ⟨h, fan_zG ℓ h (a + 1) N⟩

theorem pad_fan (L : List Bool → Bool) (k N : Nat) : FanLe (k + 1) (padGs L k N) :=
  ⟨by rw [len_rngFrom]; exact Nat.le_succ k, fan_zG (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) k N⟩

theorem len_zG : ∀ a N, (zG a N).length = N
  | _, 0 => rfl
  | a, N + 1 => congrArg (· + 1) (len_zG (a + 1) N)

theorem pad_len (L : List Bool → Bool) (k N : Nat) : (padGs L k N).length = N + 1 :=
  congrArg (· + 1) (len_zG k N)

end LibAccPadLocal

#print axioms LibAccPadLocal.len_rngFrom
#print axioms LibAccPadLocal.ev_zG
#print axioms LibAccPadLocal.pad_local
#print axioms LibAccPadLocal.fan_zG
#print axioms LibAccPadLocal.pad_fan
#print axioms LibAccPadLocal.len_zG
#print axioms LibAccPadLocal.pad_len
