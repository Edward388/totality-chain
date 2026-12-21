/-
  lib/acc/AccGatePoly.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): a MOD p gate whose
  inputs are AND gates (bit masks) as one bit-mask polynomial whose value at every input is the gate's 0/1 value
  modulo p^(2^j): the count polynomial, raised to p − 1, then amplified j times.
    onesM ms         Σ_(M ∈ ms) M  (coefficients 1)
    cntN n x ms      the number of AND gates true at x (natural number)
    evalM_onesM      eval (onesM ms) at x = cntN n x ms
    powM n P d       P^d (powM 0 = the constant 1, mask 0)
    evalM_powM       eval (P^d) = (eval P)^d
    gateP n ms k j   ampMN j (onesM ms ^ k)
    gateP_spec       p = k + 1 prime  ⇒  ∃ t, eval (gateP) at x = [p ∤ cntN] + t · p^(2^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPolyAmp
import lib.acc.AccAmpMod

namespace LibAccGatePoly
open LibMod LibInt LibAccMultilin LibAccModAmp LibAccFermatInd LibAccPolyAmp LibAccAmpMod

def onesM : List Nat → PolM
  | [] => []
  | M :: ms => (M, 1) :: onesM ms

def cntN (n x : Nat) : List Nat → Nat
  | [] => 0
  | M :: ms => bv (subB n M x) + cntN n x ms

theorem ind_bv (b : Bool) : ind b = Int.ofNat (bv b) := by cases b <;> rfl

theorem evalM_onesM (n x : Nat) : ∀ ms, evalM n x (onesM ms) = Int.ofNat (cntN n x ms)
  | [] => rfl
  | M :: ms => by
    show 1 * ind (subB n M x) + evalM n x (onesM ms) = Int.ofNat (bv (subB n M x) + cntN n x ms)
    rw [evalM_onesM n x ms, ind_bv]
    show _ = Int.ofNat (bv (subB n M x)) + Int.ofNat (cntN n x ms)
    generalize Int.ofNat (bv (subB n M x)) = a; generalize Int.ofNat (cntN n x ms) = b; lib_int

theorem b0_zero : b0 0 = false := by
  unfold b0; rw [(md_unique (n := 2) (a := 0) (q := 0) (r := 0) (Nat.succ_pos 1) (rfl : 0 = 2 * 0 + 0)).1]

theorem hf_zero : hf 0 = 0 := (md_unique (n := 2) (a := 0) (q := 0) (r := 0) (Nat.succ_pos 1) (rfl : 0 = 2 * 0 + 0)).2

theorem subB_zero : ∀ n x, subB n 0 x = true
  | 0, _ => rfl
  | n + 1, x => by
    show ((!(b0 0) || b0 x) && subB n (hf 0) (hf x)) = true
    rw [b0_zero, hf_zero, subB_zero n (hf x)]; rfl

/-- integer power (own recursion). -/
def pwI (a : Int) : Nat → Int
  | 0 => 1
  | d + 1 => pwI a d * a

def powM (n : Nat) (P : PolM) : Nat → PolM
  | 0 => [(0, 1)]
  | d + 1 => mulM n (powM n P d) P

theorem evalM_powM (n x : Nat) (P : PolM) : ∀ d, evalM n x (powM n P d) = pwI (evalM n x P) d
  | 0 => by show 1 * ind (subB n 0 x) + 0 = 1; rw [subB_zero]; rfl
  | d + 1 => by
    show evalM n x (mulM n (powM n P d) P) = pwI (evalM n x P) d * evalM n x P
    rw [evalM_mulM, evalM_powM n x P d]

theorem ofNat_pow (c : Nat) : ∀ k, Int.ofNat (c ^ k) = pwI (Int.ofNat c) k
  | 0 => rfl
  | k + 1 => by
    show Int.ofNat (c ^ k * c) = pwI (Int.ofNat c) k * Int.ofNat c
    rw [← ofNat_pow c k]; rfl

/-- the polynomial of a MOD p gate (p = k + 1) on AND gates ms, amplified j times. -/
def gateP (n : Nat) (ms : List Nat) (k j : Nat) : PolM := ampMN n j (powM n (onesM ms) k)

/-- **The gate polynomial is the gate's 0/1 value modulo p^(2^j).** -/
theorem gateP_spec {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (n : Nat) (ms : List Nat) (j x : Nat) :
    ∃ t : Int, evalM n x (gateP n ms k j) = Int.ofNat (bI (modB (k + 1) (cntN n x ms))) + t * sqN (Int.ofNat (k + 1)) j := by
  unfold gateP
  rw [evalM_ampMN, evalM_powM, evalM_onesM, ← ofNat_pow]
  exact amp_mod_gate hk hq (cntN n x ms) j

end LibAccGatePoly

#print axioms LibAccGatePoly.onesM
#print axioms LibAccGatePoly.cntN
#print axioms LibAccGatePoly.ind_bv
#print axioms LibAccGatePoly.evalM_onesM
#print axioms LibAccGatePoly.b0_zero
#print axioms LibAccGatePoly.hf_zero
#print axioms LibAccGatePoly.subB_zero
#print axioms LibAccGatePoly.pwI
#print axioms LibAccGatePoly.powM
#print axioms LibAccGatePoly.evalM_powM
#print axioms LibAccGatePoly.ofNat_pow
#print axioms LibAccGatePoly.gateP
#print axioms LibAccGatePoly.gateP_spec
