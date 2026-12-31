/-
  lib/acc/AccGTModPa.lean — T46 shared library, P vs NP cell 5' (round 1662, MixLB route (g1), step 2): a MOD_{p^e}
  gate is an AND, over i < e, of MOD_p gates on the subset-AND sums of its wires. The gate modpaG reads
  c u + Σ_{j<S} w u j · F_j(x) modulo p^e (true at 0, like AccGTLayer.layF). Its wires are c u copies of a constant
  true wire (index S, ext) and w u j copies of each gate j < S (wiresN); cntW_wires counts them. modpa_and: with p = k + 1
  prime, modpaG = NOT (anyS e), where anyS e is the OR over i < e of MOD_p of the sum over the p^i-element sub-lists
  of the wires of the AND of their values (Lucas digits, AccLucasC.modB_pp_any, with AccGTSubs.subs_count).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTSubs
import lib.acc.AccLucasC
import lib.Mobius

namespace LibAccGTModPa
open LibMod LibBinom LibAccGTClust LibAccGTSubs LibAccFermatInd LibAccLucasB LibAccLucasC
open LibAccCoverB (sumN)

/-- gate j < S, and the constant true wire at index S. -/
def ext (S : Nat) (F : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) (j : Nat) : Bool :=
  cond (Nat.beq j S) true (F j x)

def rep (a : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => a :: rep a n

def appN : List Nat → List Nat → List Nat
  | [], l2 => l2
  | a :: l1, l2 => a :: appN l1 l2

/-- the wires of a gate: c copies of the constant wire S, and w j copies of gate j for j < n. -/
def wiresN (S c : Nat) (w : Nat → Nat) : Nat → List Nat
  | 0 => rep S c
  | n + 1 => appN (rep n (w n)) (wiresN S c w n)

/-- MOD_{p^e} gates (true when the weighted count is divisible by p^e). -/
def modpaG (k e S : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (F : Nat → (Nat → Bool) → Bool) (u : Nat)
    (x : Nat → Bool) : Bool :=
  Nat.beq (md (pp (k + 1) e) (c u + sumN (fun j => w u j * bv (F j x)) S)) 0

/-- OR over i < e of MOD_p (not divisible) on the p^i-subset sums. -/
def anyS (p : Nat) (ws : List Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | e + 1 => anyS p ws f e || modB p (sumP f (subs ws (pp p e)))

theorem cntW_app (f : Nat → Bool) : ∀ l1 l2 : List Nat, cntW f (appN l1 l2) = cntW f l1 + cntW f l2
  | [], l2 => (Nat.zero_add _).symm
  | a :: l1, l2 => by
    show bv (f a) + cntW f (appN l1 l2) = bv (f a) + cntW f l1 + cntW f l2
    rw [cntW_app f l1 l2, Nat.add_assoc]

theorem cntW_rep (f : Nat → Bool) (a : Nat) : ∀ n, cntW f (rep a n) = n * bv (f a)
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
    show bv (f a) + cntW f (rep a n) = (n + 1) * bv (f a)
    rw [cntW_rep f a n, Nat.succ_mul, Nat.add_comm]

theorem cntW_wires (S c : Nat) (w : Nat → Nat) (F : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) :
    ∀ n, n ≤ S → cntW (ext S F x) (wiresN S c w n) = c + sumN (fun j => w j * bv (F j x)) n
  | 0, _ => by
    show cntW (ext S F x) (rep S c) = c + 0
    rw [cntW_rep]
    show c * bv (cond (Nat.beq S S) true (F S x)) = c + 0
    rw [beq_self]
    exact Nat.mul_one c
  | n + 1, h => by
    show cntW (ext S F x) (appN (rep n (w n)) (wiresN S c w n)) = c + (sumN (fun j => w j * bv (F j x)) n + w n * bv (F n x))
    rw [cntW_app, cntW_rep, cntW_wires S c w F x n (Nat.le_of_succ_le h)]
    have e : ext S F x n = F n x := by
      show cond (Nat.beq n S) true (F n x) = F n x
      rw [LibMobius.beq_ne (Nat.ne_of_lt h)]
      rfl
    rw [e]
    generalize w n * bv (F n x) = A
    generalize sumN (fun j => w j * bv (F j x)) n = B
    rw [Nat.add_comm A (c + B), Nat.add_assoc]

theorem anyC_anyS (p : Nat) (f : Nat → Bool) (ws : List Nat) : ∀ e, anyC p e (cntW f ws) = anyS p ws f e
  | 0 => rfl
  | e + 1 => by
    show (anyC p e (cntW f ws) || modB p (C (cntW f ws) (pp p e))) = (anyS p ws f e || modB p (sumP f (subs ws (pp p e))))
    rw [anyC_anyS p f ws e, subs_count]

theorem modB_beq (m c : Nat) : modB m c = !(Nat.beq (md m c) 0) := by
  unfold modB
  cases md m c with
  | zero => rfl
  | succ _ => rfl

theorem not_not' : ∀ b : Bool, (!!b) = b
  | true => rfl
  | false => rfl

/-- **a MOD_{p^e} gate is NOT (OR over i < e of MOD_p on the p^i-subset AND sums).** -/
theorem modpa_and {k : Nat} (hp : LibZp.Prime1 k) (e S : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (F : Nat → (Nat → Bool) → Bool) (u : Nat)
    (x : Nat → Bool) : modpaG k e S c w F u x = !(anyS (k + 1) (wiresN S (c u) (w u) S) (ext S F x) e) := by
  show Nat.beq (md (pp (k + 1) e) (c u + sumN (fun j => w u j * bv (F j x)) S)) 0 = _
  rw [← cntW_wires S (c u) (w u) F x S (Nat.le_refl S), ← anyC_anyS, ← modB_pp_any hp, modB_beq, not_not']

end LibAccGTModPa

#print axioms LibAccGTModPa.cntW_app
#print axioms LibAccGTModPa.cntW_rep
#print axioms LibAccGTModPa.cntW_wires
#print axioms LibAccGTModPa.anyC_anyS
#print axioms LibAccGTModPa.modB_beq
#print axioms LibAccGTModPa.not_not'
#print axioms LibAccGTModPa.modpa_and
