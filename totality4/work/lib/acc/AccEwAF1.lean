/-
  lib/acc/AccEwAF1.lean — T46 shared library, P vs NP cell 4 (A3-EW), step A5d2 in the AF form of window 5
  (found/Pnp815): MOD 2 gates are exact parities, and the t-round OR failure count holds for masks longer than the
  fan-in (one shared mask length K for all gates of a circuit).
    ModP2, ModP2L         every MOD gate of the formula has m = 2 (Bool-free Prop by mutual recursion)
    valsL, xorV           child values and their parity
    cnt2, ev_mod2         cntM x 2 l = [parity], so evA x (.modG 2 l) = xorV (valsL x l)
    padF, dot_pad         padding a value vector with false keeps every mask parity
    fail_pad, or_fail_K   |y| ≤ K, some y_i true ⇒ 2^t · #{τ ∈ ({0,1}^K)^t : every round even on y} = (2^K)^t
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwOrT
import lib.acc.AccPnpBridge

namespace LibAccEwAF1
open Found.Pnp815 LibAccSmallBias LibAccFqRounds LibAccEwSplit LibAccEwHit LibAccEwParity LibAccEwOrT

mutual
def ModP2 : AF → Prop
  | .var _ => True
  | .neg f => ModP2 f
  | .andG l => ModP2L l
  | .orG l => ModP2L l
  | .modG m l => m = 2 ∧ ModP2L l
def ModP2L : AFL → Prop
  | .nil => True
  | .cons f l => ModP2 f ∧ ModP2L l
end

/-- the values of the children. -/
def valsL (x : Nat → Bool) : AFL → List Bool
  | .nil => []
  | .cons f l => evA x f :: valsL x l

/-- parity. -/
def xorV : List Bool → Bool
  | [] => false
  | b :: v => xor b (xorV v)

def bw : Bool → Nat
  | true => 1
  | false => 0

theorem cnt2 (x : Nat → Bool) : ∀ l : AFL, cntM x 2 l = bw (xorV (valsL x l))
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => wrapM 2 (cntM x 2 l + 1) | false => cntM x 2 l) = bw (xor (evA x f) (xorV (valsL x l)))
    rw [cnt2 x l]
    cases evA x f <;> cases xorV (valsL x l) <;> rfl

/-- **MOD 2 gates are parities.** -/
theorem ev_mod2 (x : Nat → Bool) (l : AFL) : evA x (.modG 2 l) = xorV (valsL x l) := by
  show (match cntM x 2 l with | 0 => false | _ + 1 => true) = xorV (valsL x l)
  rw [cnt2]
  cases xorV (valsL x l) <;> rfl

/-- pad with k falses. -/
def padF (y : List Bool) : Nat → List Bool
  | 0 => y
  | k + 1 => padF y k ++ [false]

theorem dot_nil_false : ∀ a : List Bool, dotB a [false] = false
  | [] => rfl
  | c :: a => by show xor (c && false) (dotB a []) = false; cases a <;> cases c <;> rfl

theorem dot_app_false : ∀ (a y : List Bool), dotB a (y ++ [false]) = dotB a y
  | [], _ => rfl
  | _ :: _, [] => dot_nil_false _
  | c :: a, b :: y => by
    show xor (c && b) (dotB a (y ++ [false])) = xor (c && b) (dotB a y)
    rw [dot_app_false a y]

theorem dot_pad (a y : List Bool) : ∀ k, dotB a (padF y k) = dotB a y
  | 0 => rfl
  | k + 1 => by show dotB a (padF y k ++ [false]) = _; rw [dot_app_false, dot_pad a y k]

theorem or_app_false : ∀ y : List Bool, orL (y ++ [false]) = orL y
  | [] => rfl
  | b :: y => by show (b || orL (y ++ [false])) = (b || orL y); rw [or_app_false y]

theorem or_pad (y : List Bool) : ∀ k, orL (padF y k) = orL y
  | 0 => rfl
  | k + 1 => by show orL (padF y k ++ [false]) = _; rw [or_app_false, or_pad y k]

theorem len_pad (y : List Bool) : ∀ k, (padF y k).length = y.length + k
  | 0 => rfl
  | k + 1 => by
    show (padF y k ++ [false]).length = y.length + k + 1
    rw [LibAccCodeCost.len_app, len_pad y k]; rfl

theorem fail_pad (y : List Bool) (k : Nat) : ∀ τ : List (List Bool), failR (padF y k) τ = failR y τ
  | [] => rfl
  | a :: τ => by
    show ((!dotB a (padF y k)) && failR (padF y k) τ) = ((!dotB a y) && failR y τ)
    rw [dot_pad, fail_pad y k τ]

/-- **t rounds with masks of any length K ≥ |y|.** -/
theorem or_fail_K (y : List Bool) (hy : orL y = true) (K t : Nat) (hK : y.length ≤ K) :
    2 ^ t * sumS (fun τ => LibAccMultilin.bv (failR y τ)) (tupL (cube K) t) = (2 ^ K) ^ t := by
  have ⟨k, hk⟩ := Nat.le.dest hK
  have h := or_fail (padF y k) (by rw [or_pad]; exact hy) t
  rw [len_pad, hk] at h
  rw [← h]
  exact congrArg (2 ^ t * ·) (sumS_congr (fun τ => by rw [fail_pad]) _)

end LibAccEwAF1

#print axioms LibAccEwAF1.cnt2
#print axioms LibAccEwAF1.ev_mod2
#print axioms LibAccEwAF1.dot_nil_false
#print axioms LibAccEwAF1.dot_app_false
#print axioms LibAccEwAF1.dot_pad
#print axioms LibAccEwAF1.or_app_false
#print axioms LibAccEwAF1.or_pad
#print axioms LibAccEwAF1.len_pad
#print axioms LibAccEwAF1.fail_pad
#print axioms LibAccEwAF1.or_fail_K
