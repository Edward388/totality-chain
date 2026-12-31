/-
  lib/acc/AccMixCluster.lean — T46 shared library, P vs NP cell 5' (round 791). **Clusters of gates: pair XOR from
  large XOR.** For a list of mixed-weight MOD_6 gates, each with its own type counts x on a pair and q blocks of six per
  type, the XOR of the coefficients on pair + blocks equals the XOR on the pair (xorBig_eq). So if the cluster's
  coefficients cancel on every pair + blocks set, they cancel on the pair (cluster_pair). Lean 4 core only, proofs by
  hand, no axioms.
-/
import lib.acc.AccMixBlock
namespace LibAccMixCluster
set_option autoImplicit false
open LibAccMixDiff (Per6)
open LibAccMixWin (Nof)
open LibAccMixWindow (kap)
open LibAccMixBlock (kap_six)

structure Gt where
  g : Nat → Bool
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat

def ok (c : Gt) : Prop :=
  Per6 c.g ∧ 2 ≤ Nof c.x0 c.x1 c.x2 c.x3 ∧ 2 ≤ Nof (c.x0 + 6 * c.q0) (c.x1 + 6 * c.q1) (c.x2 + 6 * c.q2) (c.x3 + 6 * c.q3)

def kSmall (c : Gt) : Bool := kap c.g c.x0 c.x1 c.x2 c.x3
def kBig (c : Gt) : Bool := kap c.g (c.x0 + 6 * c.q0) (c.x1 + 6 * c.q1) (c.x2 + 6 * c.q2) (c.x3 + 6 * c.q3)

def xorL (f : Gt → Bool) : List Gt → Bool
  | [] => false
  | c :: cs => xor (f c) (xorL f cs)

theorem kBig_eq (c : Gt) (h : ok c) : kBig c = kSmall c :=
  kap_six c.g h.1 c.x0 c.x1 c.x2 c.x3 c.q0 c.q1 c.q2 c.q3 h.2.1 h.2.2

/-- **The cluster XOR on pair + blocks equals the cluster XOR on the pair.** -/
theorem xorBig_eq : ∀ cs : List Gt, (∀ c, c ∈ cs → ok c) → xorL kBig cs = xorL kSmall cs
  | [], _ => rfl
  | c :: cs, h => by
    show xor (kBig c) (xorL kBig cs) = xor (kSmall c) (xorL kSmall cs)
    rw [kBig_eq c (h c (List.Mem.head cs)), xorBig_eq cs (fun d hd => h d (List.Mem.tail c hd))]

/-- **A cluster cancelling on pair + blocks cancels on the pair.** -/
theorem cluster_pair (cs : List Gt) (h : ∀ c, c ∈ cs → ok c) (hz : xorL kBig cs = false) : xorL kSmall cs = false := by
  rw [← xorBig_eq cs h]; exact hz

end LibAccMixCluster

#print axioms LibAccMixCluster.ok
#print axioms LibAccMixCluster.kSmall
#print axioms LibAccMixCluster.kBig
#print axioms LibAccMixCluster.xorL
#print axioms LibAccMixCluster.kBig_eq
#print axioms LibAccMixCluster.xorBig_eq
#print axioms LibAccMixCluster.cluster_pair
