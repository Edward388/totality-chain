/-
  lib/acc/AccF3Bad.lean — T46 shared library, P vs NP cell 5' (round 232, route (ii): Razborov–Smolensky over F_3):
  the bad seeds of one OR gate. The F_3 OR approximation orR3 (lib/acc/AccF3Gate) fails on v exactly when every round
  of the seed gives a·v ≡ 0 (mod 3), which is AccRSRounds.allZ 3 (allZ_or); padding v with false entries changes no
  round (dot3_pad). Hence, for v with some true entry and |v| ≤ K, over the explicit seed list AccListed.tupL 3 K t
  of t-tuples of vectors in [0,3)^K,
      3^t · #{τ : orR3 τ v = false} = 3^(K·t)          (or_bad3)
  i.e. a 3^(−t) fraction of the seeds is bad (AccRSRounds.rounds_fail with p = 3).
    dot3_dotB, ib_not_or, allZ_or, dot3_nil, dot3_app, padR, len_padR, orR3_pad, any_orL, any_pad, or_bad3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Gate
import lib.acc.AccListed

namespace LibAccF3Bad
open LibMod LibAccModOrQ LibAccResid3 LibAccF3Deg LibAccF3Gate LibAccRSCount LibAccRSRounds LibAccListed

theorem dot3_dotB : ∀ (a : List Nat) (v : List Bool), dot3 a v = ((dotB v a : Nat) : Int)
  | [], [] => rfl
  | [], b :: v => by
    show (0 : Int) = ((cond b 0 0 + dotB v [] : Nat) : Int)
    have e := dot3_dotB [] v
    have e2 : dotB v [] = 0 := by
      have : ((dotB v [] : Nat) : Int) = 0 := e.symm
      exact Int.ofNat.inj this
    rw [e2]; cases b <;> rfl
  | _ :: _, [] => rfl
  | a :: as, b :: v => by
    show Int.ofNat a * i3 b + dot3 as v = ((cond b a 0 + dotB v as : Nat) : Int)
    rw [dot3_dotB as v, Int.natCast_add]
    cases b
    · show Int.ofNat a * 0 + ((dotB v as : Nat) : Int) = ((0 : Nat) : Int) + ((dotB v as : Nat) : Int)
      generalize ((dotB v as : Nat) : Int) = u; show Int.ofNat a * 0 + u = 0 + u; generalize Int.ofNat a = w; lib_int
    · show Int.ofNat a * 1 + ((dotB v as : Nat) : Int) = ((a : Nat) : Int) + ((dotB v as : Nat) : Int)
      generalize ((dotB v as : Nat) : Int) = u; show Int.ofNat a * 1 + u = Int.ofNat a + u; generalize Int.ofNat a = w; lib_int

theorem ib_not_or (b c : Bool) : ib (!(b || c)) = ib (!b) * ib (!c) := by
  cases b <;> cases c <;> rfl

/-- **orR3 fails exactly when every round is zero modulo 3.** -/
theorem allZ_or (v : List Bool) : ∀ τ : List (List Nat), allZ 3 v τ = ib (!(orR3 τ v))
  | [] => rfl
  | a :: τ => by
    show ib (Nat.beq (md 3 (0 + dotB v a)) 0) * allZ 3 v τ = ib (!(nz3 (dot3 a v) || orR3 τ v))
    rw [ib_not_or, allZ_or v τ, dot3_dotB, Nat.zero_add]
    show ib (Nat.beq (md 3 (dotB v a)) 0) * _ = ib (!(!(Nat.beq (md 3 (dotB v a)) 0))) * _
    rw [Bool.not_not]

theorem dot3_nil : ∀ a : List Nat, dot3 a [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem dot3_app : ∀ (a : List Nat) (v : List Bool), dot3 a (v ++ [false]) = dot3 a v
  | [], _ => rfl
  | a :: as, [] => by
    show Int.ofNat a * 0 + dot3 as [] = 0
    rw [dot3_nil as]; generalize Int.ofNat a = w; lib_int
  | a :: as, b :: v => by
    show Int.ofNat a * i3 b + dot3 as (v ++ [false]) = Int.ofNat a * i3 b + dot3 as v
    rw [dot3_app as v]

def padR (v : List Bool) : Nat → List Bool
  | 0 => v
  | k + 1 => padR (v ++ [false]) k

theorem lenB : ∀ (u w : List Bool), (u ++ w).length = u.length + w.length
  | [], w => (Nat.zero_add _).symm
  | _ :: u, w => by
    show (u ++ w).length + 1 = u.length + 1 + w.length
    rw [lenB u w, Nat.succ_add]

theorem len_padR : ∀ (k : Nat) (v : List Bool), (padR v k).length = v.length + k
  | 0, _ => rfl
  | k + 1, v => by
    show (padR (v ++ [false]) k).length = v.length + (k + 1)
    rw [len_padR k (v ++ [false]), lenB]
    show v.length + 1 + k = v.length + (k + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 k]

theorem orR3_app (v : List Bool) : ∀ τ : List (List Nat), orR3 τ (v ++ [false]) = orR3 τ v
  | [] => rfl
  | a :: τ => by
    show (nz3 (dot3 a (v ++ [false])) || orR3 τ (v ++ [false])) = (nz3 (dot3 a v) || orR3 τ v)
    rw [dot3_app, orR3_app v τ]

theorem orR3_pad (τ : List (List Nat)) : ∀ (k : Nat) (v : List Bool), orR3 τ (padR v k) = orR3 τ v
  | 0, _ => rfl
  | k + 1, v => (orR3_pad τ k (v ++ [false])).trans (orR3_app v τ)

theorem any_orL : ∀ v : List Bool, anyT v = LibAccEwParity.orL v
  | [] => rfl
  | b :: v => by
    show (b || anyT v) = (b || LibAccEwParity.orL v)
    rw [any_orL v]

theorem orL_app : ∀ v : List Bool, LibAccEwParity.orL (v ++ [false]) = LibAccEwParity.orL v
  | [] => rfl
  | b :: v => by
    show (b || LibAccEwParity.orL (v ++ [false])) = (b || LibAccEwParity.orL v)
    rw [orL_app v]

theorem any_pad : ∀ (k : Nat) (v : List Bool), anyT (padR v k) = LibAccEwParity.orL v
  | 0, v => any_orL v
  | k + 1, v => (any_pad k (v ++ [false])).trans (orL_app v)

/-- **Bad seeds of one OR gate over F_3.** -/
theorem or_bad3 (v : List Bool) (hv : LibAccEwParity.orL v = true) (K t : Nat) (hK : v.length ≤ K) :
    3 ^ t * sumL (fun τ => ib (!(orR3 τ v))) (tupL 3 K t) = 3 ^ (K * t) := by
  obtain ⟨k, hk⟩ := Nat.le.dest hK
  have hl : (padR v k).length = K := (len_padR k v).trans hk
  have e1 : sumL (fun τ => ib (!(orR3 τ v))) (tupL 3 K t) = sumL (allZ 3 (padR v k)) (tupL 3 K t) :=
    sumL_congr _ _ (fun τ => by rw [allZ_or, orR3_pad]) _
  rw [e1, ← listed_cntT 3 K t (allZ 3 (padR v k)), ← hl]
  exact rounds_fail (Nat.zero_lt_succ 2) (padR v k) ((any_pad k v).trans hv) t

end LibAccF3Bad

#print axioms LibAccF3Bad.dot3_dotB
#print axioms LibAccF3Bad.ib_not_or
#print axioms LibAccF3Bad.allZ_or
#print axioms LibAccF3Bad.dot3_nil
#print axioms LibAccF3Bad.dot3_app
#print axioms LibAccF3Bad.lenB
#print axioms LibAccF3Bad.len_padR
#print axioms LibAccF3Bad.orR3_app
#print axioms LibAccF3Bad.orR3_pad
#print axioms LibAccF3Bad.any_orL
#print axioms LibAccF3Bad.orL_app
#print axioms LibAccF3Bad.any_pad
#print axioms LibAccF3Bad.or_bad3
