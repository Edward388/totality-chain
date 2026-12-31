/-
  lib/acc/AccFpOr.lean — T46 shared library, P vs NP cell 5' (round 251, route (ii) for a general prime p): the
  Razborov–Smolensky OR approximation modulo any p. orRp p τ v is true when some round a ∈ τ has a·v ≢ 0 (mod p); it
  fails exactly when every round is zero (allZ_orp), so for v with a true entry and |v| ≤ K, over the seed list
  AccListed.tupL p K t,  p^t · #{τ : orRp p τ v = false} = p^(K·t)  (or_badp; AccRSRounds.rounds_fail). For a prime
  p = k + 1 its algebraic form is the product Π_{a∈τ} (1 + k·(a·v)^k), which is ≡ [orRp = false] (mod p)
  (prod_ind, via Fermat AccFpGate.ind_p): 1 − y ≡ 1 + k·y and y = (a·v)^(p−1) is the indicator of a·v ≢ 0.
    orRp, allZ_orp, dotB_app, orRp_app, orRp_pad, or_badp, prodP, prod_ind
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpGate
import lib.acc.AccF3Bad

namespace LibAccFpOr
open LibMod LibAccRSCount LibAccRSRounds LibAccListed LibAccF3Bad LibAccMod9 LibAccFpGate

def orRp (p : Nat) : List (List Nat) → List Bool → Bool
  | [], _ => false
  | a :: τ, v => nzN (md p (dotB v a)) || orRp p τ v

/-- **orRp fails exactly when every round is zero modulo p.** -/
theorem allZ_orp (p : Nat) (v : List Bool) : ∀ τ : List (List Nat), allZ p v τ = ib (!(orRp p τ v))
  | [] => rfl
  | a :: τ => by
    show ib (Nat.beq (md p (0 + dotB v a)) 0) * allZ p v τ = ib (!(nzN (md p (dotB v a)) || orRp p τ v))
    rw [ib_not_or, allZ_orp p v τ, Nat.zero_add]
    generalize md p (dotB v a) = r
    cases r <;> rfl

theorem dotB_app : ∀ (v : List Bool) (a : List Nat), dotB (v ++ [false]) a = dotB v a
  | [], _ => rfl
  | b :: v, a => by
    show cond b (hd a) 0 + dotB (v ++ [false]) (tl a) = cond b (hd a) 0 + dotB v (tl a)
    rw [dotB_app v (tl a)]

theorem orRp_app (p : Nat) (v : List Bool) : ∀ τ : List (List Nat), orRp p τ (v ++ [false]) = orRp p τ v
  | [] => rfl
  | a :: τ => by
    show (nzN (md p (dotB (v ++ [false]) a)) || orRp p τ (v ++ [false])) = (nzN (md p (dotB v a)) || orRp p τ v)
    rw [dotB_app, orRp_app p v τ]

theorem orRp_pad (p : Nat) (τ : List (List Nat)) : ∀ (k : Nat) (v : List Bool), orRp p τ (padR v k) = orRp p τ v
  | 0, _ => rfl
  | k + 1, v => (orRp_pad p τ k (v ++ [false])).trans (orRp_app p v τ)

/-- **Bad seeds of one OR gate modulo p.** -/
theorem or_badp (p : Nat) (hp : 0 < p) (v : List Bool) (hv : LibAccEwParity.orL v = true) (K t : Nat) (hK : v.length ≤ K) :
    p ^ t * sumL (fun τ => ib (!(orRp p τ v))) (tupL p K t) = p ^ (K * t) := by
  obtain ⟨k, hk⟩ := Nat.le.dest hK
  have hl : (padR v k).length = K := (len_padR k v).trans hk
  have e1 : sumL (fun τ => ib (!(orRp p τ v))) (tupL p K t) = sumL (allZ p (padR v k)) (tupL p K t) :=
    sumL_congr _ _ (fun τ => by rw [allZ_orp, orRp_pad]) _
  rw [e1, ← listed_cntT p K t (allZ p (padR v k)), ← hl]
  exact rounds_fail hp (padR v k) ((any_pad k v).trans hv) t

/-- the algebraic form Π (1 + k·(a·v)^k). -/
def prodP (k : Nat) : List (List Nat) → List Bool → Nat
  | [], _ => 1
  | a :: τ, v => (1 + k * dotB v a ^ k) * prodP k τ v

/-- **The product is ≡ [orRp = false] (mod p) for p = k + 1 prime.** -/
theorem prod_ind (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (v : List Bool) :
    ∀ τ : List (List Nat), md (k + 1) (prodP k τ v) = ib (!(orRp (k + 1) τ v))
  | [] => (md_unique (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hk)) (show 1 = (k + 1) * 0 + 1 by lib_nat)).1
  | a :: τ => by
    have hp : 0 < k + 1 := Nat.succ_pos k
    show md (k + 1) ((1 + k * dotB v a ^ k) * prodP k τ v) = ib (!(nzN (md (k + 1) (dotB v a)) || orRp (k + 1) τ v))
    have ih := prod_ind k hk hq v τ
    have hA : md (k + 1) (1 + k * dotB v a ^ k) = md (k + 1) (1 + k * b2n (nzN (md (k + 1) (dotB v a)))) := by
      have e1 := (md_add_r hp 1 (k * dotB v a ^ k)).symm
      have e2 := (md_mul_r hp k (dotB v a ^ k)).symm
      rw [e1, e2, ind_p k hk hq, md_add_r hp]
    rw [md_mul hp, hA, ih]
    cases nzN (md (k + 1) (dotB v a)) with
    | false =>
      show md (k + 1) (md (k + 1) (1 + k * 0) * ib (!orRp (k + 1) τ v)) = ib (!orRp (k + 1) τ v)
      have e1 : md (k + 1) (1 + k * 0) = 1 :=
        (md_unique (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hk)) (show 1 + k * 0 = (k + 1) * 0 + 1 by lib_nat)).1
      rw [e1, Nat.one_mul]
      cases orRp (k + 1) τ v with
      | false => exact (md_unique (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hk)) (show 1 = (k + 1) * 0 + 1 by lib_nat)).1
      | true => exact (md_unique hp (show 0 = (k + 1) * 0 + 0 by lib_nat)).1
    | true =>
      show md (k + 1) (md (k + 1) (1 + k * 1) * ib (!orRp (k + 1) τ v)) = 0
      have e1 : md (k + 1) (1 + k * 1) = 0 := (md_unique hp (show 1 + k * 1 = (k + 1) * 1 + 0 by lib_nat)).1
      rw [e1, Nat.zero_mul]
      exact (md_unique hp (show 0 = (k + 1) * 0 + 0 by lib_nat)).1

end LibAccFpOr

#print axioms LibAccFpOr.allZ_orp
#print axioms LibAccFpOr.dotB_app
#print axioms LibAccFpOr.orRp_app
#print axioms LibAccFpOr.orRp_pad
#print axioms LibAccFpOr.or_badp
#print axioms LibAccFpOr.prod_ind
