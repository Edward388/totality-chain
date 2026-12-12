/-
  lib/AOddPerfectList.lean — T46 shared library (abundancy bound for any number of prime factors):
    L = [(P_1, a_1), ..., (P_k, a_k)] with p_i = P_i + 1 distinct primes, n = prod p_i^(a_i).
    nval, pp, qq       n,  prod p_i,  prod (p_i - 1)
    closed_nat         P S + 1 = (P + 1) X   for X = (P+1)^a, S = sigma(X)
    cop_list           p^a is coprime to the product of the other prime powers
    sig_list           sigma(n) = S with  qq * S + 1 <= pp * n   (L nonempty)
    not_perfect_list   prod p_i <= 2 prod (p_i - 1)  =>  sigma(n) /= 2 n
                       (a perfect number n needs prod p/(p-1) > 2 over its prime factors)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect3
import lib.CRTList

namespace LibAOddPerfectList
open DetChain LibInt LibAOddPerfect3

def nval : List (Nat × Nat) → Nat
  | [] => 1
  | x :: L => (x.1 + 1) ^ x.2 * nval L

def pp : List (Nat × Nat) → Nat
  | [] => 1
  | x :: L => (x.1 + 1) * pp L

def qq : List (Nat × Nat) → Nat
  | [] => 1
  | x :: L => x.1 * qq L

def allL {α : Type} (f : α → Prop) : List α → Prop
  | [] => True
  | x :: L => f x ∧ allL f L

def distinctP : List (Nat × Nat) → Prop
  | [] => True
  | x :: L => allL (fun y => y.1 ≠ x.1) L ∧ distinctP L

def primesP (L : List (Nat × Nat)) : Prop := allL (fun y => LibPrimePow.Prime (y.1 + 1)) L

theorem nval_pos : ∀ L : List (Nat × Nat), 0 < nval L
  | [] => Nat.lt_succ_self 0
  | x :: L => Nat.mul_pos (LibMobiusPow.pw_pos (Nat.succ_pos x.1) x.2) (nval_pos L)

theorem closed_nat {P : Nat} (hp : LibPrimePow.Prime (P + 1)) (a S : Nat)
    (hS : LibDivFun.sig intR 1 ((P + 1) ^ a) = (S : Int)) : P * S + 1 = (P + 1) * (P + 1) ^ a := by
  have hA := sig_closed1 hp a
  rw [hS] at hA
  have hA' : ((P : Int) + 1 - 1) * (S : Int) = ((P : Int) + 1) * (((P + 1) ^ a : Nat) : Int) - 1 := hA
  apply Int.ofNat.inj
  show (P : Int) * (S : Int) + 1 = ((P : Int) + 1) * (((P + 1) ^ a : Nat) : Int)
  have e : (P : Int) * (S : Int) + 1 = ((P : Int) + 1 - 1) * (S : Int) + 1 := by
    generalize (P : Int) = U; generalize (S : Int) = V; lib_int
  rw [e, hA']
  generalize (P : Int) = U; generalize (((P + 1) ^ a : Nat) : Int) = V; lib_int

theorem cop_list {P : Nat} (hp : LibPrimePow.Prime (P + 1)) (a : Nat) : ∀ L : List (Nat × Nat), primesP L →
    allL (fun y => y.1 ≠ P) L → ∀ d, d ∣ (P + 1) ^ a → d ∣ nval L → d = 1
  | [], _, _ => LibCRTList.cop_one _
  | y :: L, hL, hne => LibCRTList.cop_mul
      (LibATwoPrimes.cop_two_pows hp hL.1 (fun e => hne.1 (Nat.succ.inj e).symm) a y.2)
      (cop_list hp a L hL.2 hne.2)

/-- **Divisor sum of a product of distinct prime powers, with the product bound.** -/
theorem sig_list : ∀ (x : Nat × Nat) (L : List (Nat × Nat)), primesP (x :: L) → distinctP (x :: L) →
    ∃ S : Nat, LibDivFun.sig intR 1 (nval (x :: L)) = (S : Int) ∧ qq (x :: L) * S + 1 ≤ pp (x :: L) * nval (x :: L)
  | x, [], hp, _ => by
    obtain ⟨S, hS⟩ := LibASigmaSub.sig_nn 1 ((x.1 + 1) ^ x.2)
    have e1 : nval [x] = (x.1 + 1) ^ x.2 := Nat.mul_one _
    refine ⟨S, by rw [e1]; exact hS, ?_⟩
    have hc := closed_nat hp.1 x.2 S hS
    show x.1 * 1 * S + 1 ≤ (x.1 + 1) * 1 * ((x.1 + 1) ^ x.2 * 1)
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_one, hc]
    exact Nat.le_refl _
  | x, y :: L, hp, hd => by
    obtain ⟨S', hS', hle⟩ := sig_list y L hp.2 hd.2
    obtain ⟨Sx, hSx⟩ := LibASigmaSub.sig_nn 1 ((x.1 + 1) ^ x.2)
    have hc := closed_nat hp.1 x.2 Sx hSx
    have hX := LibMobiusPow.pw_pos (Nat.succ_pos x.1) x.2
    have hmul : LibDivFun.sig intR 1 (nval (x :: y :: L))
        = LibDivFun.sig intR 1 ((x.1 + 1) ^ x.2) * LibDivFun.sig intR 1 (nval (y :: L)) :=
      LibASigmaHecke.sig_mul_cop 1 hX (nval_pos (y :: L)) (cop_list hp.1 x.2 (y :: L) hp.2 hd.1)
    refine ⟨Sx * S', by rw [hmul, hSx, hS']; rfl, ?_⟩
    obtain ⟨d, hdd⟩ := Nat.le.dest hle
    show x.1 * qq (y :: L) * (Sx * S') + 1 ≤ (x.1 + 1) * pp (y :: L) * ((x.1 + 1) ^ x.2 * nval (y :: L))
    have e2 : (x.1 + 1) * pp (y :: L) * ((x.1 + 1) ^ x.2 * nval (y :: L))
        = ((x.1 + 1) * (x.1 + 1) ^ x.2) * (pp (y :: L) * nval (y :: L)) := by
      generalize x.1 + 1 = u; generalize (x.1 + 1) ^ x.2 = v; generalize pp (y :: L) = w
      generalize nval (y :: L) = z; lib_nat
    rw [e2, ← hc, ← hdd]
    generalize qq (y :: L) = Q at ⊢; generalize x.1 = P
    exact Nat.le.intro (k := P * Sx + Q * S' + (P * Sx + 1) * d) (by lib_nat)

/-- **Abundancy bound**: if prod p_i <= 2 prod (p_i - 1), then prod p_i^(a_i) is not perfect. -/
theorem not_perfect_list (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hd : distinctP (x :: L))
    (hb : pp (x :: L) ≤ 2 * qq (x :: L)) :
    LibDivFun.sig intR 1 (nval (x :: L)) ≠ 2 * ((nval (x :: L) : Nat) : Int) := fun h => by
  obtain ⟨S, hS, hle⟩ := sig_list x L hp hd
  rw [hS] at h
  have hS2 : S = 2 * nval (x :: L) := Int.ofNat.inj h
  rw [hS2] at hle
  have h2 : pp (x :: L) * nval (x :: L) ≤ 2 * qq (x :: L) * nval (x :: L) := Nat.mul_le_mul_right _ hb
  have e : qq (x :: L) * (2 * nval (x :: L)) = 2 * qq (x :: L) * nval (x :: L) := by
    generalize qq (x :: L) = Q; generalize nval (x :: L) = N; lib_nat
  rw [e] at hle
  exact Nat.not_succ_le_self _ (Nat.le_trans hle h2)

end LibAOddPerfectList

#print axioms LibAOddPerfectList.nval_pos
#print axioms LibAOddPerfectList.closed_nat
#print axioms LibAOddPerfectList.cop_list
#print axioms LibAOddPerfectList.sig_list
#print axioms LibAOddPerfectList.not_perfect_list
