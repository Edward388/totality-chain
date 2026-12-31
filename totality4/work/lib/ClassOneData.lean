/-
  lib/ClassOneData.lean — T46 shared library (G1525b): a single Boolean check producing the small-prime data of ClassOne.

    anyB, anyB_spec    finite search
    splitB q c         search (u, v) ∈ [−q, q] × [0, q] with u² + uv + c·v² = q
    compB q            q has a divisor in [2, q)
    dataB B c          every q ∈ [2, B) is composite, inert (ClassOne.tabF) or a norm (splitB)
    data_of_dataB      dataB B c = true ⇒ ∀ q prime, q < B → ClassOne.Data c q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ClassOne

namespace LibClassOneData
open LibMod LibGcd LibIntBox LibNormPiA LibChi11 LibClassOne

def anyB : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => anyB n f || f n

theorem anyB_spec : ∀ n f, anyB n f = true → ∃ i, i < n ∧ f i = true
  | 0, _, h => Bool.noConfusion h
  | n + 1, f, h => by
    cases e : anyB n f
    · have h' : (false || f n) = true := by rw [← e]; exact h
      exact ⟨n, Nat.lt_succ_self n, h'⟩
    · obtain ⟨i, hi, hf⟩ := anyB_spec n f e
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), hf⟩

def splitB (q c : Nat) : Bool :=
  anyB (q + q + 1) (fun i => anyB (q + 1) (fun j => ieq (Nf c ((i : Int) - (q : Int)) (j : Int)) (q : Int)))

theorem split_of {q c : Nat} (h : splitB q c = true) : ∃ u v : Int, Nf c u v = (q : Int) := by
  obtain ⟨i, _, hi⟩ := anyB_spec _ _ h
  obtain ⟨j, _, hj⟩ := anyB_spec _ _ hi
  exact ⟨_, _, LibSplit3.ieq_eq hj⟩

def compB (q : Nat) : Bool := anyB q (fun d => Nat.ble 2 d && Nat.beq (q % d) 0)

theorem not_prime_of {q : Nat} (h : compB q = true) (hP : LibPrimePow.Prime q) : False := by
  obtain ⟨d, hd, hf⟩ := anyB_spec _ _ h
  obtain ⟨h2, h0⟩ := LibTwoSqPiQ.and_split hf
  have hd2 : 2 ≤ d := Nat.le_of_ble_eq_true h2
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide) hd2
  have hm : q % d = 0 := Nat.eq_of_beq_eq_true h0
  rw [LibNatMod.mod_eq_md hd0] at hm
  cases hP.2 d (dvd_of_md_zero hm) with
  | inl e => rw [e] at hd2; exact absurd hd2 (by decide)
  | inr e => rw [e] at hd; exact Nat.lt_irrefl q hd

def dataB (B c : Nat) : Bool :=
  allB B (fun q => Nat.blt q 2 || compB q || tabF q c || splitB q c)

theorem or4 {a b c d : Bool} (h : (a || b || c || d) = true) : a = true ∨ b = true ∨ c = true ∨ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | exact Bool.noConfusion h

theorem data_of_dataB {B c : Nat} (h : dataB B c = true) :
    ∀ q, LibPrimePow.Prime q → q < B → Data c q := by
  intro q hP hq
  rcases or4 (allB_spec B _ h q hq) with h1 | h1 | h1 | h1
  · exact absurd hP.1 (fun h' => Nat.lt_irrefl q (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h1 : q + 1 ≤ 2) h'))
  · exact absurd hP (not_prime_of h1)
  · exact Or.inl (tab_inert (Nat.lt_trans Nat.zero_lt_one hP.1) h1)
  · exact Or.inr (split_of h1)

end LibClassOneData

#print axioms LibClassOneData.anyB_spec
#print axioms LibClassOneData.split_of
#print axioms LibClassOneData.not_prime_of
#print axioms LibClassOneData.data_of_dataB

#print axioms LibClassOneData.or4
