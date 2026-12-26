/-
  lib/acc/AccResid3.lean — T46 shared library, P vs NP cell 5' (round 227, route (ii): Smolensky counting): the
  residue of an integer modulo 3 as a natural number below 3, without Int.emod (r3: md 3 n on Int.ofNat n and
  md 3 (2(n+1)) on Int.negSucc n). a ≡ r3 a (mod 3) (r3_dv), congruent integers have the same residue (r3_eq), and
  residues of small naturals are themselves (r3_nat). Used to turn coefficient vectors and value vectors of
  polynomials modulo 3 into lists over {0,1,2}.
    r3, r3_lt, r3_dv, r3_eq, r3_nat, cong_trans, cong_symm, cong_refl
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSurjCount
import lib.Chi11

namespace LibAccResid3
open LibMod LibAccModOrQ LibAccYBasis

def r3 : Int → Nat
  | Int.ofNat n => md 3 n
  | Int.negSucc n => md 3 (2 * (n + 1))

theorem h3 : 0 < 3 := Nat.zero_lt_succ 2

theorem r3_lt : ∀ a : Int, r3 a < 3
  | Int.ofNat n => md_lt h3 n
  | Int.negSucc n => md_lt h3 (2 * (n + 1))

theorem castL (q r : Nat) : (((3 * q + r : Nat)) : Int) = 3 * (q : Int) + (r : Int) := by
  rw [Int.natCast_add, Int.natCast_mul]; rfl

theorem r3_dv : ∀ a : Int, Cong a (r3 a)
  | Int.ofNat n => by
    have s := spec 3 n
    show Dv 3 ((n : Int) - ((md 3 n : Nat) : Int))
    generalize dv 3 n = q at s
    generalize md 3 n = r at s
    have e : (n : Int) = 3 * (q : Int) + (r : Int) := by rw [← castL q r, ← s]
    refine ⟨q, ?_⟩
    rw [e]; generalize (q : Int) = Q; generalize (r : Int) = R; lib_int
  | Int.negSucc n => by
    have s := spec 3 (2 * (n + 1))
    show Dv 3 (Int.negSucc n - ((md 3 (2 * (n + 1)) : Nat) : Int))
    generalize dv 3 (2 * (n + 1)) = q at s
    generalize md 3 (2 * (n + 1)) = r at s
    have e : 2 * ((n : Int) + 1) = 3 * (q : Int) + (r : Int) := by
      rw [← castL q r, ← s, Int.natCast_mul, Int.natCast_add]; rfl
    have en : Int.negSucc n = -((n : Int) + 1) := rfl
    refine ⟨(q : Int) - ((n : Int) + 1), ?_⟩
    rw [en]
    have er : (r : Int) = 2 * ((n : Int) + 1) - 3 * (q : Int) := by
      rw [e]; generalize (q : Int) = Q; generalize (r : Int) = R; lib_int
    rw [er]; generalize (q : Int) = Q; generalize (n : Int) = N; lib_int

theorem cong_refl (a : Int) : Cong a a := ⟨0, by show a - a = 3 * 0; lib_int⟩

theorem cong_symm {a b : Int} (h : Cong a b) : Cong b a := by
  obtain ⟨t, ht⟩ := h
  refine ⟨-t, ?_⟩
  have e : b - a = -(a - b) := by lib_int
  rw [e, ht]; lib_int

theorem cong_trans {a b c : Int} (h1 : Cong a b) (h2 : Cong b c) : Cong a c := by
  obtain ⟨t, ht⟩ := h1
  obtain ⟨u, hu⟩ := h2
  refine ⟨t + u, ?_⟩
  have e : a - c = (a - b) + (b - c) := by lib_int
  rw [e, ht, hu]; lib_int

/-- **Congruent integers have the same residue.** -/
theorem r3_eq {a b : Int} (h : Cong a b) : r3 a = r3 b := by
  have hc : Cong ((r3 a : Nat) : Int) ((r3 b : Nat) : Int) :=
    cong_trans (cong_symm (r3_dv a)) (cong_trans h (r3_dv b))
  obtain ⟨t, ht⟩ := hc
  have hm := LibChi11.md_eq_of_idv (n := 3) h3 ⟨t, ht⟩
  rw [md_of_lt h3 (r3_lt a), md_of_lt h3 (r3_lt b)] at hm
  exact hm

theorem r3_nat {v : Nat} (h : v < 3) : r3 (v : Int) = v := md_of_lt h3 h

end LibAccResid3

#print axioms LibAccResid3.h3
#print axioms LibAccResid3.r3_lt
#print axioms LibAccResid3.castL
#print axioms LibAccResid3.r3_dv
#print axioms LibAccResid3.cong_refl
#print axioms LibAccResid3.cong_symm
#print axioms LibAccResid3.cong_trans
#print axioms LibAccResid3.r3_eq
#print axioms LibAccResid3.r3_nat
