/-
  lib/acc/AccDeltaP.lean — T46 shared library, P vs NP cell 5' (round 1614, toward the second half of Grolmusz–Tardos
  Lemma 3.6). symH G h c n is the n-th finite difference of G with step h at c (symH G h c (n+1) = symH G h c n -
  symH G h (c+h) n; symS of AccPSimSym is the case h = 1, symH_one_step). It equals the binomial sum
  sum_{i<=n} (-1)^i C(n,i) G(c+i h) (sym_expl), vanishes on constants for n >= 1 (symH_const), and for a prime p
  the p-th difference is G c - G (c + p h) modulo p (symH_p: the middle binomials are divisible by p, AccLucasP.chp_dvd;
  the sign (-1)^p is -1 modulo p by the constant case).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPSimSym
import lib.acc.AccLucasP

namespace LibAccDeltaP
open LibAccBinom LibAccLucasP LibAccPSimSym

def symH (G : Nat → Int) (h c : Nat) : Nat → Int
  | 0 => G c
  | n + 1 => symH G h c n - symH G h (c + h) n

theorem symH_one_step (G : Nat → Int) : ∀ n c, symH G 1 c n = symS G c n
  | 0, _ => rfl
  | n + 1, c => by
    show symH G 1 c n - symH G 1 (c + 1) n = symS G c n - symS G (c + 1) n
    rw [symH_one_step G n c, symH_one_step G n (c + 1)]

def sg : Nat → Int
  | 0 => 1
  | i + 1 => - sg i

def bS (G : Nat → Int) (h c n : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => bS G h c n m + sg m * (ch n m : Int) * G (c + m * h)

theorem bS_step (G : Nat → Int) (h c n : Nat) : ∀ m, bS G h c (n + 1) (m + 1) = bS G h c n (m + 1) - bS G h (c + h) n m
  | 0 => by
    show 0 + sg 0 * (ch (n + 1) 0 : Int) * G (c + 0 * h) = (0 + sg 0 * (ch n 0 : Int) * G (c + 0 * h)) - 0
    rw [LibAccLucas3.ch_zero_r, LibAccLucas3.ch_zero_r]
    generalize G (c + 0 * h) = a
    lib_int
  | m + 1 => by
    show bS G h c (n + 1) (m + 1) + sg (m + 1) * (ch (n + 1) (m + 1) : Int) * G (c + (m + 1) * h) =
      (bS G h c n (m + 1) + sg (m + 1) * (ch n (m + 1) : Int) * G (c + (m + 1) * h)) -
      (bS G h (c + h) n m + sg m * (ch n m : Int) * G (c + h + m * h))
    have e1 : c + (m + 1) * h = c + h + m * h := by rw [Nat.succ_mul]; lib_nat
    have e2 : ((ch (n + 1) (m + 1) : Nat) : Int) = (ch n m : Int) + (ch n (m + 1) : Int) := Int.natCast_add _ _
    rw [bS_step G h c n m, e2, e1]
    show bS G h c n (m + 1) - bS G h (c + h) n m + -sg m * ((ch n m : Int) + (ch n (m + 1) : Int)) * G (c + h + m * h) =
      bS G h c n (m + 1) + -sg m * (ch n (m + 1) : Int) * G (c + h + m * h) -
      (bS G h (c + h) n m + sg m * (ch n m : Int) * G (c + h + m * h))
    generalize bS G h c n (m + 1) = A
    generalize bS G h (c + h) n m = B
    generalize sg m = s
    generalize (ch n m : Int) = u
    generalize (ch n (m + 1) : Int) = v
    generalize G (c + h + m * h) = g
    lib_int

/-- **the finite difference is the signed binomial sum.** -/
theorem sym_expl (G : Nat → Int) (h : Nat) : ∀ n c, symH G h c n = bS G h c n (n + 1)
  | 0, c => by
    show G c = 0 + sg 0 * (ch 0 0 : Int) * G (c + 0 * h)
    rw [Nat.zero_mul, Nat.add_zero]
    generalize G c = a
    show a = 0 + 1 * 1 * a
    lib_int
  | n + 1, c => by
    show symH G h c n - symH G h (c + h) n = bS G h c (n + 1) (n + 1) + sg (n + 1) * (ch (n + 1) (n + 1) : Int) * G (c + (n + 1) * h)
    rw [sym_expl G h n c, sym_expl G h n (c + h), bS_step G h c n n, ch_self]
    show bS G h c n (n + 1) - bS G h (c + h) n (n + 1) = bS G h c n (n + 1) - bS G h (c + h) n n + sg (n + 1) * 1 * G (c + (n + 1) * h)
    have e1 : c + (n + 1) * h = c + h + n * h := by rw [Nat.succ_mul]; lib_nat
    rw [e1]
    show bS G h c n (n + 1) - (bS G h (c + h) n n + sg n * (ch n n : Int) * G (c + h + n * h)) =
      bS G h c n (n + 1) - bS G h (c + h) n n + -sg n * 1 * G (c + h + n * h)
    rw [ch_self]
    generalize bS G h c n (n + 1) = A
    generalize bS G h (c + h) n n = B
    generalize sg n = s
    generalize G (c + h + n * h) = g
    show A - (B + s * ((1 : Nat) : Int) * g) = A - B + -s * 1 * g
    show A - (B + s * 1 * g) = A - B + -s * 1 * g
    lib_int

theorem symH_const (a : Int) (h : Nat) : ∀ n c, symH (fun _ => a) h c (n + 1) = 0
  | 0, _ => by show a - a = 0; lib_int
  | n + 1, c => by
    show symH (fun _ => a) h c (n + 1) - symH (fun _ => a) h (c + h) (n + 1) = 0
    rw [symH_const a h n c, symH_const a h n (c + h)]
    rfl

theorem mid (G : Nat → Int) (h c k : Nat) (hp : LibZp.Prime1 k) :
    ∀ m, m ≤ k → ∃ K : Int, bS G h c (k + 1) (m + 1) = G c + ((k + 1 : Nat) : Int) * K
  | 0, _ => ⟨0, by
    show 0 + sg 0 * (ch (k + 1) 0 : Int) * G (c + 0 * h) = G c + ((k + 1 : Nat) : Int) * 0
    rw [Nat.zero_mul, Nat.add_zero, LibAccLucas3.ch_zero_r]
    generalize G c = a
    show 0 + 1 * 1 * a = a + ((k + 1 : Nat) : Int) * 0
    lib_int⟩
  | m + 1, hm => by
    obtain ⟨K, hK⟩ := mid G h c k hp m (Nat.le_of_succ_le hm)
    obtain ⟨q, hq⟩ := chp_dvd k hp m (Nat.succ_lt_succ (Nat.lt_of_succ_le hm))
    refine ⟨K + sg (m + 1) * (q : Int) * G (c + (m + 1) * h), ?_⟩
    show bS G h c (k + 1) (m + 1) + sg (m + 1) * (ch (k + 1) (m + 1) : Int) * G (c + (m + 1) * h) = _
    rw [hK, hq, Int.natCast_mul]
    generalize G c = a
    generalize sg (m + 1) = s
    generalize (q : Int) = u
    generalize G (c + (m + 1) * h) = g
    generalize ((k + 1 : Nat) : Int) = P
    lib_int

/-- **the p-th finite difference is G c − G (c + p h) modulo p (p = k + 1 prime).** -/
theorem symH_p (G : Nat → Int) (h c k : Nat) (hp : LibZp.Prime1 k) :
    ∃ K : Int, symH G h c (k + 1) = G c - G (c + (k + 1) * h) + ((k + 1 : Nat) : Int) * K := by
  have full : ∀ (F : Nat → Int), ∃ K : Int, symH F h c (k + 1) = F c + sg (k + 1) * F (c + (k + 1) * h) + ((k + 1 : Nat) : Int) * K := by
    intro F
    obtain ⟨K, hK⟩ := mid F h c k hp k (Nat.le_refl k)
    refine ⟨K, ?_⟩
    rw [sym_expl F h (k + 1) c]
    show bS F h c (k + 1) (k + 1) + sg (k + 1) * (ch (k + 1) (k + 1) : Int) * F (c + (k + 1) * h) = _
    rw [hK, ch_self]
    generalize F c = a
    generalize sg (k + 1) = s
    generalize F (c + (k + 1) * h) = g
    generalize ((k + 1 : Nat) : Int) = P
    show a + P * K + s * 1 * g = a + s * g + P * K
    lib_int
  obtain ⟨K1, h1⟩ := full (fun _ => 1)
  rw [symH_const 1 h k c] at h1
  obtain ⟨K, hK⟩ := full G
  refine ⟨K - K1 * G (c + (k + 1) * h), ?_⟩
  rw [hK]
  have hs : sg (k + 1) = -1 - ((k + 1 : Nat) : Int) * K1 := by
    generalize sg (k + 1) = s at h1 ⊢
    generalize ((k + 1 : Nat) : Int) = P at h1 ⊢
    calc s = -1 - P * K1 + (1 + s * 1 + P * K1) := by lib_int
      _ = -1 - P * K1 + 0 := by rw [← h1]
      _ = -1 - P * K1 := by lib_int
  rw [hs]
  generalize G c = a
  generalize G (c + (k + 1) * h) = g
  generalize ((k + 1 : Nat) : Int) = P
  lib_int

end LibAccDeltaP

#print axioms LibAccDeltaP.symH_one_step
#print axioms LibAccDeltaP.bS_step
#print axioms LibAccDeltaP.sym_expl
#print axioms LibAccDeltaP.symH_const
#print axioms LibAccDeltaP.mid
#print axioms LibAccDeltaP.symH_p
