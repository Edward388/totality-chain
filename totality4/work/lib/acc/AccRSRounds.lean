/-
  lib/acc/AccRSRounds.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): t independent rounds of the
  Razborov–Smolensky OR. A tuple (a^1, …, a^t) of vectors in [0,p)^n fails on an input x with a 1 when every round
  gives a^s·x ≡ 0 (mod p); exactly p^((n-1)t) of the p^(nt) tuples fail (fraction p^(-t)). On x = 0 every tuple
  gives 0 in every round, the right OR value.
    cntT p n t P        Σ over tuples of t vectors in [0,p)^n of P
    allZ p x as         1 when every round of the tuple gives a·x ≡ 0 (mod p), else 0
    rounds_fail         some x_i true  ⇒  p^t · #{failing tuples} = p^(n t)
    rounds_zero         all x_i false  ⇒  #{tuples with every round 0} = p^(n t)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRSCount

namespace LibAccRSRounds
open LibMod LibAccRSCount

theorem sumN_mul (f : Nat → Nat) (c : Nat) : ∀ n, sumN n (fun i => f i * c) = sumN n f * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show sumN n (fun i => f i * c) + f n * c = (sumN n f + f n) * c
    rw [sumN_mul f c n]; generalize sumN n f = A; generalize f n = B; lib_nat

theorem cntV_mul (p : Nat) : ∀ n (P : List Nat → Nat) (c : Nat), cntV p n (fun a => P a * c) = cntV p n P * c
  | 0, _, _ => rfl
  | n + 1, P, c => by
    show sumN p (fun a => cntV p n (fun as => P (a :: as) * c)) = sumN p (fun a => cntV p n (fun as => P (a :: as))) * c
    rw [sumN_congr _ _ (fun a => cntV_mul p n (fun as => P (a :: as)) c) p, sumN_mul]

/-- Σ over tuples of t vectors in [0,p)^n. -/
def cntT (p n : Nat) : Nat → (List (List Nat) → Nat) → Nat
  | 0, P => P []
  | t + 1, P => cntV p n (fun a => cntT p n t (fun as => P (a :: as)))

/-- 1 when every round gives a·x ≡ 0 (mod p). -/
def allZ (p : Nat) (x : List Bool) : List (List Nat) → Nat
  | [] => 1
  | a :: as => ib (Nat.beq (md p (0 + dotB x a)) 0) * allZ p x as

theorem cntT_split (p n : Nat) (x : List Bool) : ∀ t (a : List Nat),
    cntT p n t (fun as => allZ p x (a :: as)) = ib (Nat.beq (md p (0 + dotB x a)) 0) * cntT p n t (allZ p x)
  | 0, _ => rfl
  | t + 1, a => by
    show cntV p n (fun b => cntT p n t (fun as => allZ p x (a :: b :: as))) =
      ib (Nat.beq (md p (0 + dotB x a)) 0) * cntV p n (fun b => cntT p n t (fun as => allZ p x (b :: as)))
    have e : ∀ b, cntT p n t (fun as => allZ p x (a :: b :: as)) =
        ib (Nat.beq (md p (0 + dotB x a)) 0) * cntT p n t (fun as => allZ p x (b :: as)) := fun b =>
      (cntT_congr p n t _ _ (fun as => rfl)).trans (cntT_split_gen p n x t a b)
    rw [cntV_congr p n _ _ e, Nat.mul_comm, ← cntV_mul, cntV_congr p n _ _ (fun b => Nat.mul_comm _ _)]
where
  cntT_congr (p n : Nat) : ∀ t (P Q : List (List Nat) → Nat), (∀ as, P as = Q as) → cntT p n t P = cntT p n t Q
    | 0, _, _, h => h []
    | t + 1, _, _, h => cntV_congr p n _ _ (fun a => cntT_congr p n t _ _ (fun as => h (a :: as)))
  cntT_split_gen (p n : Nat) (x : List Bool) (t : Nat) (a b : List Nat) :
      cntT p n t (fun as => allZ p x (a :: b :: as)) =
        ib (Nat.beq (md p (0 + dotB x a)) 0) * cntT p n t (fun as => allZ p x (b :: as)) := by
    show cntT p n t (fun as => ib (Nat.beq (md p (0 + dotB x a)) 0) * allZ p x (b :: as)) = _
    exact cntT_mulL p n t _ _
  cntT_mulL (p n : Nat) : ∀ t (c : Nat) (P : List (List Nat) → Nat), cntT p n t (fun as => c * P as) = c * cntT p n t P
    | 0, _, _ => rfl
    | t + 1, c, P => by
      show cntV p n (fun a => cntT p n t (fun as => c * P (a :: as))) = c * cntV p n (fun a => cntT p n t (fun as => P (a :: as)))
      rw [cntV_congr p n _ _ (fun a => cntT_mulL p n t c (fun as => P (a :: as))),
        cntV_congr p n _ _ (fun a => Nat.mul_comm c _), cntV_mul, Nat.mul_comm]

theorem pow_add' (p a : Nat) : ∀ m, p ^ (a + m) = p ^ a * p ^ m
  | 0 => (Nat.mul_one _).symm
  | m + 1 => by
    show p ^ (a + m) * p = p ^ a * (p ^ m * p)
    rw [pow_add' p a m]; generalize p ^ a = A; generalize p ^ m = B; lib_nat

theorem pow_mul_add (p n t : Nat) : p ^ n * p ^ (n * t) = p ^ (n * (t + 1)) := by
  rw [Nat.mul_succ, pow_add', Nat.mul_comm]

/-- **Failing tuples of t rounds.** If some x_i is true, exactly p^((n-1)t) tuples fail: p^t · #fail = p^(n t). -/
theorem rounds_fail {p : Nat} (hp : 0 < p) (x : List Bool) (h : anyT x = true) : ∀ t,
    p ^ t * cntT p x.length t (allZ p x) = p ^ (x.length * t)
  | 0 => rfl
  | t + 1 => by
    show p ^ (t + 1) * cntV p x.length (fun a => cntT p x.length t (fun as => allZ p x (a :: as))) = _
    rw [cntV_congr p x.length _ _ (fun a => cntT_split p x.length x t a), cntV_mul, Nat.pow_succ,
      show p ^ t * p * (cntV p x.length (fun a => ib (Nat.beq (md p (0 + dotB x a)) 0)) * cntT p x.length t (allZ p x))
        = (p * cntV p x.length (fun a => ib (Nat.beq (md p (0 + dotB x a)) 0))) * (p ^ t * cntT p x.length t (allZ p x)) from by
        generalize cntV p x.length (fun a => ib (Nat.beq (md p (0 + dotB x a)) 0)) = A
        generalize cntT p x.length t (allZ p x) = B; generalize p ^ t = Q; lib_nat,
      cnt_dot hp hp x 0 h, rounds_fail hp x h t, pow_mul_add]

/-- **x = 0: every tuple gives 0 in every round** (the OR value 0 is always right). -/
theorem rounds_zero (p : Nat) (x : List Bool) (h : anyT x = false) : ∀ t,
    cntT p x.length t (allZ p x) = p ^ (x.length * t)
  | 0 => rfl
  | t + 1 => by
    show cntV p x.length (fun a => cntT p x.length t (fun as => allZ p x (a :: as))) = _
    rw [cntV_congr p x.length _ _ (fun a => cntT_split p x.length x t a), cntV_mul,
      show cntV p x.length (fun a => ib (Nat.beq (md p (0 + dotB x a)) 0)) = p ^ x.length from by
        have e := cnt_dot_zero p x 0 h
        rw [show md p 0 = 0 from rfl] at e; exact e,
      rounds_zero p x h t, pow_mul_add]

end LibAccRSRounds

#print axioms LibAccRSRounds.cntV_mul
#print axioms LibAccRSRounds.cntT_split
#print axioms LibAccRSRounds.rounds_fail
#print axioms LibAccRSRounds.rounds_zero

#print axioms LibAccRSRounds.sumN_mul
#print axioms LibAccRSRounds.pow_add'
#print axioms LibAccRSRounds.pow_mul_add
