/-
  T330 piece 2466. found/Pnp2466 -- W37 tool (b), step 1: tables over F_3 and the Walsh transform.
  Walls this tool is designed to avoid: B6/W38 (no MOD_2 gate is approximated over F_3: since -1 is in F_3, a MOD_2
  gate of literals is exactly an affine image of a character), W39 (no gate is killed), W8 (the measure is the support
  size of the Walsh transform, not the degree).
  Z3 is F_3 with explicit tables. Tab n is a table of 3-values on n bits (nested pairs: first the value at x_0 = 0, then
  at x_0 = 1). W n is the unnormalized Walsh transform, (a, b) -> (Wa + Wb, Wa - Wb). The character of a set S (chiT)
  transforms to the point table at S with value 2^n (W_chi); a sum of r scaled characters has a transform with at most r
  nonzero entries (nz_sum); the AND table has a transform with 2^n nonzero entries (nz_and). So AND_n is no sum of
  fewer than 2^n characters over F_3 (and_rank).
    * Z3, zadd, zmul, Tab, zero, tadd, tsc, W, sh, chiT, deltaT, pw, nzb, nz, z_add4, z_sub4, z_sc2, z_mul_comm,
      z_mul_assoc, z_dbl, z_self, z_neg, z_neg2, z_nz2, z_nzadd, z_nzsc, tadd_dbl, tadd_self, tadd_neg, tadd_neg2,
      tsc_add, tsc_tsc, tadd4, tsub4, tsc_comm2, W_add, W_sc, sc_zero, sc_delta, W_chi, nz_add, nz_sc, nz_zero,
      nz_delta, sumChi, W_zero, nz_sum, andT, nz_neg, zero_add', nz_and, and_rank.
  CIC dependence: none.
-/
import lib.Semi
namespace Found.Pnp2466
set_option autoImplicit false

/-- The field with three elements. -/
inductive Z3 where
  | a0 : Z3
  | a1 : Z3
  | a2 : Z3

open Z3

def zadd : Z3 -> Z3 -> Z3
  | a0, b => b
  | a1, a0 => a1
  | a1, a1 => a2
  | a1, a2 => a0
  | a2, a0 => a2
  | a2, a1 => a0
  | a2, a2 => a1

def zmul : Z3 -> Z3 -> Z3
  | a0, _ => a0
  | a1, b => b
  | a2, a0 => a0
  | a2, a1 => a2
  | a2, a2 => a1

/-- Tables of 3-values on n bits. -/
def Tab : Nat -> Type
  | 0 => Z3
  | n + 1 => Prod (Tab n) (Tab n)

def zero : (n : Nat) -> Tab n
  | 0 => a0
  | n + 1 => (zero n, zero n)

def tadd : (n : Nat) -> Tab n -> Tab n -> Tab n
  | 0, a, b => zadd a b
  | n + 1, (a, b), (c, d) => (tadd n a c, tadd n b d)

/-- Scaling by a constant. -/
def tsc (c : Z3) : (n : Nat) -> Tab n -> Tab n
  | 0, a => zmul c a
  | n + 1, (a, b) => (tsc c n a, tsc c n b)

/-- The unnormalized Walsh transform. -/
def W : (n : Nat) -> Tab n -> Tab n
  | 0, a => a
  | n + 1, (a, b) => (tadd n (W n a) (W n b), tadd n (W n a) (tsc a2 n (W n b)))

def sh (S : Nat -> Bool) (i : Nat) : Bool := S (i + 1)

/-- The character of the set S: the product of (-1)^(x_i) over i in S. -/
def chiT : (n : Nat) -> (Nat -> Bool) -> Tab n
  | 0, _ => a1
  | n + 1, S => (chiT n (sh S), cond (S 0) (tsc a2 n (chiT n (sh S))) (chiT n (sh S)))

/-- The table with value c at S and 0 elsewhere. -/
def deltaT : (n : Nat) -> (Nat -> Bool) -> Z3 -> Tab n
  | 0, _, c => c
  | n + 1, S, c => cond (S 0) (zero n, deltaT n (sh S) c) (deltaT n (sh S) c, zero n)

/-- 2^n in F_3. -/
def pw : Nat -> Z3
  | 0 => a1
  | n + 1 => zmul a2 (pw n)

def nzb : Z3 -> Nat
  | a0 => 0
  | a1 => 1
  | a2 => 1

/-- The number of nonzero entries. -/
def nz : (n : Nat) -> Tab n -> Nat
  | 0, a => nzb a
  | n + 1, (a, b) => nz n a + nz n b

theorem z_add4 : forall a b c d : Z3, zadd (zadd a c) (zadd b d) = zadd (zadd a b) (zadd c d) := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem z_sub4 : forall a b c d : Z3,
    zadd (zadd a c) (zmul a2 (zadd b d)) = zadd (zadd a (zmul a2 b)) (zadd c (zmul a2 d)) := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem z_sc2 : forall c a b : Z3, zmul c (zadd a b) = zadd (zmul c a) (zmul c b) := by
  intro c a b; cases c <;> cases a <;> cases b <;> rfl

theorem z_mul_comm : forall c a : Z3, zmul c (zmul a2 a) = zmul a2 (zmul c a) := by
  intro c a; cases c <;> cases a <;> rfl

theorem z_mul_assoc : forall c d a : Z3, zmul c (zmul d a) = zmul (zmul c d) a := by
  intro c d a; cases c <;> cases d <;> cases a <;> rfl

theorem z_dbl : forall a : Z3, zadd a a = zmul a2 a := by
  intro a; cases a <;> rfl

theorem z_self : forall a : Z3, zadd a (zmul a2 a) = a0 := by
  intro a; cases a <;> rfl

theorem z_neg : forall a : Z3, zadd (zmul a2 a) (zmul a2 (zmul a2 a)) = a0 := by
  intro a; cases a <;> rfl

theorem z_neg2 : forall a : Z3, zadd a (zmul a2 (zmul a2 a)) = zmul a2 a := by
  intro a; cases a <;> rfl

theorem z_nz2 : forall a : Z3, nzb (zmul a2 a) = nzb a := by
  intro a; cases a <;> rfl

theorem z_nzadd : forall a b : Z3, nzb (zadd a b) <= nzb a + nzb b := by
  intro a b; cases a <;> cases b <;> (first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact Nat.le_succ _ |
    exact Nat.le_add_left _ _)

theorem z_nzsc : forall c a : Z3, nzb (zmul c a) <= nzb a := by
  intro c a; cases c <;> cases a <;> (first | exact Nat.le_refl _ | exact Nat.zero_le _)

/-- Pointwise rules lifted to tables. -/
theorem tadd_dbl : forall (n : Nat) (t : Tab n), tadd n t t = tsc a2 n t
  | 0, a => z_dbl a
  | n + 1, (a, b) => by
    show (tadd n a a, tadd n b b) = (tsc a2 n a, tsc a2 n b)
    rw [tadd_dbl n a, tadd_dbl n b]

theorem tadd_self : forall (n : Nat) (t : Tab n), tadd n t (tsc a2 n t) = zero n
  | 0, a => z_self a
  | n + 1, (a, b) => by
    show (tadd n a (tsc a2 n a), tadd n b (tsc a2 n b)) = (zero n, zero n)
    rw [tadd_self n a, tadd_self n b]

theorem tadd_neg : forall (n : Nat) (t : Tab n), tadd n (tsc a2 n t) (tsc a2 n (tsc a2 n t)) = zero n
  | 0, a => z_neg a
  | n + 1, (a, b) => by
    show (tadd n (tsc a2 n a) (tsc a2 n (tsc a2 n a)), tadd n (tsc a2 n b) (tsc a2 n (tsc a2 n b))) = (zero n, zero n)
    rw [tadd_neg n a, tadd_neg n b]

theorem tadd_neg2 : forall (n : Nat) (t : Tab n), tadd n t (tsc a2 n (tsc a2 n t)) = tsc a2 n t
  | 0, a => z_neg2 a
  | n + 1, (a, b) => by
    show (tadd n a (tsc a2 n (tsc a2 n a)), tadd n b (tsc a2 n (tsc a2 n b))) = (tsc a2 n a, tsc a2 n b)
    rw [tadd_neg2 n a, tadd_neg2 n b]

theorem tsc_add (c : Z3) : forall (n : Nat) (t u : Tab n), tsc c n (tadd n t u) = tadd n (tsc c n t) (tsc c n u)
  | 0, a, b => z_sc2 c a b
  | n + 1, (a, b), (d, e) => by
    show (tsc c n (tadd n a d), tsc c n (tadd n b e)) = (tadd n (tsc c n a) (tsc c n d), tadd n (tsc c n b) (tsc c n e))
    rw [tsc_add c n a d, tsc_add c n b e]

theorem tsc_tsc (c d : Z3) : forall (n : Nat) (t : Tab n), tsc c n (tsc d n t) = tsc (zmul c d) n t
  | 0, a => z_mul_assoc c d a
  | n + 1, (a, b) => by
    show (tsc c n (tsc d n a), tsc c n (tsc d n b)) = (tsc (zmul c d) n a, tsc (zmul c d) n b)
    rw [tsc_tsc c d n a, tsc_tsc c d n b]

theorem tadd4 : forall (n : Nat) (a b c d : Tab n),
    tadd n (tadd n a c) (tadd n b d) = tadd n (tadd n a b) (tadd n c d)
  | 0, a, b, c, d => z_add4 a b c d
  | n + 1, (a, a'), (b, b'), (c, c'), (d, d') => by
    show (tadd n (tadd n a c) (tadd n b d), tadd n (tadd n a' c') (tadd n b' d')) =
      (tadd n (tadd n a b) (tadd n c d), tadd n (tadd n a' b') (tadd n c' d'))
    rw [tadd4 n a b c d, tadd4 n a' b' c' d']

theorem tsub4 : forall (n : Nat) (a b c d : Tab n),
    tadd n (tadd n a c) (tsc a2 n (tadd n b d)) = tadd n (tadd n a (tsc a2 n b)) (tadd n c (tsc a2 n d))
  | 0, a, b, c, d => z_sub4 a b c d
  | n + 1, (a, a'), (b, b'), (c, c'), (d, d') => by
    show (tadd n (tadd n a c) (tsc a2 n (tadd n b d)), tadd n (tadd n a' c') (tsc a2 n (tadd n b' d'))) =
      (tadd n (tadd n a (tsc a2 n b)) (tadd n c (tsc a2 n d)), tadd n (tadd n a' (tsc a2 n b')) (tadd n c' (tsc a2 n d')))
    rw [tsub4 n a b c d, tsub4 n a' b' c' d']

theorem tsc_comm2 (c : Z3) : forall (n : Nat) (t : Tab n), tsc c n (tsc a2 n t) = tsc a2 n (tsc c n t)
  | 0, a => z_mul_comm c a
  | n + 1, (a, b) => by
    show (tsc c n (tsc a2 n a), tsc c n (tsc a2 n b)) = (tsc a2 n (tsc c n a), tsc a2 n (tsc c n b))
    rw [tsc_comm2 c n a, tsc_comm2 c n b]

/-- **W is additive.** -/
theorem W_add : forall (n : Nat) (t u : Tab n), W n (tadd n t u) = tadd n (W n t) (W n u)
  | 0, _, _ => rfl
  | n + 1, (a, b), (c, d) => by
    show (tadd n (W n (tadd n a c)) (W n (tadd n b d)), tadd n (W n (tadd n a c)) (tsc a2 n (W n (tadd n b d)))) =
      (tadd n (tadd n (W n a) (W n b)) (tadd n (W n c) (W n d)),
        tadd n (tadd n (W n a) (tsc a2 n (W n b))) (tadd n (W n c) (tsc a2 n (W n d))))
    rw [W_add n a c, W_add n b d, tadd4, tsub4]

/-- **W commutes with scaling.** -/
theorem W_sc (c : Z3) : forall (n : Nat) (t : Tab n), W n (tsc c n t) = tsc c n (W n t)
  | 0, _ => rfl
  | n + 1, (a, b) => by
    show (tadd n (W n (tsc c n a)) (W n (tsc c n b)), tadd n (W n (tsc c n a)) (tsc a2 n (W n (tsc c n b)))) =
      (tsc c n (tadd n (W n a) (W n b)), tsc c n (tadd n (W n a) (tsc a2 n (W n b))))
    rw [W_sc c n a, W_sc c n b, tsc_add, tsc_add, tsc_comm2]

theorem sc_zero (c : Z3) : forall n : Nat, tsc c n (zero n) = zero n
  | 0 => by cases c <;> rfl
  | n + 1 => by show (tsc c n (zero n), tsc c n (zero n)) = (zero n, zero n); rw [sc_zero c n]

theorem sc_delta (c : Z3) : forall (n : Nat) (S : Nat -> Bool) (d : Z3), tsc c n (deltaT n S d) = deltaT n S (zmul c d)
  | 0, _, _ => rfl
  | n + 1, S, d => by
    cases h : S 0 with
    | false =>
      show tsc c (n + 1) (cond (S 0) (zero n, deltaT n (sh S) d) (deltaT n (sh S) d, zero n)) =
        cond (S 0) (zero n, deltaT n (sh S) (zmul c d)) (deltaT n (sh S) (zmul c d), zero n)
      rw [h]
      show (tsc c n (deltaT n (sh S) d), tsc c n (zero n)) = (deltaT n (sh S) (zmul c d), zero n)
      rw [sc_delta c n (sh S) d, sc_zero]
    | true =>
      show tsc c (n + 1) (cond (S 0) (zero n, deltaT n (sh S) d) (deltaT n (sh S) d, zero n)) =
        cond (S 0) (zero n, deltaT n (sh S) (zmul c d)) (deltaT n (sh S) (zmul c d), zero n)
      rw [h]
      show (tsc c n (zero n), tsc c n (deltaT n (sh S) d)) = (zero n, deltaT n (sh S) (zmul c d))
      rw [sc_delta c n (sh S) d, sc_zero]

/-- **The transform of a character is a point table**: W (chi_S) = 2^n at S. -/
theorem W_chi : forall (n : Nat) (S : Nat -> Bool), W n (chiT n S) = deltaT n S (pw n)
  | 0, _ => rfl
  | n + 1, S => by
    have ih := W_chi n (sh S)
    cases h : S 0 with
    | false =>
      show W (n + 1) (chiT n (sh S), cond (S 0) (tsc a2 n (chiT n (sh S))) (chiT n (sh S))) =
        cond (S 0) (zero n, deltaT n (sh S) (pw (n + 1))) (deltaT n (sh S) (pw (n + 1)), zero n)
      rw [h]
      show (tadd n (W n (chiT n (sh S))) (W n (chiT n (sh S))),
          tadd n (W n (chiT n (sh S))) (tsc a2 n (W n (chiT n (sh S))))) =
        (deltaT n (sh S) (zmul a2 (pw n)), zero n)
      rw [tadd_self, tadd_dbl, ih, sc_delta]
    | true =>
      show W (n + 1) (chiT n (sh S), cond (S 0) (tsc a2 n (chiT n (sh S))) (chiT n (sh S))) =
        cond (S 0) (zero n, deltaT n (sh S) (pw (n + 1))) (deltaT n (sh S) (pw (n + 1)), zero n)
      rw [h]
      show (tadd n (W n (chiT n (sh S))) (W n (tsc a2 n (chiT n (sh S)))),
          tadd n (W n (chiT n (sh S))) (tsc a2 n (W n (tsc a2 n (chiT n (sh S)))))) =
        (zero n, deltaT n (sh S) (zmul a2 (pw n)))
      rw [W_sc, tadd_self, tadd_neg2, ih, sc_delta]

theorem nz_add : forall (n : Nat) (t u : Tab n), nz n (tadd n t u) <= nz n t + nz n u
  | 0, a, b => z_nzadd a b
  | n + 1, (a, b), (c, d) => by
    show nz n (tadd n a c) + nz n (tadd n b d) <= nz n a + nz n b + (nz n c + nz n d)
    have e : nz n a + nz n b + (nz n c + nz n d) = (nz n a + nz n c) + (nz n b + nz n d) := by
      generalize nz n a = p; generalize nz n b = q; generalize nz n c = r; generalize nz n d = s; lib_nat
    rw [e]
    exact Nat.add_le_add (nz_add n a c) (nz_add n b d)

theorem nz_sc (c : Z3) : forall (n : Nat) (t : Tab n), nz n (tsc c n t) <= nz n t
  | 0, a => z_nzsc c a
  | n + 1, (a, b) => Nat.add_le_add (nz_sc c n a) (nz_sc c n b)

theorem nz_zero : forall n : Nat, nz n (zero n) = 0
  | 0 => rfl
  | n + 1 => by show nz n (zero n) + nz n (zero n) = 0; rw [nz_zero n]

theorem nz_delta : forall (n : Nat) (S : Nat -> Bool) (c : Z3), nz n (deltaT n S c) <= 1
  | 0, _, c => by cases c <;> (first | exact Nat.le_refl _ | exact Nat.zero_le _)
  | n + 1, S, c => by
    cases h : S 0 with
    | false =>
      show nz (n + 1) (cond (S 0) (zero n, deltaT n (sh S) c) (deltaT n (sh S) c, zero n)) <= 1
      rw [h]
      show nz n (deltaT n (sh S) c) + nz n (zero n) <= 1
      rw [nz_zero]; exact nz_delta n (sh S) c
    | true =>
      show nz (n + 1) (cond (S 0) (zero n, deltaT n (sh S) c) (deltaT n (sh S) c, zero n)) <= 1
      rw [h]
      show nz n (zero n) + nz n (deltaT n (sh S) c) <= 1
      rw [nz_zero, Nat.zero_add]; exact nz_delta n (sh S) c

/-- A sum of scaled characters. -/
def sumChi (n : Nat) : List (Prod Z3 (Nat -> Bool)) -> Tab n
  | [] => zero n
  | p :: L => tadd n (tsc p.1 n (chiT n p.2)) (sumChi n L)

theorem W_zero : forall n : Nat, W n (zero n) = zero n
  | 0 => rfl
  | n + 1 => by
    show (tadd n (W n (zero n)) (W n (zero n)), tadd n (W n (zero n)) (tsc a2 n (W n (zero n)))) = (zero n, zero n)
    rw [W_zero n, tadd_self, tadd_dbl, sc_zero]

/-- **A sum of r characters has a transform with at most r nonzero entries.** -/
theorem nz_sum (n : Nat) : forall L : List (Prod Z3 (Nat -> Bool)), nz n (W n (sumChi n L)) <= L.length
  | [] => by show nz n (W n (zero n)) <= 0; rw [W_zero, nz_zero]; exact Nat.le_refl 0
  | p :: L => by
    show nz n (W n (tadd n (tsc p.1 n (chiT n p.2)) (sumChi n L))) <= L.length + 1
    rw [W_add, W_sc, W_chi, sc_delta]
    have h1 := nz_add n (deltaT n p.2 (zmul p.1 (pw n))) (W n (sumChi n L))
    have h2 := Nat.add_le_add (nz_delta n p.2 (zmul p.1 (pw n))) (nz_sum n L)
    have h3 := Nat.le_trans h1 h2
    rw [Nat.add_comm 1] at h3
    exact h3

/-- The AND table: 1 exactly when all n bits are 1. -/
def andT : (n : Nat) -> Tab n
  | 0 => a1
  | n + 1 => (zero n, andT n)

theorem nz_neg : forall (n : Nat) (t : Tab n), nz n (tsc a2 n t) = nz n t
  | 0, a => z_nz2 a
  | n + 1, (a, b) => by show nz n (tsc a2 n a) + nz n (tsc a2 n b) = nz n a + nz n b; rw [nz_neg n a, nz_neg n b]

theorem zero_add' : forall (n : Nat) (t : Tab n), tadd n (zero n) t = t
  | 0, _ => rfl
  | n + 1, (a, b) => by show (tadd n (zero n) a, tadd n (zero n) b) = (a, b); rw [zero_add' n a, zero_add' n b]

/-- **The AND table has 2^n nonzero Walsh coefficients.** -/
theorem nz_and : forall n : Nat, nz n (W n (andT n)) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show nz n (tadd n (W n (zero n)) (W n (andT n))) + nz n (tadd n (W n (zero n)) (tsc a2 n (W n (andT n)))) = 2 ^ (n + 1)
    rw [W_zero, zero_add', zero_add', nz_neg, nz_and n, Nat.pow_succ, Nat.mul_two]

/-- **AND_n is no sum of fewer than 2^n characters over F_3.** -/
theorem and_rank (n : Nat) (L : List (Prod Z3 (Nat -> Bool))) (h : sumChi n L = andT n) : 2 ^ n <= L.length := by
  have e := nz_sum n L
  rw [h, nz_and] at e
  exact e

end Found.Pnp2466

#print axioms Found.Pnp2466.z_add4
#print axioms Found.Pnp2466.z_sub4
#print axioms Found.Pnp2466.z_sc2
#print axioms Found.Pnp2466.z_mul_comm
#print axioms Found.Pnp2466.z_mul_assoc
#print axioms Found.Pnp2466.z_dbl
#print axioms Found.Pnp2466.z_self
#print axioms Found.Pnp2466.z_neg
#print axioms Found.Pnp2466.z_neg2
#print axioms Found.Pnp2466.z_nz2
#print axioms Found.Pnp2466.z_nzadd
#print axioms Found.Pnp2466.z_nzsc
#print axioms Found.Pnp2466.tadd_dbl
#print axioms Found.Pnp2466.tadd_self
#print axioms Found.Pnp2466.tadd_neg
#print axioms Found.Pnp2466.tadd_neg2
#print axioms Found.Pnp2466.tsc_add
#print axioms Found.Pnp2466.tsc_tsc
#print axioms Found.Pnp2466.tadd4
#print axioms Found.Pnp2466.tsub4
#print axioms Found.Pnp2466.tsc_comm2
#print axioms Found.Pnp2466.W_add
#print axioms Found.Pnp2466.W_sc
#print axioms Found.Pnp2466.sc_zero
#print axioms Found.Pnp2466.sc_delta
#print axioms Found.Pnp2466.W_chi
#print axioms Found.Pnp2466.nz_add
#print axioms Found.Pnp2466.nz_sc
#print axioms Found.Pnp2466.nz_zero
#print axioms Found.Pnp2466.nz_delta
#print axioms Found.Pnp2466.W_zero
#print axioms Found.Pnp2466.nz_sum
#print axioms Found.Pnp2466.nz_neg
#print axioms Found.Pnp2466.zero_add'
#print axioms Found.Pnp2466.nz_and
#print axioms Found.Pnp2466.and_rank
