/-
  T118, Bishop's reals with arithmetic, part 1. found/Bishop2 — regular
  sequences of rationals with a modulus constant (Bishop–Bridges):
  x_n = a_n / (b_n + 1) with |x_m − x_n| ≤ C (1/(m+1) + 1/(n+1)), all
  inequalities cross-multiplied into integers (LE' and Bnd of
  found/Bishop, ring identities by lib_int).  The reals of found/Bishop
  (numerators over n+1, C = 1) embed.  Sums are exact: the moduli add.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Bishop

namespace Found

namespace Bishop2

open Bishop

def D (b : Nat → Nat) (n : Nat) : Int := Int.ofNat (b n + 1)

structure R where
  a : Nat → Int
  b : Nat → Nat
  C : Nat
  reg : ∀ m n, Bnd ((a m * D b n - a n * D b m) * N m * N n) (Int.ofNat C * (N m + N n) * D b m * D b n)

theorem bnd_add {a a' c c' : Int} (h : Bnd a c) (h' : Bnd a' c') : Bnd (a + a') (c + c') :=
  ⟨le_eq (by lib_int) (le_add' h.1 h'.1), le_add' h.2 h'.2⟩

theorem bnd_mul {a c : Int} (h : Bnd a c) (k : Nat) : Bnd (a * Int.ofNat k) (c * Int.ofNat k) :=
  ⟨le_eq (by lib_int) (le_mulN k h.1), le_mulN k h.2⟩

theorem bnd_eq2 {a a' c c' : Int} (ea : a = a') (ec : c = c') (h : Bnd a c) : Bnd a' c' := ea ▸ ec ▸ h

/-- the reals of found/Bishop embed (denominator n + 1, modulus 1) -/
def ofReal (x : Real) : R where
  a := x.p
  b := fun n => n
  C := 1
  reg m n := bnd_eq2 (by show _ = (x.p m * N n - x.p n * N m) * N m * N n; rfl)
    (by show (N m + N n) * N m * N n = (1 : Int) * (N m + N n) * N m * N n; lib_int)
    (bnd_mul (bnd_mul (x.reg m n) (m + 1)) (n + 1))

/-- the sum: x_n + y_n, moduli added -/
def add (x y : R) : R where
  a := fun n => x.a n * D y.b n + y.a n * D x.b n
  b := fun n => x.b n * y.b n + x.b n + y.b n
  C := x.C + y.C
  reg m n := by
    have hx := bnd_mul (bnd_mul (x.reg m n) (y.b m + 1)) (y.b n + 1)
    have hy := bnd_mul (bnd_mul (y.reg m n) (x.b m + 1)) (x.b n + 1)
    have hD : ∀ k, D (fun n => x.b n * y.b n + x.b n + y.b n) k = D x.b k * D y.b k := fun k => by
      show Int.ofNat (x.b k * y.b k + x.b k + y.b k + 1) = Int.ofNat (x.b k + 1) * Int.ofNat (y.b k + 1)
      show Int.ofNat (x.b k) * Int.ofNat (y.b k) + Int.ofNat (x.b k) + Int.ofNat (y.b k) + 1 =
        (Int.ofNat (x.b k) + 1) * (Int.ofNat (y.b k) + 1)
      lib_int
    rw [hD m, hD n]
    refine bnd_eq2 ?_ ?_ (bnd_add hx hy)
    · show (x.a m * D x.b n - x.a n * D x.b m) * N m * N n * D y.b m * D y.b n +
          (y.a m * D y.b n - y.a n * D y.b m) * N m * N n * D x.b m * D x.b n = _
      lib_int
    · show Int.ofNat x.C * (N m + N n) * D x.b m * D x.b n * D y.b m * D y.b n +
          Int.ofNat y.C * (N m + N n) * D y.b m * D y.b n * D x.b m * D x.b n = _
      show _ = (Int.ofNat x.C + Int.ofNat y.C) * (N m + N n) * (D x.b m * D y.b m) * (D x.b n * D y.b n)
      lib_int

/-- equivalence: |x_n − y_n| ≤ (C_x + C_y) / (n + 1) -/
def Eqv (x y : R) : Prop :=
  ∀ n, Bnd ((x.a n * D y.b n - y.a n * D x.b n) * N n) ((Int.ofNat x.C + Int.ofNat y.C) * D x.b n * D y.b n)

theorem bnd_zero (k : Nat) : Bnd 0 (Int.ofNat k) :=
  ⟨⟨k, by show (0 : Int) = -Int.ofNat k + Int.ofNat k; lib_int⟩, ⟨k, by show Int.ofNat k = 0 + Int.ofNat k; lib_int⟩⟩

theorem eqv_refl (x : R) : Eqv x x := fun n =>
  bnd_eq2 (by lib_int) (show Int.ofNat ((x.C + x.C) * (x.b n + 1) * (x.b n + 1)) = _ from rfl)
    (bnd_zero ((x.C + x.C) * (x.b n + 1) * (x.b n + 1)))

theorem eqv_symm {x y : R} (h : Eqv x y) : Eqv y x := fun n =>
  bnd_eq2 (by lib_int) (by lib_int) (bnd_neg (h n))

/-! ## equality as eventual closeness -/

/-- cancel a positive natural factor in an integer inequality -/
theorem le_cancel {a b : Int} (k : Nat) (h : LE' (a * Int.ofNat (k + 1)) (b * Int.ofNat (k + 1))) : LE' a b :=
  match h with
  | ⟨j, e⟩ => by
    have hd : (b - a) * Int.ofNat (k + 1) = Int.ofNat j := by
      have : b * Int.ofNat (k + 1) - a * Int.ofNat (k + 1) = Int.ofNat j := by rw [e]; lib_int
      rw [← this]; lib_int
    have hb : b = a + (b - a) := by lib_int
    generalize b - a = d at hd hb
    cases d with
    | ofNat t => exact ⟨t, hb⟩
    | negSucc t =>
      exfalso
      have e2 : Int.negSucc t * Int.ofNat (k + 1) = Int.negSucc (t * (k + 1) + k) := by
        show -Int.ofNat (t + 1) * Int.ofNat (k + 1) = -Int.ofNat (t * (k + 1) + k + 1)
        show -Int.ofNat (t + 1) * Int.ofNat (k + 1) = -(Int.ofNat t * Int.ofNat (k + 1) + Int.ofNat k + 1)
        show -(Int.ofNat t + 1) * (Int.ofNat k + 1) = -(Int.ofNat t * (Int.ofNat k + 1) + Int.ofNat k + 1)
        lib_int
      rw [e2] at hd
      exact Int.noConfusion hd

theorem bnd_cancel {a c : Int} (k : Nat) (h : Bnd (a * Int.ofNat (k + 1)) (c * Int.ofNat (k + 1))) : Bnd a c :=
  ⟨le_cancel k (le_eq (by lib_int) h.1), le_cancel k h.2⟩

/-- x and y are equal: for every k, eventually |x_n − y_n| ≤ 1/(k+1) -/
def EqC (x y : R) : Prop :=
  ∀ k, ∃ M, ∀ n, M ≤ n → Bnd ((x.a n * D y.b n - y.a n * D x.b n) * N k) (D x.b n * D y.b n)

theorem eqC_refl (x : R) : EqC x x := fun _ => ⟨0, fun n _ =>
  bnd_eq2 (by lib_int) (show Int.ofNat ((x.b n + 1) * (x.b n + 1)) = _ from rfl) (bnd_zero _)⟩

theorem eqC_symm {x y : R} (h : EqC x y) : EqC y x := fun k => match h k with
  | ⟨M, hM⟩ => ⟨M, fun n hn => bnd_eq2 (by lib_int) (by lib_int) (bnd_neg (hM n hn))⟩

theorem le_max_l (a b : Nat) : a ≤ a + b := Nat.le_add_right a b
theorem le_max_r (a b : Nat) : b ≤ a + b := Nat.le_add_left b a

theorem eqC_trans {x y z : R} (h1 : EqC x y) (h2 : EqC y z) : EqC x z := fun k =>
  match h1 (2 * k + 1), h2 (2 * k + 1) with
  | ⟨M1, hM1⟩, ⟨M2, hM2⟩ => ⟨M1 + M2, fun n hn => by
      have b1 := bnd_mul (hM1 n (Nat.le_trans (le_max_l M1 M2) hn)) (z.b n + 1)
      have b2 := bnd_mul (hM2 n (Nat.le_trans (le_max_r M1 M2) hn)) (x.b n + 1)
      have s := bnd_add b1 b2
      apply bnd_cancel (2 * y.b n + 1)
      refine bnd_eq2 ?_ ?_ s
      · show (x.a n * D y.b n - y.a n * D x.b n) * N (2 * k + 1) * D z.b n +
            (y.a n * D z.b n - z.a n * D y.b n) * N (2 * k + 1) * D x.b n =
          (x.a n * D z.b n - z.a n * D x.b n) * N k * Int.ofNat (2 * y.b n + 1 + 1)
        show (x.a n * D y.b n - y.a n * D x.b n) * (2 * N k) * D z.b n +
            (y.a n * D z.b n - z.a n * D y.b n) * (2 * N k) * D x.b n =
          (x.a n * D z.b n - z.a n * D x.b n) * N k * (2 * D y.b n)
        lib_int
      · show D x.b n * D y.b n * D z.b n + D y.b n * D z.b n * D x.b n = D x.b n * D z.b n * (2 * D y.b n)
        lib_int⟩

theorem D_add (x y : R) (k : Nat) : D (add x y).b k = D x.b k * D y.b k := by
  show Int.ofNat (x.b k * y.b k + x.b k + y.b k + 1) = Int.ofNat (x.b k + 1) * Int.ofNat (y.b k + 1)
  show Int.ofNat (x.b k) * Int.ofNat (y.b k) + Int.ofNat (x.b k) + Int.ofNat (y.b k) + 1 =
    (Int.ofNat (x.b k) + 1) * (Int.ofNat (y.b k) + 1)
  lib_int

/-- the sum respects equality -/
theorem add_resp {x x' y y' : R} (hx : EqC x x') (hy : EqC y y') : EqC (add x y) (add x' y') := fun k =>
  match hx (2 * k + 1), hy (2 * k + 1) with
  | ⟨M1, hM1⟩, ⟨M2, hM2⟩ => ⟨M1 + M2, fun n hn => by
      have b1 := bnd_mul (bnd_mul (hM1 n (Nat.le_trans (le_max_l M1 M2) hn)) (y.b n + 1)) (y'.b n + 1)
      have b2 := bnd_mul (bnd_mul (hM2 n (Nat.le_trans (le_max_r M1 M2) hn)) (x.b n + 1)) (x'.b n + 1)
      have s := bnd_add b1 b2
      apply bnd_cancel 1
      rw [D_add, D_add]
      refine bnd_eq2 ?_ ?_ s
      · show (x.a n * D x'.b n - x'.a n * D x.b n) * N (2 * k + 1) * D y.b n * D y'.b n +
            (y.a n * D y'.b n - y'.a n * D y.b n) * N (2 * k + 1) * D x.b n * D x'.b n =
          ((x.a n * D y.b n + y.a n * D x.b n) * (D x'.b n * D y'.b n) -
            (x'.a n * D y'.b n + y'.a n * D x'.b n) * (D x.b n * D y.b n)) * N k * Int.ofNat (1 + 1)
        show (x.a n * D x'.b n - x'.a n * D x.b n) * (2 * N k) * D y.b n * D y'.b n +
            (y.a n * D y'.b n - y'.a n * D y.b n) * (2 * N k) * D x.b n * D x'.b n =
          ((x.a n * D y.b n + y.a n * D x.b n) * (D x'.b n * D y'.b n) -
            (x'.a n * D y'.b n + y'.a n * D x'.b n) * (D x.b n * D y.b n)) * N k * 2
        lib_int
      · show D x.b n * D x'.b n * D y.b n * D y'.b n + D y.b n * D y'.b n * D x.b n * D x'.b n =
          D x.b n * D y.b n * (D x'.b n * D y'.b n) * 2
        lib_int⟩

/-! ## bounds and products -/

theorem bnd_natAbs (a : Int) : Bnd a (Int.ofNat a.natAbs) := by
  cases a with
  | ofNat t => exact ⟨⟨t + t, by show Int.ofNat t = -Int.ofNat t + Int.ofNat (t + t); show Int.ofNat t = -Int.ofNat t + (Int.ofNat t + Int.ofNat t); lib_int⟩,
      ⟨0, by show Int.ofNat t = Int.ofNat t + 0; lib_int⟩⟩
  | negSucc t => exact ⟨⟨0, by show Int.negSucc t = -Int.ofNat (t + 1) + 0; show -Int.ofNat (t + 1) = -Int.ofNat (t + 1) + 0; lib_int⟩,
      ⟨t + 1 + (t + 1), (by
        show Int.ofNat (t + 1) = -Int.ofNat (t + 1) + (Int.ofNat (t + 1) + Int.ofNat (t + 1))
        lib_int)⟩⟩

/-- product of two bounded quantities -/
theorem bnd_mul2 {A B : Int} {c e : Nat} (hA : Bnd A (Int.ofNat c)) (hB : Bnd B (Int.ofNat e)) :
    Bnd (A * B) (Int.ofNat c * Int.ofNat e) := by
  cases B with
  | ofNat t =>
    have h1 := le_mulN t hA.1
    have h2 := le_mulN t hA.2
    have he : LE' (Int.ofNat c * Int.ofNat t) (Int.ofNat c * Int.ofNat e) :=
      le_eq (by lib_int) (le_eq' (le_mulN c hB.2) (by lib_int))
    exact ⟨le_trans' (le_eq' (le_neg' he) (by lib_int)) (le_eq' h1 rfl), le_trans' h2 he⟩
  | negSucc t =>
    have hB' : LE' (Int.ofNat (t + 1)) (Int.ofNat e) := le_eq (by show Int.ofNat (t + 1) = -Int.negSucc t; rfl) (le_eq' (le_neg' hB.1) (by lib_int))
    have h1 := le_mulN (t + 1) hA.1
    have h2 := le_mulN (t + 1) hA.2
    have he : LE' (Int.ofNat c * Int.ofNat (t + 1)) (Int.ofNat c * Int.ofNat e) :=
      le_eq (by lib_int) (le_eq' (le_mulN c hB') (by lib_int))
    have eB : A * Int.negSucc t = -(A * Int.ofNat (t + 1)) := by
      show A * -Int.ofNat (t + 1) = -(A * Int.ofNat (t + 1)); lib_int
    rw [eB]
    exact ⟨le_neg' (le_trans' h2 he), le_trans' (le_eq' (le_neg' h1) (by lib_int)) he⟩

theorem bnd_weaken {a c c' : Int} (h : Bnd a c) (hc : LE' c c') : Bnd a c' :=
  ⟨le_trans' (le_neg' hc) h.1, le_trans' h.2 hc⟩

/-- divide by a positive factor when the bound is a natural number -/
theorem bnd_div {A : Int} {c d : Nat} (h : Bnd (A * Int.ofNat (d + 1)) (Int.ofNat c)) : Bnd A (Int.ofNat c) := by
  cases A with
  | ofNat t =>
    have up : LE' (Int.ofNat t) (Int.ofNat t * Int.ofNat (d + 1)) := ⟨t * d, (by
      show Int.ofNat t * (Int.ofNat d + 1) = Int.ofNat t + Int.ofNat t * Int.ofNat d
      lib_int)⟩
    exact ⟨⟨c + t, (by show Int.ofNat t = -Int.ofNat c + (Int.ofNat c + Int.ofNat t); lib_int)⟩, le_trans' up h.2⟩
  | negSucc t =>
    have dn : LE' (Int.negSucc t * Int.ofNat (d + 1)) (Int.negSucc t) := ⟨t * d + d, (by
      show -(Int.ofNat t + 1) = -(Int.ofNat t + 1) * (Int.ofNat d + 1) + (Int.ofNat t * Int.ofNat d + Int.ofNat d)
      lib_int)⟩
    exact ⟨le_trans' h.1 dn, ⟨c + t + 1, (by
      show Int.ofNat c = -(Int.ofNat t + 1) + (Int.ofNat c + Int.ofNat t + 1)
      lib_int)⟩⟩

/-- a bound for all terms: |x_n| ≤ K -/
def K (x : R) : Nat := (x.a 0).natAbs + 2 * x.C * (x.b 0 + 1)

theorem bound (x : R) (n : Nat) : Bnd (x.a n) (Int.ofNat (K x * (x.b n + 1))) := by
  have r := x.reg n 0
  have w : LE' (Int.ofNat x.C * (N n + N 0) * D x.b n * D x.b 0)
      ((2 * Int.ofNat x.C * D x.b n * D x.b 0) * N n) := ⟨x.C * n * (x.b n + 1) * (x.b 0 + 1), (by
    show 2 * Int.ofNat x.C * Int.ofNat (x.b n + 1) * Int.ofNat (x.b 0 + 1) * Int.ofNat (n + 1) =
      Int.ofNat x.C * (Int.ofNat (n + 1) + Int.ofNat (0 + 1)) * Int.ofNat (x.b n + 1) * Int.ofNat (x.b 0 + 1) +
        Int.ofNat x.C * Int.ofNat n * Int.ofNat (x.b n + 1) * Int.ofNat (x.b 0 + 1)
    show 2 * Int.ofNat x.C * (Int.ofNat (x.b n) + 1) * (Int.ofNat (x.b 0) + 1) * (Int.ofNat n + 1) =
      Int.ofNat x.C * ((Int.ofNat n + 1) + 1) * (Int.ofNat (x.b n) + 1) * (Int.ofNat (x.b 0) + 1) +
        Int.ofNat x.C * Int.ofNat n * (Int.ofNat (x.b n) + 1) * (Int.ofNat (x.b 0) + 1)
    lib_int)⟩
  have r1 := bnd_weaken r w
  have r2 : Bnd (x.a n * D x.b 0 - x.a 0 * D x.b n) (2 * Int.ofNat x.C * D x.b n * D x.b 0) :=
    bnd_cancel n (bnd_eq2 (by show _ = (x.a n * D x.b 0 - x.a 0 * D x.b n) * N n; show _ * N n * (1 : Int) = _; lib_int)
      rfl r1)
  have r3 := bnd_add r2 (bnd_mul (bnd_natAbs (x.a 0)) (x.b n + 1))
  have r4 : Bnd (x.a n * Int.ofNat (x.b 0 + 1)) (Int.ofNat (K x * (x.b n + 1))) := bnd_eq2 (by
      show x.a n * D x.b 0 - x.a 0 * D x.b n + x.a 0 * Int.ofNat (x.b n + 1) = x.a n * D x.b 0
      show x.a n * D x.b 0 - x.a 0 * D x.b n + x.a 0 * D x.b n = x.a n * D x.b 0
      lib_int) (by
      show 2 * Int.ofNat x.C * Int.ofNat (x.b n + 1) * Int.ofNat (x.b 0 + 1) +
          Int.ofNat (x.a 0).natAbs * Int.ofNat (x.b n + 1) =
        (Int.ofNat (x.a 0).natAbs + 2 * Int.ofNat x.C * Int.ofNat (x.b 0 + 1)) * Int.ofNat (x.b n + 1)
      lib_int) r3
  exact bnd_div r4

/-- the product: x_n y_n, modulus K_x C_y + K_y C_x -/
def mul (x y : R) : R where
  a := fun n => x.a n * y.a n
  b := fun n => x.b n * y.b n + x.b n + y.b n
  C := K x * y.C + K y * x.C
  reg m n := by
    have hD : ∀ k, D (fun n => x.b n * y.b n + x.b n + y.b n) k = D x.b k * D y.b k := fun k => by
      show Int.ofNat (x.b k * y.b k + x.b k + y.b k + 1) = Int.ofNat (x.b k + 1) * Int.ofNat (y.b k + 1)
      show Int.ofNat (x.b k) * Int.ofNat (y.b k) + Int.ofNat (x.b k) + Int.ofNat (y.b k) + 1 =
        (Int.ofNat (x.b k) + 1) * (Int.ofNat (y.b k) + 1)
      lib_int
    rw [hD m, hD n]
    -- the two factors
    have f1 : Bnd (x.a m * D x.b n) (Int.ofNat (K x * (x.b m + 1) * (x.b n + 1))) := bnd_mul (bound x m) (x.b n + 1)
    have g1 : Bnd ((y.a m * D y.b n - y.a n * D y.b m) * N m * N n)
        (Int.ofNat (y.C * ((m + 1) + (n + 1)) * (y.b m + 1) * (y.b n + 1))) := y.reg m n
    have f2 : Bnd (y.a n * D y.b m) (Int.ofNat (K y * (y.b n + 1) * (y.b m + 1))) := bnd_mul (bound y n) (y.b m + 1)
    have g2 : Bnd ((x.a m * D x.b n - x.a n * D x.b m) * N m * N n)
        (Int.ofNat (x.C * ((m + 1) + (n + 1)) * (x.b m + 1) * (x.b n + 1))) := x.reg m n
    have t := bnd_add (bnd_mul2 f1 g1) (bnd_mul2 f2 g2)
    refine bnd_eq2 ?_ ?_ t
    · show x.a m * D x.b n * ((y.a m * D y.b n - y.a n * D y.b m) * N m * N n) +
          y.a n * D y.b m * ((x.a m * D x.b n - x.a n * D x.b m) * N m * N n) =
        (x.a m * y.a m * (D x.b n * D y.b n) - x.a n * y.a n * (D x.b m * D y.b m)) * N m * N n
      lib_int
    · show Int.ofNat (K x) * D x.b m * D x.b n * (Int.ofNat y.C * (N m + N n) * D y.b m * D y.b n) +
          Int.ofNat (K y) * D y.b n * D y.b m * (Int.ofNat x.C * (N m + N n) * D x.b m * D x.b n) =
        (Int.ofNat (K x) * Int.ofNat y.C + Int.ofNat (K y) * Int.ofNat x.C) * (N m + N n) *
          (D x.b m * D y.b m) * (D x.b n * D y.b n)
      lib_int

theorem D_mul (x y : R) (k : Nat) : D (mul x y).b k = D x.b k * D y.b k := D_add x y k

/-- the product respects equality -/
theorem mul_resp {x x' y y' : R} (hx : EqC x x') (hy : EqC y y') : EqC (mul x y) (mul x' y') := fun k =>
  match hx ((K x + K y' + 1) * k + (K x + K y')), hy ((K x + K y' + 1) * k + (K x + K y')) with
  | ⟨M1, hM1⟩, ⟨M2, hM2⟩ => ⟨M1 + M2, fun n hn => by
      have ex := hM1 n (Nat.le_trans (le_max_l M1 M2) hn)
      have ey := hM2 n (Nat.le_trans (le_max_r M1 M2) hn)
      have f1 : Bnd (x.a n * D x'.b n) (Int.ofNat (K x * (x.b n + 1) * (x'.b n + 1))) := bnd_mul (bound x n) (x'.b n + 1)
      have f2 : Bnd (y'.a n * D y.b n) (Int.ofNat (K y' * (y'.b n + 1) * (y.b n + 1))) := bnd_mul (bound y' n) (y.b n + 1)
      have g1 : Bnd ((y.a n * D y'.b n - y'.a n * D y.b n) * N ((K x + K y' + 1) * k + (K x + K y')))
          (Int.ofNat ((y.b n + 1) * (y'.b n + 1))) := ey
      have g2 : Bnd ((x.a n * D x'.b n - x'.a n * D x.b n) * N ((K x + K y' + 1) * k + (K x + K y')))
          (Int.ofNat ((x.b n + 1) * (x'.b n + 1))) := ex
      have t := bnd_add (bnd_mul2 f1 g1) (bnd_mul2 f2 g2)
      have w : LE' (Int.ofNat (K x) * D x.b n * D x'.b n * (D y.b n * D y'.b n) +
            Int.ofNat (K y') * D y'.b n * D y.b n * (D x.b n * D x'.b n))
          (D x.b n * D y.b n * (D x'.b n * D y'.b n) * Int.ofNat (K x + K y' + 1)) :=
        ⟨(x.b n + 1) * (y.b n + 1) * (x'.b n + 1) * (y'.b n + 1), (by
          show D x.b n * D y.b n * (D x'.b n * D y'.b n) * (Int.ofNat (K x) + Int.ofNat (K y') + 1) =
            Int.ofNat (K x) * D x.b n * D x'.b n * (D y.b n * D y'.b n) +
              Int.ofNat (K y') * D y'.b n * D y.b n * (D x.b n * D x'.b n) +
              D x.b n * D y.b n * D x'.b n * D y'.b n
          lib_int)⟩
      have t2 := bnd_weaken t w
      apply bnd_cancel (K x + K y')
      rw [D_mul, D_mul]
      refine bnd_eq2 ?_ rfl t2
      show x.a n * D x'.b n * ((y.a n * D y'.b n - y'.a n * D y.b n) * (Int.ofNat (K x + K y' + 1) * N k)) +
          y'.a n * D y.b n * ((x.a n * D x'.b n - x'.a n * D x.b n) * (Int.ofNat (K x + K y' + 1) * N k)) =
        (x.a n * y.a n * (D x'.b n * D y'.b n) - x'.a n * y'.a n * (D x.b n * D y.b n)) * N k *
          Int.ofNat (K x + K y' + 1)
      lib_int⟩

end Bishop2

end Found

#print axioms Found.Bishop2.ofReal
#print axioms Found.Bishop2.add
#print axioms Found.Bishop2.eqv_refl
#print axioms Found.Bishop2.eqv_symm
#print axioms Found.Bishop2.le_cancel
#print axioms Found.Bishop2.eqC_trans
#print axioms Found.Bishop2.add_resp
#print axioms Found.Bishop2.bnd_mul2
#print axioms Found.Bishop2.bnd_div
#print axioms Found.Bishop2.bound
#print axioms Found.Bishop2.mul
#print axioms Found.Bishop2.mul_resp
#print axioms Found.Bishop2.bnd_add
#print axioms Found.Bishop2.bnd_mul
#print axioms Found.Bishop2.bnd_eq2
#print axioms Found.Bishop2.bnd_zero
#print axioms Found.Bishop2.bnd_cancel
#print axioms Found.Bishop2.eqC_refl
#print axioms Found.Bishop2.eqC_symm
#print axioms Found.Bishop2.le_max_l
#print axioms Found.Bishop2.le_max_r
#print axioms Found.Bishop2.D_add
#print axioms Found.Bishop2.bnd_natAbs
#print axioms Found.Bishop2.bnd_weaken
#print axioms Found.Bishop2.D_mul
