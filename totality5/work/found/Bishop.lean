/-
  T118. found/Bishop — Bishop's constructive reals as a point: the setoid
  coordinate applied to regular sequences.
  * x is a sequence of integers p n read as p n / (n+1), regular:
      |p m (n+1) − p n (m+1)| ≤ (m+1) + (n+1)   (Bishop: |x_m − x_n| ≤ 1/m + 1/n);
  * x ≈ y  :⟺  ∀ n, |p n − q n| ≤ 2   (|x_n − y_n| ≤ 2/n);
  * ≈ is an equivalence (transitivity by Bishop's argument: for every m,
    |x_n − z_n|·(m+1) ≤ 2(m+1) + 6(n+1), then an Archimedean step);
  * negation and the integers embed, respecting ≈.
  Order is ∃k, b = a + k (no core Int order lemmas: they use propext);
  ring identities by lib_int (lib_shared). Arithmetic of sums/products and
  the approximate intermediate value theorem are the continuation (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import lib.IntRing

namespace Found

namespace Bishop

def LE' (a b : Int) : Prop := ∃ k : Nat, b = a + Int.ofNat k

theorem le_refl' (a : Int) : LE' a a := ⟨0, by show a = a + 0; lib_int⟩

theorem le_trans' {a b c : Int} (h1 : LE' a b) (h2 : LE' b c) : LE' a c :=
  match h1, h2 with
  | ⟨k, e1⟩, ⟨l, e2⟩ => ⟨k + l, by
      rw [e2, e1]
      show a + Int.ofNat k + Int.ofNat l = a + (Int.ofNat k + Int.ofNat l)
      lib_int⟩

theorem le_add' {a b c d : Int} (h1 : LE' a b) (h2 : LE' c d) : LE' (a + c) (b + d) :=
  match h1, h2 with
  | ⟨k, e1⟩, ⟨l, e2⟩ => ⟨k + l, by
      rw [e1, e2]
      show a + Int.ofNat k + (c + Int.ofNat l) = a + c + (Int.ofNat k + Int.ofNat l)
      lib_int⟩

theorem le_mulN {a b : Int} (m : Nat) (h : LE' a b) : LE' (a * Int.ofNat m) (b * Int.ofNat m) :=
  match h with
  | ⟨k, e⟩ => ⟨k * m, by
      rw [e]
      show (a + Int.ofNat k) * Int.ofNat m = a * Int.ofNat m + Int.ofNat k * Int.ofNat m
      lib_int⟩

theorem le_neg' {a b : Int} (h : LE' a b) : LE' (-b) (-a) :=
  match h with
  | ⟨k, e⟩ => ⟨k, by rw [e]; lib_int⟩

theorem le_eq {a b c : Int} (e : a = b) (h : LE' b c) : LE' a c := e ▸ h
theorem le_eq' {a b c : Int} (h : LE' a b) (e : b = c) : LE' a c := e ▸ h

/-- |a| ≤ c -/
def Bnd (a c : Int) : Prop := LE' (-c) a ∧ LE' a c

theorem bnd_neg {a c : Int} (h : Bnd a c) : Bnd (-a) c :=
  ⟨le_neg' h.2, le_eq' (le_neg' h.1) (by lib_int)⟩

theorem bnd_eq {a b c : Int} (e : a = b) (h : Bnd b c) : Bnd a c := e ▸ h

def N (n : Nat) : Int := Int.ofNat (n + 1)

structure Real where
  p : Nat → Int
  reg : ∀ m n, Bnd (p m * N n - p n * N m) (N m + N n)

def Eqv (x y : Real) : Prop := ∀ n, Bnd (x.p n - y.p n) 2

theorem eqv_refl (x : Real) : Eqv x x := fun n =>
  ⟨⟨2, by show x.p n - x.p n = -2 + 2; lib_int⟩, ⟨2, by show (2 : Int) = x.p n - x.p n + 2; lib_int⟩⟩

theorem eqv_symm {x y : Real} (h : Eqv x y) : Eqv y x := fun n =>
  match bnd_neg (h n) with
  | ⟨h1, h2⟩ => ⟨le_eq' h1 (by lib_int), le_eq (by lib_int) h2⟩

/-- the four-term estimate: (x_n − z_n)(m+1) ≤ 2(m+1) + 6(n+1) -/
theorem four_upper {x y z : Real} (h1 : Eqv x y) (h2 : Eqv y z) (n m : Nat) :
    LE' ((x.p n - z.p n) * N m) (2 * N m + 6 * N n) := by
  have a1 : LE' (-(x.p m * N n - x.p n * N m)) (N m + N n) := le_neg' (x.reg m n).1 |> fun h => le_eq' h (by lib_int)
  have a2 : LE' ((x.p m - y.p m) * N n) (2 * N n) := le_mulN (n + 1) (h1 m).2
  have a3 : LE' ((y.p m - z.p m) * N n) (2 * N n) := le_mulN (n + 1) (h2 m).2
  have a4 : LE' (z.p m * N n - z.p n * N m) (N m + N n) := (z.reg m n).2
  have s := le_add' (le_add' (le_add' a1 a2) a3) a4
  exact le_eq (by lib_int) (le_eq' s (by lib_int))

/-- Archimedean step: if d(m+1) ≤ 2(m+1) + c for all m then d ≤ 2 -/
theorem arch (d : Int) (c : Nat) (h : ∀ m : Nat, LE' (d * N m) (2 * N m + Int.ofNat c)) : LE' d 2 := by
  have hd : d = 2 + (d - 2) := by lib_int
  generalize he : d - 2 = e at hd
  cases e with
  | ofNat k =>
    cases k with
    | zero => exact ⟨0, by rw [hd]; show (2 : Int) = 2 + 0 + 0; lib_int⟩
    | succ k =>
      exfalso
      match h c with
      | ⟨j, ej⟩ =>
        have e2 : Int.ofNat (2 * (c + 1) + c) = Int.ofNat (2 * (c + 1) + (k + 1) * (c + 1) + j) := by
          show 2 * N c + Int.ofNat c = _
          rw [ej, hd]
          show (2 + Int.ofNat (k + 1)) * N c + Int.ofNat j = Int.ofNat (2 * (c + 1) + (k + 1) * (c + 1) + j)
          show (2 + Int.ofNat (k + 1)) * Int.ofNat (c + 1) + Int.ofNat j =
            2 * Int.ofNat (c + 1) + Int.ofNat (k + 1) * Int.ofNat (c + 1) + Int.ofNat j
          lib_int
        have e3 := Int.ofNat.inj e2
        have l1 : c + 1 ≤ (k + 1) * (c + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        have l2 : 2 * (c + 1) + (c + 1) ≤ 2 * (c + 1) + (k + 1) * (c + 1) + j :=
          Nat.le_trans (Nat.add_le_add_left l1 _) (Nat.le_add_right _ _)
        rw [← e3] at l2
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self c) _) l2)
  | negSucc k =>
    exact ⟨k + 1, by
      rw [hd]
      show (2 : Int) = 2 + Int.negSucc k + Int.ofNat (k + 1)
      show (2 : Int) = 2 + -Int.ofNat (k + 1) + Int.ofNat (k + 1)
      lib_int⟩

theorem eqv_trans {x y z : Real} (h1 : Eqv x y) (h2 : Eqv y z) : Eqv x z := fun n =>
  ⟨le_eq' (le_neg' (arch (-(x.p n - z.p n)) (6 * (n + 1)) (fun m =>
      le_eq (by lib_int) (le_eq' (four_upper (eqv_symm h2) (eqv_symm h1) n m) (by show _ = _ + Int.ofNat (6 * (n + 1)); show 2 * N m + 6 * Int.ofNat (n + 1) = 2 * N m + Int.ofNat 6 * Int.ofNat (n + 1); rfl))))) (by lib_int),
   arch (x.p n - z.p n) (6 * (n + 1)) (fun m => le_eq' (four_upper h1 h2 n m) rfl)⟩

/-! ## negation and the integers -/

def neg (x : Real) : Real :=
  ⟨fun n => -(x.p n), fun m n => match bnd_neg (x.reg m n) with
    | ⟨h1, h2⟩ => ⟨le_eq' h1 (by lib_int), le_eq (by lib_int) h2⟩⟩

theorem neg_resp {x y : Real} (h : Eqv x y) : Eqv (neg x) (neg y) := fun n =>
  match bnd_neg (h n) with
  | ⟨h1, h2⟩ => ⟨le_eq' h1 (by show -(x.p n - y.p n) = -(x.p n) - -(y.p n); lib_int),
                 le_eq (by show -(x.p n) - -(y.p n) = -(x.p n - y.p n); lib_int) h2⟩

theorem neg_neg (x : Real) : Eqv (neg (neg x)) x := fun n =>
  bnd_eq (by show -(-(x.p n)) - x.p n = x.p n - x.p n; lib_int) (eqv_refl x n)

def ofInt (k : Int) : Real :=
  ⟨fun n => k * N n, fun m n => by
    have e : k * N m * N n - k * N n * N m = 0 := by lib_int
    rw [e]
    exact ⟨⟨m + 1 + (n + 1), by show (0 : Int) = -(N m + N n) + (N m + N n); lib_int⟩,
           ⟨m + 1 + (n + 1), by show N m + N n = 0 + (N m + N n); lib_int⟩⟩⟩

theorem ofInt_neg (k : Int) : Eqv (neg (ofInt k)) (ofInt (-k)) := fun n =>
  bnd_eq (by show -(k * N n) - -k * N n = 0 - 0; lib_int)
    (⟨⟨2, by show (0 : Int) - 0 = -2 + 2; lib_int⟩, ⟨2, by show (2 : Int) = 0 - 0 + 2; lib_int⟩⟩ :
      Bnd (0 - 0) 2)

end Bishop

end Found

#print axioms Found.Bishop.four_upper
#print axioms Found.Bishop.arch
#print axioms Found.Bishop.eqv_trans
#print axioms Found.Bishop.neg_resp
#print axioms Found.Bishop.neg_neg
#print axioms Found.Bishop.ofInt
#print axioms Found.Bishop.ofInt_neg
#print axioms Found.Bishop.le_refl'
#print axioms Found.Bishop.le_trans'
#print axioms Found.Bishop.le_add'
#print axioms Found.Bishop.le_mulN
#print axioms Found.Bishop.le_neg'
#print axioms Found.Bishop.le_eq
#print axioms Found.Bishop.le_eq'
#print axioms Found.Bishop.bnd_neg
#print axioms Found.Bishop.bnd_eq
#print axioms Found.Bishop.eqv_refl
#print axioms Found.Bishop.eqv_symm
