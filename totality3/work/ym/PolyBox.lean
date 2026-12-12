/-
  ym/PolyBox — T45, G56e-4b2: a reflective nonnegativity check for polynomials on boxes (Bernstein form).
  A homogeneous form of degree n with coefficient list [c₀, c₁, …] is
      evB X W [c₀, c₁, …] n = Σ_k ev(c_k)·X^k·W^(n−k)        (Horner: c₀W^n + X·evB … (n−1)).
  For one variable with cell atoms A = X − l·W ≥ 0, B ≥ 0, A + B = d·W, the computable transform
      cellT l d n = rev ∘ shift 1 ∘ rev ∘ scl d 1 ∘ shift l              (Taylor shift, scaling, Bernstein split)
  satisfies  d^n·evB X W a n = evB A B (cellT l d n a) n   (cell_eq), and evB A B h n ≥ 0 when every
  coefficient of h is ≥ 0 (ev_nn).  Everything is generic in the coefficient type, so it nests:
  box3 applies the transform to three variables of a tensor of Nat pairs (p, q) ↦ p − q, and
      box3_nn :  check (box3 …) = true  ⇒  0 ≤ d₁^n₁·d₂^n₂·d₃^n₃·evNest T.
  Lean 4 core only, no axioms.
-/
import ym.RingZ
import ym.SU2CharExp
import ym.AltSum

namespace PolyBox

open DetChain LibRing

theorem succ_ne_zero' (m : Nat) : m + 1 ≠ 0 := fun e => Nat.noConfusion e

theorem succ_inj' {a b : Nat} (h : a + 1 = b + 1) : a = b := congrArg Nat.pred h

theorem le_pred_succ : ∀ n : Nat, n ≤ (n - 1) + 1
  | 0 => Nat.zero_le _
  | _ + 1 => Nat.le_refl _

section Gen
variable {R : Type} (K : CRing R)
variable {C : Type} (add : C → C → C) (smul : Nat → C → C) (ev : C → R)

def zipAdd : List C → List C → List C
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => add a b :: zipAdd u v

/-- Σ_k ev(c_k)·X^k·W^(n−k) in Horner form -/
def evB (X W : R) : List C → Nat → R
  | [], _ => K.zero
  | c :: r, n => K.add (K.mul (ev c) (pw K W n)) (K.mul X (evB X W r (n - 1)))

def step (k : Nat) : C → List C → List C
  | c, [] => [c]
  | c, s0 :: rest => add c (smul k s0) :: step k s0 rest

def shift (k : Nat) : List C → List C
  | [] => []
  | c :: r => step add smul k c (shift k r)

def scl (d : Nat) : Nat → List C → List C
  | _, [] => []
  | k, c :: r => smul k c :: scl d (k * d) r

def rev : List C → List C
  | [] => []
  | c :: r => rev r ++ [c]

def cellT (l d n : Nat) (a : List C) : List C :=
  rev (shift add smul 1 (rev (scl smul d 1 (shift add smul l a))))

def allT (nn : C → Bool) : List C → Bool
  | [] => true
  | c :: r => nn c && allT nn r

theorem len_app (c : C) : ∀ a : List C, (a ++ [c]).length = a.length + 1
  | [] => rfl
  | _ :: r => by show (r ++ [c]).length + 1 = r.length + 1 + 1; rw [len_app c r]

theorem len_rev : ∀ a : List C, (rev a).length = a.length
  | [] => rfl
  | c :: r => by show (rev r ++ [c]).length = r.length + 1; rw [len_app, len_rev r]

theorem len_step (k : Nat) : ∀ (s : List C) (c : C), (step add smul k c s).length = s.length + 1
  | [], _ => rfl
  | s0 :: rest, c => by
    show (step add smul k s0 rest).length + 1 = rest.length + 1 + 1
    rw [len_step k rest s0]

theorem len_shift (k : Nat) : ∀ a : List C, (shift add smul k a).length = a.length
  | [] => rfl
  | c :: r => by
    show (step add smul k c (shift add smul k r)).length = r.length + 1
    rw [len_step, len_shift k r]

theorem len_scl (d : Nat) : ∀ (k : Nat) (a : List C), (scl smul d k a).length = a.length
  | _, [] => rfl
  | k, _ :: r => by show (scl smul d (k * d) r).length + 1 = r.length + 1; rw [len_scl d (k * d) r]

theorem len_cellT (l d n : Nat) (a : List C) : (cellT add smul l d n a).length = a.length := by
  unfold cellT
  rw [len_rev, len_shift, len_rev, len_scl, len_shift]

theorem step_eq (k : Nat) : ∀ (s : List C) (c : C), step add smul k c s = zipAdd add (c :: s) (s.map (smul k))
  | [], _ => rfl
  | s0 :: rest, c => by
    show add c (smul k s0) :: step add smul k s0 rest = add c (smul k s0) :: zipAdd add (s0 :: rest) (rest.map (smul k))
    rw [step_eq k rest s0]

theorem pw_mul (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul a b n]; generalize pw K a n = u; generalize pw K b n = v; lib_ring

theorem ev_zip (hadd : ∀ a b, ev (add a b) = K.add (ev a) (ev b)) (X W : R) :
    ∀ (u v : List C) (n : Nat), evB K ev X W (zipAdd add u v) n = K.add (evB K ev X W u n) (evB K ev X W v n)
  | [], v, n => by show evB K ev X W v n = K.add K.zero (evB K ev X W v n); rw [K.zero_add]
  | a :: u, [], n => by
    show evB K ev X W (a :: u) n = K.add (evB K ev X W (a :: u) n) K.zero; rw [add_zero' K]
  | a :: u, b :: v, n => by
    show K.add (K.mul (ev (add a b)) (pw K W n)) (K.mul X (evB K ev X W (zipAdd add u v) (n - 1))) =
      K.add (K.add (K.mul (ev a) (pw K W n)) (K.mul X (evB K ev X W u (n - 1))))
        (K.add (K.mul (ev b) (pw K W n)) (K.mul X (evB K ev X W v (n - 1))))
    rw [hadd, ev_zip hadd X W u v (n - 1)]
    generalize ev a = p; generalize ev b = q; generalize pw K W n = s
    generalize evB K ev X W u (n - 1) = t1; generalize evB K ev X W v (n - 1) = t2
    lib_ring

theorem ev_smul (hsm : ∀ k a, ev (smul k a) = K.mul (SU2Char.cN K k) (ev a)) (X W : R) (k : Nat) :
    ∀ (a : List C) (n : Nat), evB K ev X W (a.map (smul k)) n = K.mul (SU2Char.cN K k) (evB K ev X W a n)
  | [], _ => by show K.zero = K.mul (SU2Char.cN K k) K.zero; lib_ring
  | c :: r, n => by
    show K.add (K.mul (ev (smul k c)) (pw K W n)) (K.mul X (evB K ev X W (r.map (smul k)) (n - 1))) =
      K.mul (SU2Char.cN K k) (K.add (K.mul (ev c) (pw K W n)) (K.mul X (evB K ev X W r (n - 1))))
    rw [hsm, ev_smul hsm X W k r (n - 1)]
    generalize ev c = p; generalize pw K W n = s; generalize evB K ev X W r (n - 1) = t
    generalize SU2Char.cN K k = kk
    lib_ring

theorem ev_mulW (X W : R) : ∀ (s : List C) (n : Nat), s.length ≤ n →
    K.mul W (evB K ev X W s (n - 1)) = evB K ev X W s n
  | [], _, _ => by show K.mul W K.zero = K.zero; lib_ring
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | c :: r, m + 1, h => by
    have ih := ev_mulW X W r m (Nat.le_of_succ_le_succ h)
    show K.mul W (K.add (K.mul (ev c) (pw K W m)) (K.mul X (evB K ev X W r (m - 1)))) =
      K.add (K.mul (ev c) (K.mul (pw K W m) W)) (K.mul X (evB K ev X W r m))
    rw [← ih]
    generalize ev c = p; generalize pw K W m = s; generalize evB K ev X W r (m - 1) = t
    lib_ring

/-- **Taylor shift**: X = Y + k·W -/
theorem ev_shift (hadd : ∀ a b, ev (add a b) = K.add (ev a) (ev b))
    (hsm : ∀ k a, ev (smul k a) = K.mul (SU2Char.cN K k) (ev a)) (Y W : R) (k : Nat) :
    ∀ (a : List C) (n : Nat), a.length ≤ n + 1 →
      evB K ev (K.add Y (K.mul (SU2Char.cN K k) W)) W a n = evB K ev Y W (shift add smul k a) n
  | [], _, _ => rfl
  | c :: r, n, h => by
    have hr : r.length ≤ n := Nat.le_of_succ_le_succ h
    have ih := ev_shift hadd hsm Y W k r (n - 1) (Nat.le_trans hr (le_pred_succ n))
    have hs : (shift add smul k r).length ≤ n := by rw [len_shift]; exact hr
    show K.add (K.mul (ev c) (pw K W n)) (K.mul (K.add Y (K.mul (SU2Char.cN K k) W))
        (evB K ev (K.add Y (K.mul (SU2Char.cN K k) W)) W r (n - 1))) =
      evB K ev Y W (step add smul k c (shift add smul k r)) n
    rw [ih, step_eq, ev_zip K add ev hadd, ev_smul K smul ev hsm, ← ev_mulW K ev Y W _ n hs]
    show _ = K.add (K.add (K.mul (ev c) (pw K W n)) (K.mul Y (evB K ev Y W (shift add smul k r) (n - 1))))
      (K.mul (SU2Char.cN K k) (K.mul W (evB K ev Y W (shift add smul k r) (n - 1))))
    generalize ev c = p; generalize pw K W n = s; generalize evB K ev Y W (shift add smul k r) (n - 1) = t
    generalize SU2Char.cN K k = kk
    lib_ring

/-- **scaling**: evB X (d·W) (scl d k a) n = k·d^n·evB X W a n -/
theorem ev_scl (hsm : ∀ k a, ev (smul k a) = K.mul (SU2Char.cN K k) (ev a)) (X W : R) (d : Nat) :
    ∀ (k : Nat) (a : List C) (n : Nat), a.length ≤ n + 1 →
      evB K ev X (K.mul (SU2Char.cN K d) W) (scl smul d k a) n
        = K.mul (K.mul (SU2Char.cN K k) (pw K (SU2Char.cN K d) n)) (evB K ev X W a n)
  | _, [], _, _ => by
    show K.zero = K.mul _ K.zero; lib_ring
  | k, c :: [], n, _ => by
    show K.add (K.mul (ev (smul k c)) (pw K (K.mul (SU2Char.cN K d) W) n)) (K.mul X K.zero) =
      K.mul (K.mul (SU2Char.cN K k) (pw K (SU2Char.cN K d) n)) (K.add (K.mul (ev c) (pw K W n)) (K.mul X K.zero))
    rw [hsm, pw_mul]
    generalize ev c = p; generalize pw K W n = s; generalize pw K (SU2Char.cN K d) n = dn
    generalize SU2Char.cN K k = kk
    lib_ring
  | _, _ :: _ :: _, 0, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | k, c :: c2 :: r, m + 1, h => by
    have ih := ev_scl hsm X W d (k * d) (c2 :: r) m (Nat.le_of_succ_le_succ h)
    show K.add (K.mul (ev (smul k c)) (pw K (K.mul (SU2Char.cN K d) W) (m + 1)))
        (K.mul X (evB K ev X (K.mul (SU2Char.cN K d) W) (scl smul d (k * d) (c2 :: r)) m)) =
      K.mul (K.mul (SU2Char.cN K k) (K.mul (pw K (SU2Char.cN K d) m) (SU2Char.cN K d)))
        (K.add (K.mul (ev c) (K.mul (pw K W m) W)) (K.mul X (evB K ev X W (c2 :: r) m)))
    rw [ih, hsm, pw_mul, SU2CharExp.cN_mul]
    show K.add (K.mul (K.mul (SU2Char.cN K k) (ev c)) (K.mul (K.mul (pw K (SU2Char.cN K d) m) (SU2Char.cN K d))
        (K.mul (pw K W m) W))) _ = _
    generalize ev c = p; generalize pw K W m = s; generalize pw K (SU2Char.cN K d) m = dn
    generalize evB K ev X W (c2 :: r) m = t; generalize SU2Char.cN K k = kk; generalize SU2Char.cN K d = dd
    lib_ring

theorem ev_app (P Q : R) (c : C) :
    ∀ (a : List C) (n : Nat), a.length = n →
      evB K ev P Q (a ++ [c]) n = K.add (K.mul Q (evB K ev P Q a (n - 1))) (K.mul (ev c) (pw K P n))
  | [], n, h => by
    cases n with
    | zero =>
      show K.add (K.mul (ev c) K.one) (K.mul P K.zero) = K.add (K.mul Q K.zero) (K.mul (ev c) K.one)
      lib_ring
    | succ m => exact absurd h (succ_ne_zero' m).symm
  | d :: r, n, h => by
    cases n with
    | zero => exact absurd h (succ_ne_zero' _)
    | succ m =>
      have ih := ev_app P Q c r m (succ_inj' h)
      show K.add (K.mul (ev d) (pw K Q (m + 1))) (K.mul P (evB K ev P Q (r ++ [c]) m)) =
        K.add (K.mul Q (K.add (K.mul (ev d) (pw K Q m)) (K.mul P (evB K ev P Q r (m - 1)))))
          (K.mul (ev c) (K.mul (pw K P m) P))
      rw [ih]
      show K.add (K.mul (ev d) (K.mul (pw K Q m) Q)) _ = _
      generalize ev d = p; generalize ev c = q; generalize pw K Q m = s; generalize pw K P m = t
      generalize evB K ev P Q r (m - 1) = u
      lib_ring

/-- **reversal** swaps the two atoms -/
theorem ev_rev (X W : R) : ∀ (a : List C) (n : Nat), a.length = n + 1 →
    evB K ev X W a n = evB K ev W X (rev a) n
  | [], _, h => absurd h (succ_ne_zero' _).symm
  | c :: r, n, h => by
    cases n with
    | zero =>
      cases r with
      | nil =>
        show K.add (K.mul (ev c) K.one) (K.mul X K.zero) = K.add (K.mul (ev c) K.one) (K.mul W K.zero)
        lib_ring
      | cons _ _ => exact absurd (succ_inj' h) (succ_ne_zero' _)
    | succ m =>
      have hl : r.length = m + 1 := succ_inj' h
      have ih := ev_rev X W r m hl
      have hl' : (rev r).length = m + 1 := (len_rev r).trans hl
      show K.add (K.mul (ev c) (pw K W (m + 1))) (K.mul X (evB K ev X W r m)) =
        evB K ev W X (rev r ++ [c]) (m + 1)
      rw [ev_app K ev W X c _ (m + 1) hl', ih]
      show _ = K.add (K.mul X (evB K ev W X (rev r) m)) (K.mul (ev c) (pw K W (m + 1)))
      generalize ev c = p; generalize pw K W (m + 1) = s; generalize evB K ev W X (rev r) m = t
      lib_ring

/-- **one cell**: A = X − l·W, A + B = d·W  ⇒  d^n·evB X W a n = evB A B (cellT l d n a) n -/
theorem cell_eq (hadd : ∀ a b, ev (add a b) = K.add (ev a) (ev b))
    (hsm : ∀ k a, ev (smul k a) = K.mul (SU2Char.cN K k) (ev a)) (X W A B : R) (l d n : Nat)
    (hX : X = K.add A (K.mul (SU2Char.cN K l) W)) (hAB : K.add A B = K.mul (SU2Char.cN K d) W)
    (a : List C) (ha : a.length = n + 1) :
    K.mul (pw K (SU2Char.cN K d) n) (evB K ev X W a n) = evB K ev A B (cellT add smul l d n a) n := by
  have l1 : (shift add smul l a).length = n + 1 := by rw [len_shift]; exact ha
  have l2 : (scl smul d 1 (shift add smul l a)).length = n + 1 := by rw [len_scl]; exact l1
  have l3 : (rev (scl smul d 1 (shift add smul l a))).length = n + 1 := by rw [len_rev]; exact l2
  have l4 : (shift add smul 1 (rev (scl smul d 1 (shift add smul l a)))).length = n + 1 := by rw [len_shift]; exact l3
  have s1 := ev_shift K add smul ev hadd hsm A W l a n (Nat.le_of_eq ha)
  have s2 := ev_scl K smul ev hsm A W d 1 (shift add smul l a) n (Nat.le_of_eq l1)
  have s3 := ev_rev K ev A (K.mul (SU2Char.cN K d) W) _ n l2
  have hB : K.mul (SU2Char.cN K d) W = K.add B (K.mul (SU2Char.cN K 1) A) := by
    rw [← hAB]; show K.add A B = K.add B (K.mul (K.add K.one K.zero) A); lib_ring
  have s4 := ev_shift K add smul ev hadd hsm B A 1 _ n (Nat.le_of_eq l3)
  have s5 := ev_rev K ev B A _ n l4
  have c1 : SU2Char.cN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  rw [hX, s1]
  unfold cellT
  rw [← s5, ← s4, ← hB, ← s3, s2, c1]
  lib_ring

theorem pw_nn (O : YMChain.ORing K) (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.zero a) :
    ∀ n, O.le K.zero (pw K a n)
  | 0 => h1
  | n + 1 => O.mul_nonneg _ _ (pw_nn O h1 a ha n) ha

theorem ev_nn (O : YMChain.ORing K) (h1 : O.le K.zero K.one) (nn : C → Bool)
    (hnn : ∀ c, nn c = true → O.le K.zero (ev c)) (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) :
    ∀ (a : List C) (n : Nat), allT nn a = true → O.le K.zero (evB K ev A B a n)
  | [], _, _ => O.le_refl _
  | c :: r, n, h => by
    have h0 := hnn c (RingZ.and_l h)
    have hr := ev_nn O h1 nn hnn A B hA hB r (n - 1) (RingZ.and_r h)
    have t1 := O.mul_nonneg _ _ h0 (pw_nn K O h1 B hB n)
    have t2 := O.mul_nonneg _ _ hA hr
    have s := O.add_le_add _ _ _ _ t1 t2
    have e : K.add K.zero K.zero = K.zero := K.zero_add _
    rw [e] at s
    exact s

theorem ev_mapP {C' : Type} (ev' : C' → R) (f : C → C') (k : R) (P : C → Bool)
    (hf : ∀ c, P c = true → ev' (f c) = K.mul k (ev c)) (X W : R) :
    ∀ (a : List C) (n : Nat), allT P a = true → evB K ev' X W (a.map f) n = K.mul k (evB K ev X W a n)
  | [], _, _ => by show K.zero = K.mul k K.zero; lib_ring
  | c :: r, n, h => by
    show K.add (K.mul (ev' (f c)) (pw K W n)) (K.mul X (evB K ev' X W (r.map f) (n - 1))) =
      K.mul k (K.add (K.mul (ev c) (pw K W n)) (K.mul X (evB K ev X W r (n - 1))))
    rw [hf c (RingZ.and_l h), ev_mapP ev' f k P hf X W r (n - 1) (RingZ.and_r h)]
    generalize ev c = p; generalize pw K W n = s; generalize evB K ev X W r (n - 1) = t
    lib_ring

end Gen

/-! ## Nat-pair coefficients and the three-level nest -/

section Nest
variable {R : Type} (K : CRing R)

def add0 (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)
def smul0 (k : Nat) (a : Nat × Nat) : Nat × Nat := (k * a.1, k * a.2)
def ev0 (a : Nat × Nat) : R := K.add (SU2Char.cN K a.1) (K.neg (SU2Char.cN K a.2))
def nn0 (a : Nat × Nat) : Bool := Nat.ble a.2 a.1

theorem hadd0 (a b : Nat × Nat) : ev0 K (add0 a b) = K.add (ev0 K a) (ev0 K b) := by
  show K.add (SU2Char.cN K (a.1 + b.1)) (K.neg (SU2Char.cN K (a.2 + b.2))) = _
  rw [SU2Char.cN_add, SU2Char.cN_add]
  show _ = K.add (K.add (SU2Char.cN K a.1) (K.neg (SU2Char.cN K a.2))) (K.add (SU2Char.cN K b.1) (K.neg (SU2Char.cN K b.2)))
  generalize SU2Char.cN K a.1 = p; generalize SU2Char.cN K a.2 = q
  generalize SU2Char.cN K b.1 = p'; generalize SU2Char.cN K b.2 = q'
  lib_ring

theorem hsm0 (k : Nat) (a : Nat × Nat) : ev0 K (smul0 k a) = K.mul (SU2Char.cN K k) (ev0 K a) := by
  show K.add (SU2Char.cN K (k * a.1)) (K.neg (SU2Char.cN K (k * a.2))) = _
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  show _ = K.mul (SU2Char.cN K k) (K.add (SU2Char.cN K a.1) (K.neg (SU2Char.cN K a.2)))
  generalize SU2Char.cN K a.1 = p; generalize SU2Char.cN K a.2 = q; generalize SU2Char.cN K k = kk
  lib_ring

theorem hnn0 (O : YMChain.ORing K) (h1 : O.le K.zero K.one) (a : Nat × Nat) (h : nn0 a = true) :
    O.le K.zero (ev0 K a) :=
  AltSum.le_sub K O _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.le_of_ble_eq_true h))

/-- level-1 coefficients (lists of pairs) and level-2 coefficients (lists of lists) -/
def add1 : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) := zipAdd add0
def smul1 (k : Nat) (a : List (Nat × Nat)) : List (Nat × Nat) := a.map (smul0 k)
def add2 : List (List (Nat × Nat)) → List (List (Nat × Nat)) → List (List (Nat × Nat)) := zipAdd add1
def smul2 (k : Nat) (a : List (List (Nat × Nat))) : List (List (Nat × Nat)) := a.map (smul1 k)

def ev1 (X3 W3 : R) (n3 : Nat) (t : List (Nat × Nat)) : R := evB K (ev0 K) X3 W3 t n3
def ev2 (X2 W2 X3 W3 : R) (n2 n3 : Nat) (t : List (List (Nat × Nat))) : R := evB K (ev1 K X3 W3 n3) X2 W2 t n2

/-- the value of a tensor: outer variable (X1 : W1), middle (X2 : W2), inner (X3 : W3) -/
def evNest (X1 W1 X2 W2 X3 W3 : R) (n1 n2 n3 : Nat) (T : List (List (List (Nat × Nat)))) : R :=
  evB K (ev2 K X2 W2 X3 W3 n2 n3) X1 W1 T n1

theorem hadd1 (X3 W3 : R) (n3 : Nat) (a b : List (Nat × Nat)) :
    ev1 K X3 W3 n3 (add1 a b) = K.add (ev1 K X3 W3 n3 a) (ev1 K X3 W3 n3 b) :=
  ev_zip K add0 (ev0 K) (hadd0 K) X3 W3 a b n3

theorem hsm1 (X3 W3 : R) (n3 : Nat) (k : Nat) (a : List (Nat × Nat)) :
    ev1 K X3 W3 n3 (smul1 k a) = K.mul (SU2Char.cN K k) (ev1 K X3 W3 n3 a) :=
  ev_smul K smul0 (ev0 K) (hsm0 K) X3 W3 k a n3

theorem hadd2 (X2 W2 X3 W3 : R) (n2 n3 : Nat) (a b : List (List (Nat × Nat))) :
    ev2 K X2 W2 X3 W3 n2 n3 (add2 a b) = K.add (ev2 K X2 W2 X3 W3 n2 n3 a) (ev2 K X2 W2 X3 W3 n2 n3 b) :=
  ev_zip K add1 (ev1 K X3 W3 n3) (hadd1 K X3 W3 n3) X2 W2 a b n2

theorem hsm2 (X2 W2 X3 W3 : R) (n2 n3 : Nat) (k : Nat) (a : List (List (Nat × Nat))) :
    ev2 K X2 W2 X3 W3 n2 n3 (smul2 k a) = K.mul (SU2Char.cN K k) (ev2 K X2 W2 X3 W3 n2 n3 a) :=
  ev_smul K smul1 (ev1 K X3 W3 n3) (hsm1 K X3 W3 n3) X2 W2 k a n2

def len3 (n3 : Nat) (t : List (Nat × Nat)) : Bool := Nat.beq t.length (n3 + 1)
def len2 (n2 n3 : Nat) (t : List (List (Nat × Nat))) : Bool := Nat.beq t.length (n2 + 1) && allT (len3 n3) t
def lenOK (n1 n2 n3 : Nat) (T : List (List (List (Nat × Nat)))) : Bool :=
  Nat.beq T.length (n1 + 1) && allT (len2 n2 n3) T

def box3 (l1 d1 n1 l2 d2 n2 l3 d3 n3 : Nat) (T : List (List (List (Nat × Nat)))) : List (List (List (Nat × Nat))) :=
  cellT add2 smul2 l1 d1 n1 (T.map (fun t2 => cellT add1 smul1 l2 d2 n2 (t2.map (cellT add0 smul0 l3 d3 n3))))

def check (l1 d1 n1 l2 d2 n2 l3 d3 n3 : Nat) (T : List (List (List (Nat × Nat)))) : Bool :=
  lenOK n1 n2 n3 T && allT (allT (allT nn0)) (box3 l1 d1 n1 l2 d2 n2 l3 d3 n3 T)

theorem len_map {α β : Type} (f : α → β) : ∀ a : List α, (a.map f).length = a.length
  | [] => rfl
  | _ :: r => by show (r.map f).length + 1 = r.length + 1; rw [len_map f r]

theorem allT_map_len {α β : Type} (f : α → β) (P : β → Bool) (Q : α → Bool) (hf : ∀ c, Q c = true → P (f c) = true) :
    ∀ a : List α, allT Q a = true → allT P (a.map f) = true
  | [], _ => rfl
  | c :: r, h => by
    show (P (f c) && allT P (r.map f)) = true
    rw [hf c (RingZ.and_l h), allT_map_len f P Q hf r (RingZ.and_r h)]; rfl

/-- **soundness of box3** -/
theorem box3_nn (O : YMChain.ORing K) (h1 : O.le K.zero K.one)
    (X1 W1 A1 B1 X2 W2 A2 B2 X3 W3 A3 B3 : R) (l1 d1 n1 l2 d2 n2 l3 d3 n3 : Nat)
    (hX1 : X1 = K.add A1 (K.mul (SU2Char.cN K l1) W1)) (hAB1 : K.add A1 B1 = K.mul (SU2Char.cN K d1) W1)
    (hX2 : X2 = K.add A2 (K.mul (SU2Char.cN K l2) W2)) (hAB2 : K.add A2 B2 = K.mul (SU2Char.cN K d2) W2)
    (hX3 : X3 = K.add A3 (K.mul (SU2Char.cN K l3) W3)) (hAB3 : K.add A3 B3 = K.mul (SU2Char.cN K d3) W3)
    (hA1 : O.le K.zero A1) (hB1 : O.le K.zero B1) (hA2 : O.le K.zero A2) (hB2 : O.le K.zero B2)
    (hA3 : O.le K.zero A3) (hB3 : O.le K.zero B3)
    (T : List (List (List (Nat × Nat)))) (hc : check l1 d1 n1 l2 d2 n2 l3 d3 n3 T = true) :
    O.le K.zero (K.mul (K.mul (K.mul (pw K (SU2Char.cN K d1) n1) (pw K (SU2Char.cN K d2) n2)) (pw K (SU2Char.cN K d3) n3))
      (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T)) := by
  have hl := RingZ.and_l hc
  have hn := RingZ.and_r hc
  have hT : T.length = n1 + 1 := Nat.eq_of_beq_eq_true (RingZ.and_l hl)
  have hT2 : allT (len2 n2 n3) T = true := RingZ.and_r hl
  -- inner step: each fibre t3 ↦ cellT … ; value × d3^n3, atoms (A3 : B3)
  let c3 := cellT add0 smul0 l3 d3 n3
  let c2 := fun t2 : List (List (Nat × Nat)) => cellT add1 smul1 l2 d2 n2 (t2.map c3)
  have e3 : ∀ t : List (Nat × Nat), len3 n3 t = true →
      ev1 K A3 B3 n3 (c3 t) = K.mul (pw K (SU2Char.cN K d3) n3) (ev1 K X3 W3 n3 t) := fun t ht =>
    (cell_eq K add0 smul0 (ev0 K) (hadd0 K) (hsm0 K) X3 W3 A3 B3 l3 d3 n3 hX3 hAB3 t (Nat.eq_of_beq_eq_true ht)).symm
  -- middle step
  have e2 : ∀ t2 : List (List (Nat × Nat)), len2 n2 n3 t2 = true →
      ev2 K A2 B2 A3 B3 n2 n3 (c2 t2) =
        K.mul (K.mul (pw K (SU2Char.cN K d2) n2) (pw K (SU2Char.cN K d3) n3)) (ev2 K X2 W2 X3 W3 n2 n3 t2) := by
    intro t2 ht2
    have hm : evB K (ev1 K A3 B3 n3) X2 W2 (t2.map c3) n2 =
        K.mul (pw K (SU2Char.cN K d3) n3) (evB K (ev1 K X3 W3 n3) X2 W2 t2 n2) :=
      ev_mapP K (ev1 K X3 W3 n3) (ev1 K A3 B3 n3) c3 _ (len3 n3) e3 X2 W2 t2 n2 (RingZ.and_r ht2)
    have hlen : (t2.map c3).length = n2 + 1 := by rw [len_map]; exact Nat.eq_of_beq_eq_true (RingZ.and_l ht2)
    have ce := cell_eq K add1 smul1 (ev1 K A3 B3 n3) (hadd1 K A3 B3 n3) (hsm1 K A3 B3 n3) X2 W2 A2 B2 l2 d2 n2 hX2 hAB2
      (t2.map c3) hlen
    show evB K (ev1 K A3 B3 n3) A2 B2 (cellT add1 smul1 l2 d2 n2 (t2.map c3)) n2 = _
    rw [← ce, hm]
    show _ = K.mul _ (evB K (ev1 K X3 W3 n3) X2 W2 t2 n2)
    generalize evB K (ev1 K X3 W3 n3) X2 W2 t2 n2 = v
    generalize pw K (SU2Char.cN K d2) n2 = u2; generalize pw K (SU2Char.cN K d3) n3 = u3
    lib_ring
  have hm1 : evB K (ev2 K A2 B2 A3 B3 n2 n3) X1 W1 (T.map c2) n1 =
      K.mul (K.mul (pw K (SU2Char.cN K d2) n2) (pw K (SU2Char.cN K d3) n3)) (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T) :=
    ev_mapP K (ev2 K X2 W2 X3 W3 n2 n3) (ev2 K A2 B2 A3 B3 n2 n3) c2 _ (len2 n2 n3) e2 X1 W1 T n1 hT2
  have hlen1 : (T.map c2).length = n1 + 1 := by rw [len_map]; exact hT
  have ce1 := cell_eq K add2 smul2 (ev2 K A2 B2 A3 B3 n2 n3) (hadd2 K A2 B2 A3 B3 n2 n3) (hsm2 K A2 B2 A3 B3 n2 n3)
    X1 W1 A1 B1 l1 d1 n1 hX1 hAB1 (T.map c2) hlen1
  -- nonnegativity of the final Bernstein form
  have nn1 : ∀ t : List (Nat × Nat), allT nn0 t = true → O.le K.zero (ev1 K A3 B3 n3 t) := fun t ht =>
    ev_nn K (ev0 K) O h1 nn0 (hnn0 K O h1) A3 B3 hA3 hB3 t n3 ht
  have nn2 : ∀ t : List (List (Nat × Nat)), allT (allT nn0) t = true → O.le K.zero (ev2 K A2 B2 A3 B3 n2 n3 t) :=
    fun t ht => ev_nn K (ev1 K A3 B3 n3) O h1 (allT nn0) nn1 A2 B2 hA2 hB2 t n2 ht
  have fin := ev_nn K (ev2 K A2 B2 A3 B3 n2 n3) O h1 (allT (allT nn0)) nn2 A1 B1 hA1 hB1 _ n1 hn
  have e : evB K (ev2 K A2 B2 A3 B3 n2 n3) A1 B1 (box3 l1 d1 n1 l2 d2 n2 l3 d3 n3 T) n1 =
      K.mul (K.mul (K.mul (pw K (SU2Char.cN K d1) n1) (pw K (SU2Char.cN K d2) n2)) (pw K (SU2Char.cN K d3) n3))
        (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T) := by
    show evB K (ev2 K A2 B2 A3 B3 n2 n3) A1 B1 (cellT add2 smul2 l1 d1 n1 (T.map c2)) n1 = _
    rw [← ce1, hm1]
    generalize evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T = v
    generalize pw K (SU2Char.cN K d1) n1 = u1
    generalize pw K (SU2Char.cN K d2) n2 = u2; generalize pw K (SU2Char.cN K d3) n3 = u3
    lib_ring
  rw [← e]; exact fin

end Nest

/-! ## a small test: W² − XW + X² on the unit cell, inner variable only -/
example : check 0 1 0 0 1 0 0 1 2 [[[(1, 0), (0, 1), (1, 0)]]] = true := by decide

end PolyBox

#print axioms PolyBox.ev_shift
#print axioms PolyBox.ev_scl
#print axioms PolyBox.len_app
#print axioms PolyBox.len_rev
#print axioms PolyBox.ev_app
#print axioms PolyBox.ev_rev
#print axioms PolyBox.cell_eq
#print axioms PolyBox.ev_nn
#print axioms PolyBox.box3_nn
