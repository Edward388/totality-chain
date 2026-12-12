/-
  ym/PolyBoxS — T45, e8b-I small a: Bernstein checks of a PolyBox tensor on scaled sub-cells, without new data.
  For a homogeneous form a of degree n, rescaling the k-th coefficient by m^(n−k) gives
      evB (m·X) W (resc m n a) n = m^n · evB X W a n            (ev_resc, length a = n + 1),
  so the cell l ≤ m·X/W ≤ l + 1 (i.e. X/W ∈ [l/m, (l+1)/m]) is the unit-width PolyBox cell of the rescaled tensor.
      checkS m₁ l₁ d₁ n₁ … T = true,  l_i·W_i ≤ m_i·X_i ≤ (l_i+d_i)·W_i  ⇒  0 ≤ evNest T   (leafS),
  and split2 / split3 cut a scaled cell in two (O.le_total), for generated cover trees.
  Lean 4 core only, no axioms.
-/
import ym.PolyBox
import ym.B2Box

namespace PolyBoxS

open DetChain LibRing SU2Char PolyBox

section Gen
variable {R : Type} (K : CRing R)
variable {C : Type} (smul : Nat → C → C) (ev : C → R)

/-- coefficient k of a degree-n form multiplied by m^(n−k) -/
def resc (m : Nat) : Nat → List C → List C
  | _, [] => []
  | n, c :: r => smul (m ^ n) c :: resc m (n - 1) r

theorem len_resc (m : Nat) : ∀ (n : Nat) (a : List C), (resc smul m n a).length = a.length
  | _, [] => rfl
  | n, _ :: r => by show (resc smul m (n - 1) r).length + 1 = r.length + 1; rw [len_resc m (n - 1) r]

theorem cN_pow (m : Nat) : ∀ k, cN K (m ^ k) = pw K (cN K m) k
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | k + 1 => by
    show castN K (m ^ k * m) = K.mul (pw K (cN K m) k) (cN K m)
    rw [RingZ.castN_mul]
    show K.mul (cN K (m ^ k)) (cN K m) = _
    rw [cN_pow m k]

theorem ev_resc (hsm : ∀ k a, ev (smul k a) = K.mul (cN K k) (ev a)) (X W : R) (m : Nat) :
    ∀ (a : List C) (n : Nat), a.length = n + 1 →
      evB K ev (K.mul (cN K m) X) W (resc smul m n a) n = K.mul (pw K (cN K m) n) (evB K ev X W a n)
  | [], _, _ => by show K.zero = K.mul _ K.zero; generalize pw K (cN K m) _ = P; lib_ring
  | [c], 0, _ => by
    show K.add (K.mul (ev (smul (m ^ 0) c)) (pw K W 0)) (K.mul (K.mul (cN K m) X) K.zero) =
      K.mul K.one (K.add (K.mul (ev c) (pw K W 0)) (K.mul X K.zero))
    rw [hsm, cN_pow]
    show K.add (K.mul (K.mul K.one (ev c)) K.one) (K.mul (K.mul (cN K m) X) K.zero) =
      K.mul K.one (K.add (K.mul (ev c) K.one) (K.mul X K.zero))
    generalize ev c = e; generalize cN K m = M; lib_ring
  | _ :: _ :: r, 0, h => absurd (succ_inj' h) (succ_ne_zero' _)
  | c :: r, n + 1, h => by
    show K.add (K.mul (ev (smul (m ^ (n + 1)) c)) (pw K W (n + 1)))
        (K.mul (K.mul (cN K m) X) (evB K ev (K.mul (cN K m) X) W (resc smul m n r) n)) =
      K.mul (pw K (cN K m) (n + 1)) (K.add (K.mul (ev c) (pw K W (n + 1))) (K.mul X (evB K ev X W r n)))
    rw [hsm, cN_pow, ev_resc hsm X W m r n (succ_inj' h)]
    show K.add (K.mul (K.mul (K.mul (pw K (cN K m) n) (cN K m)) (ev c)) (pw K W (n + 1)))
        (K.mul (K.mul (cN K m) X) (K.mul (pw K (cN K m) n) (evB K ev X W r n))) =
      K.mul (K.mul (pw K (cN K m) n) (cN K m)) (K.add (K.mul (ev c) (pw K W (n + 1))) (K.mul X (evB K ev X W r n)))
    generalize pw K (cN K m) n = P; generalize cN K m = M; generalize ev c = e; generalize pw K W (n + 1) = V
    generalize evB K ev X W r n = B; lib_ring

end Gen

section Nest
variable {R : Type} (K : CRing R)

def resc1 (m3 n3 : Nat) (t : List (Nat × Nat)) : List (Nat × Nat) := resc smul0 m3 n3 t
def resc2 (m2 n2 m3 n3 : Nat) (t : List (List (Nat × Nat))) : List (List (Nat × Nat)) :=
  resc smul1 m2 n2 (t.map (resc1 m3 n3))
def resc3 (m1 n1 m2 n2 m3 n3 : Nat) (T : List (List (List (Nat × Nat)))) : List (List (List (Nat × Nat))) :=
  resc smul2 m1 n1 (T.map (resc2 m2 n2 m3 n3))

def checkS (m1 l1 d1 n1 m2 l2 d2 n2 m3 l3 d3 n3 : Nat) (T : List (List (List (Nat × Nat)))) : Bool :=
  lenOK n1 n2 n3 T && check l1 d1 n1 l2 d2 n2 l3 d3 n3 (resc3 m1 n1 m2 n2 m3 n3 T)

theorem ev1_resc (X3 W3 : R) (m3 n3 : Nat) (t : List (Nat × Nat)) (h : len3 n3 t = true) :
    ev1 K (K.mul (cN K m3) X3) W3 n3 (resc1 m3 n3 t) = K.mul (pw K (cN K m3) n3) (ev1 K X3 W3 n3 t) :=
  ev_resc K smul0 (ev0 K) (hsm0 K) X3 W3 m3 t n3 (Nat.eq_of_beq_eq_true h)

theorem ev2_resc (X2 W2 X3 W3 : R) (m2 n2 m3 n3 : Nat) (t : List (List (Nat × Nat))) (h : len2 n2 n3 t = true) :
    ev2 K (K.mul (cN K m2) X2) W2 (K.mul (cN K m3) X3) W3 n2 n3 (resc2 m2 n2 m3 n3 t) =
      K.mul (K.mul (pw K (cN K m2) n2) (pw K (cN K m3) n3)) (ev2 K X2 W2 X3 W3 n2 n3 t) := by
  have hl : (t.map (resc1 m3 n3)).length = n2 + 1 := by rw [len_map]; exact Nat.eq_of_beq_eq_true (RingZ.and_l h)
  have e1 := ev_resc K smul1 (ev1 K (K.mul (cN K m3) X3) W3 n3) (hsm1 K _ W3 n3) X2 W2 m2 _ n2 hl
  have e2 := ev_mapP K (ev1 K X3 W3 n3) (ev1 K (K.mul (cN K m3) X3) W3 n3) (resc1 m3 n3) _ (len3 n3)
    (ev1_resc K X3 W3 m3 n3) X2 W2 t n2 (RingZ.and_r h)
  show evB K (ev1 K (K.mul (cN K m3) X3) W3 n3) (K.mul (cN K m2) X2) W2 (resc smul1 m2 n2 (t.map (resc1 m3 n3))) n2 = _
  rw [e1, e2]
  show _ = K.mul _ (evB K (ev1 K X3 W3 n3) X2 W2 t n2)
  generalize evB K (ev1 K X3 W3 n3) X2 W2 t n2 = v
  generalize pw K (cN K m2) n2 = u2; generalize pw K (cN K m3) n3 = u3
  lib_ring

theorem ev3_resc (X1 W1 X2 W2 X3 W3 : R) (m1 n1 m2 n2 m3 n3 : Nat) (T : List (List (List (Nat × Nat))))
    (h : lenOK n1 n2 n3 T = true) :
    evNest K (K.mul (cN K m1) X1) W1 (K.mul (cN K m2) X2) W2 (K.mul (cN K m3) X3) W3 n1 n2 n3 (resc3 m1 n1 m2 n2 m3 n3 T) =
      K.mul (K.mul (K.mul (pw K (cN K m1) n1) (pw K (cN K m2) n2)) (pw K (cN K m3) n3))
        (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T) := by
  have hl : (T.map (resc2 m2 n2 m3 n3)).length = n1 + 1 := by rw [len_map]; exact Nat.eq_of_beq_eq_true (RingZ.and_l h)
  have e1 := ev_resc K smul2 (ev2 K (K.mul (cN K m2) X2) W2 (K.mul (cN K m3) X3) W3 n2 n3) (hsm2 K _ W2 _ W3 n2 n3)
    X1 W1 m1 _ n1 hl
  have e2 := ev_mapP K (ev2 K X2 W2 X3 W3 n2 n3) (ev2 K (K.mul (cN K m2) X2) W2 (K.mul (cN K m3) X3) W3 n2 n3)
    (resc2 m2 n2 m3 n3) _ (len2 n2 n3) (ev2_resc K X2 W2 X3 W3 m2 n2 m3 n3) X1 W1 T n1 (RingZ.and_r h)
  show evB K (ev2 K (K.mul (cN K m2) X2) W2 (K.mul (cN K m3) X3) W3 n2 n3) (K.mul (cN K m1) X1) W1
    (resc smul2 m1 n1 (T.map (resc2 m2 n2 m3 n3))) n1 = _
  rw [e1, e2]
  show _ = K.mul _ (evB K (ev2 K X2 W2 X3 W3 n2 n3) X1 W1 T n1)
  generalize evB K (ev2 K X2 W2 X3 W3 n2 n3) X1 W1 T n1 = v
  generalize pw K (cN K m1) n1 = u1; generalize pw K (cN K m2) n2 = u2; generalize pw K (cN K m3) n3 = u3
  lib_ring

variable (O : YMChain.ORing K)

/-- a scaled cell: l_i·W_i ≤ m_i·X_i ≤ (l_i + d_i)·W_i for the three atom pairs -/
structure CellS (X1 W1 X2 W2 X3 W3 : R) (m1 l1 d1 m2 l2 d2 m3 l3 d3 : Nat) : Prop where
  a0 : O.le (K.mul (cN K l1) W1) (K.mul (cN K m1) X1)
  a1 : O.le (K.mul (cN K m1) X1) (K.mul (cN K (l1 + d1)) W1)
  b0 : O.le (K.mul (cN K l2) W2) (K.mul (cN K m2) X2)
  b1 : O.le (K.mul (cN K m2) X2) (K.mul (cN K (l2 + d2)) W2)
  c0 : O.le (K.mul (cN K l3) W3) (K.mul (cN K m3) X3)
  c1 : O.le (K.mul (cN K m3) X3) (K.mul (cN K (l3 + d3)) W3)

/-- **a leaf on a scaled cell**: a passing checkS gives 0 ≤ evNest T -/
theorem leafS (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X1 W1 X2 W2 X3 W3 : R)
    (m1 l1 d1 n1 m2 l2 d2 n2 m3 l3 d3 n3 : Nat)
    (p1 : YMChain.Pos K O (cN K m1)) (p2 : YMChain.Pos K O (cN K m2)) (p3 : YMChain.Pos K O (cN K m3))
    (q1 : YMChain.Pos K O (cN K d1)) (q2 : YMChain.Pos K O (cN K d2)) (q3 : YMChain.Pos K O (cN K d3))
    (C : CellS K O X1 W1 X2 W2 X3 W3 m1 l1 d1 m2 l2 d2 m3 l3 d3)
    (T : List (List (List (Nat × Nat)))) (hc : checkS m1 l1 d1 n1 m2 l2 d2 n2 m3 l3 d3 n3 T = true) :
    O.le K.zero (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T) := by
  have hb := box3_nn K O h1 _ W1 _ _ _ W2 _ _ _ W3 _ _ l1 d1 n1 l2 d2 n2 l3 d3 n3
    (B2Box.hX_gen K (K.mul (cN K m1) X1) W1 l1) (B2Box.hAB_gen K (K.mul (cN K m1) X1) W1 l1 d1)
    (B2Box.hX_gen K (K.mul (cN K m2) X2) W2 l2) (B2Box.hAB_gen K (K.mul (cN K m2) X2) W2 l2 d2)
    (B2Box.hX_gen K (K.mul (cN K m3) X3) W3 l3) (B2Box.hAB_gen K (K.mul (cN K m3) X3) W3 l3 d3)
    (B2Box.sub_nn K O _ _ C.a0) (B2Box.sub_nn K O _ _ C.a1) (B2Box.sub_nn K O _ _ C.b0) (B2Box.sub_nn K O _ _ C.b1)
    (B2Box.sub_nn K O _ _ C.c0) (B2Box.sub_nn K O _ _ C.c1) _ (RingZ.and_r hc)
  rw [ev3_resc K X1 W1 X2 W2 X3 W3 m1 n1 m2 n2 m3 n3 T (RingZ.and_l hc)] at hb
  have hP := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ q1 n1)
    (B2Box.pos_pw K O h1 h10 _ q2 n2)) (B2Box.pos_pw K O h1 h10 _ q3 n3)
  have h2 := B2Box.nn_cancel K O _ _ hP hb
  have hQ := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ p1 n1)
    (B2Box.pos_pw K O h1 h10 _ p2 n2)) (B2Box.pos_pw K O h1 h10 _ p3 n3)
  exact B2Box.nn_cancel K O _ _ hQ h2

/-- split the second atom at m₂·X₂ = c·W₂ (l₂ + da = c, c + db = l₂ + d₂) -/
theorem split2 {P : Prop} (X1 W1 X2 W2 X3 W3 : R) (m1 l1 d1 m2 l2 d2 m3 l3 d3 c da db : Nat)
    (hm : l2 + da = c) (hd : c + db = l2 + d2) (C : CellS K O X1 W1 X2 W2 X3 W3 m1 l1 d1 m2 l2 d2 m3 l3 d3)
    (k1 : CellS K O X1 W1 X2 W2 X3 W3 m1 l1 d1 m2 l2 da m3 l3 d3 → P)
    (k2 : CellS K O X1 W1 X2 W2 X3 W3 m1 l1 d1 m2 c db m3 l3 d3 → P) : P := by
  cases O.le_total (K.mul (cN K m2) X2) (K.mul (cN K c) W2) with
  | inl h => exact k1 ⟨C.a0, C.a1, C.b0, (by rw [hm]; exact h), C.c0, C.c1⟩
  | inr h => exact k2 ⟨C.a0, C.a1, h, (by rw [hd]; exact C.b1), C.c0, C.c1⟩

/-- split the third atom at m₃·X₃ = c·W₃ -/
theorem split3 {P : Prop} (X1 W1 X2 W2 X3 W3 : R) (m1 l1 d1 m2 l2 d2 m3 l3 d3 c da db : Nat)
    (hm : l3 + da = c) (hd : c + db = l3 + d3) (C : CellS K O X1 W1 X2 W2 X3 W3 m1 l1 d1 m2 l2 d2 m3 l3 d3)
    (k1 : CellS K O X1 W1 X2 W2 X3 W3 m1 l1 d1 m2 l2 d2 m3 l3 da → P)
    (k2 : CellS K O X1 W1 X2 W2 X3 W3 m1 l1 d1 m2 l2 d2 m3 c db → P) : P := by
  cases O.le_total (K.mul (cN K m3) X3) (K.mul (cN K c) W3) with
  | inl h => exact k1 ⟨C.a0, C.a1, C.b0, C.b1, C.c0, (by rw [hm]; exact h)⟩
  | inr h => exact k2 ⟨C.a0, C.a1, C.b0, C.b1, h, (by rw [hd]; exact C.c1)⟩

end Nest

/-- test: W² − XW + X² on the sub-cell X/W ∈ [1/2, 1] of the inner variable -/
example : checkS 1 0 1 0 1 0 1 0 2 1 1 2 [[[(1, 0), (0, 1), (1, 0)]]] = true := by decide

end PolyBoxS

#print axioms PolyBoxS.cN_pow
#print axioms PolyBoxS.ev_resc
#print axioms PolyBoxS.ev3_resc
#print axioms PolyBoxS.leafS
#print axioms PolyBoxS.split2
#print axioms PolyBoxS.split3
