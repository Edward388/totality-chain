/-
  ym/VL3Marg — T45, W-pos, e8b-I with a margin (generic part): cutting a constant c out of the first coefficient of a
  Bernstein tensor.  If the cut tensor still passes the kernel check, the value of the original tensor is at least
  c times the weight product:
    nest_cut     evNest (cut3 c T) + sh3 c T · (W₃^n₃ · W₂^n₂ · W₁^n₁) = evNest T       (sh3 c T = c for nonempty T)
    pw_cN        (cN d)^n = cN (d^n)
    piece_marg   CL·P = S·(M·evNest T), CL·h = S·(c·d), 0 ≤ evNest T'  ⇒  h·(M·W) ≤ P
  Lean 4 core only, no axioms.
-/
import ym.B2Box
import ym.PolyBox

namespace VL3Marg

open DetChain LibRing SU2Char PolyBox

def cut1 (c : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: r => (p.1, p.2 + c) :: r

def cut2 (c : Nat) : List (List (Nat × Nat)) → List (List (Nat × Nat))
  | [] => []
  | t :: r => cut1 c t :: r

/-- the tensor with c subtracted from its first coefficient -/
def cut3 (c : Nat) : List (List (List (Nat × Nat))) → List (List (List (Nat × Nat)))
  | [] => []
  | t :: r => cut2 c t :: r

def sh1 (c : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | _ :: _ => c

def sh2 (c : Nat) : List (List (Nat × Nat)) → Nat
  | [] => 0
  | t :: _ => sh1 c t

def sh3 (c : Nat) : List (List (List (Nat × Nat))) → Nat
  | [] => 0
  | t :: _ => sh2 c t

variable {R : Type} (K : CRing R)

theorem ev_cut1 (c : Nat) (X W : R) (n : Nat) : ∀ t,
    K.add (ev1 K X W n (cut1 c t)) (K.mul (cN K (sh1 c t)) (pw K W n)) = ev1 K X W n t
  | [] => by
    show K.add K.zero (K.mul K.zero (pw K W n)) = K.zero
    generalize pw K W n = w
    lib_ring
  | p :: r => by
    show K.add (K.add (K.mul (K.add (cN K p.1) (K.neg (cN K (p.2 + c)))) (pw K W n)) (K.mul X (evB K (ev0 K) X W r (n - 1))))
        (K.mul (cN K c) (pw K W n)) =
      K.add (K.mul (K.add (cN K p.1) (K.neg (cN K p.2))) (pw K W n)) (K.mul X (evB K (ev0 K) X W r (n - 1)))
    rw [SU2Char.cN_add K p.2 c]
    generalize cN K p.1 = a
    generalize cN K p.2 = b
    generalize cN K c = d
    generalize pw K W n = w
    generalize evB K (ev0 K) X W r (n - 1) = v
    lib_ring

theorem ev_cut2 (c : Nat) (X2 W2 X3 W3 : R) (n2 n3 : Nat) : ∀ t,
    K.add (ev2 K X2 W2 X3 W3 n2 n3 (cut2 c t)) (K.mul (cN K (sh2 c t)) (K.mul (pw K W3 n3) (pw K W2 n2)))
      = ev2 K X2 W2 X3 W3 n2 n3 t
  | [] => by
    show K.add K.zero (K.mul K.zero (K.mul (pw K W3 n3) (pw K W2 n2))) = K.zero
    generalize K.mul (pw K W3 n3) (pw K W2 n2) = w
    lib_ring
  | t :: r => by
    show K.add (K.add (K.mul (ev1 K X3 W3 n3 (cut1 c t)) (pw K W2 n2)) (K.mul X2 (evB K (ev1 K X3 W3 n3) X2 W2 r (n2 - 1))))
        (K.mul (cN K (sh1 c t)) (K.mul (pw K W3 n3) (pw K W2 n2))) =
      K.add (K.mul (ev1 K X3 W3 n3 t) (pw K W2 n2)) (K.mul X2 (evB K (ev1 K X3 W3 n3) X2 W2 r (n2 - 1)))
    rw [← ev_cut1 K c X3 W3 n3 t]
    generalize ev1 K X3 W3 n3 (cut1 c t) = a
    generalize cN K (sh1 c t) = d
    generalize pw K W3 n3 = w3
    generalize pw K W2 n2 = w2
    generalize evB K (ev1 K X3 W3 n3) X2 W2 r (n2 - 1) = v
    lib_ring

theorem nest_cut (c : Nat) (X1 W1 X2 W2 X3 W3 : R) (n1 n2 n3 : Nat) : ∀ T,
    K.add (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 (cut3 c T))
        (K.mul (cN K (sh3 c T)) (K.mul (K.mul (pw K W3 n3) (pw K W2 n2)) (pw K W1 n1)))
      = evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T
  | [] => by
    show K.add K.zero (K.mul K.zero (K.mul (K.mul (pw K W3 n3) (pw K W2 n2)) (pw K W1 n1))) = K.zero
    generalize K.mul (K.mul (pw K W3 n3) (pw K W2 n2)) (pw K W1 n1) = w
    lib_ring
  | t :: r => by
    show K.add (K.add (K.mul (ev2 K X2 W2 X3 W3 n2 n3 (cut2 c t)) (pw K W1 n1))
          (K.mul X1 (evB K (ev2 K X2 W2 X3 W3 n2 n3) X1 W1 r (n1 - 1))))
        (K.mul (cN K (sh2 c t)) (K.mul (K.mul (pw K W3 n3) (pw K W2 n2)) (pw K W1 n1))) =
      K.add (K.mul (ev2 K X2 W2 X3 W3 n2 n3 t) (pw K W1 n1)) (K.mul X1 (evB K (ev2 K X2 W2 X3 W3 n2 n3) X1 W1 r (n1 - 1)))
    rw [← ev_cut2 K c X2 W2 X3 W3 n2 n3 t]
    generalize ev2 K X2 W2 X3 W3 n2 n3 (cut2 c t) = a
    generalize cN K (sh2 c t) = d
    generalize pw K W3 n3 = w3
    generalize pw K W2 n2 = w2
    generalize pw K W1 n1 = w1
    generalize evB K (ev2 K X2 W2 X3 W3 n2 n3) X1 W1 r (n1 - 1) = v
    lib_ring

theorem pw_cN (d : Nat) : ∀ n, pw K (cN K d) n = cN K (d ^ n)
  | 0 => by
    show K.one = K.add K.one K.zero
    lib_ring
  | n + 1 => by
    show K.mul (pw K (cN K d) n) (cN K d) = cN K (d ^ n * d)
    rw [pw_cN d n, SU2CharExp.cN_mul K (d ^ n) d]

theorem pw_one : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K K.one n) K.one = K.one
    rw [pw_one n]
    lib_ring

variable (O : YMChain.ORing K)

/-- **margin of one piece**: T' the cut tensor, W the weight power of the outer variable, d the middle weight -/
theorem piece_marg (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P M e e' W : R) (CL S h c d : Nat)
    (hM : O.le K.zero M) (hP : K.mul (cN K (CL + 1)) P = K.mul (cN K S) (K.mul M e))
    (he : K.add e' (K.mul (cN K c) (K.mul (cN K d) W)) = e) (he' : O.le K.zero e')
    (hn : (CL + 1) * h = S * (c * d)) : O.le (K.mul (cN K h) (K.mul M W)) P := by
  have q := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 S) (O.mul_nonneg _ _ hM he')
  have hc : K.mul (cN K (CL + 1)) (cN K h) = K.mul (cN K S) (K.mul (cN K c) (cN K d)) := by
    rw [← SU2CharExp.cN_mul, hn, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  have e1 : K.mul (cN K S) (K.mul M e') = K.mul (cN K (CL + 1)) (K.add P (K.neg (K.mul (cN K h) (K.mul M W)))) := by
    have a1 : K.mul (cN K (CL + 1)) (K.add P (K.neg (K.mul (cN K h) (K.mul M W))))
        = K.add (K.mul (cN K (CL + 1)) P) (K.neg (K.mul (K.mul (cN K (CL + 1)) (cN K h)) (K.mul M W))) := by
      generalize cN K (CL + 1) = u
      generalize cN K h = v
      lib_ring
    rw [a1, hP, hc, ← he]
    generalize cN K S = s
    generalize cN K c = u
    generalize cN K d = v
    lib_ring
  rw [e1] at q
  have r := B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 CL) q
  have s := O.add_le_add _ _ _ _ r (O.le_refl (K.mul (cN K h) (K.mul M W)))
  generalize K.mul (cN K h) (K.mul M W) = y at s ⊢
  have e2 : K.add K.zero y = y := by lib_ring
  have e3 : K.add (K.add P (K.neg y)) y = P := by lib_ring
  rw [e2, e3] at s
  exact s

end VL3Marg

#print axioms VL3Marg.nest_cut
#print axioms VL3Marg.pw_cN
#print axioms VL3Marg.pw_one
#print axioms VL3Marg.piece_marg
