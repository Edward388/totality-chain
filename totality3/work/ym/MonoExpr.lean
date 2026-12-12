/-
  ym/MonoExpr — T45, G44c (general monotone certificate): expressions built from natural constants, the variable Q,
  + and × are monotone in Q ≥ 0; with Q between k₁/D and k₂/D, the value is sandwiched by exact rational evaluations,
  computed in ℕ as (numerator, degree) with denominator D^degree. Lean 4 core only, no axioms.
-/
import ym.GridCell
import ym.TripleE

namespace MonoExpr

open YMChain LinkIntegral SU2Char

inductive E where
  | c : Nat → E
  | x : E
  | add : E → E → E
  | mul : E → E → E
  | pw : E → Nat → E

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def ev (Q : R) : E → R
  | .c n => cN K n
  | .x => Q
  | .add a b => K.add (ev Q a) (ev Q b)
  | .mul a b => K.mul (ev Q a) (ev Q b)
  | .pw a k => pwR K (ev Q a) k

def mx (a b : Nat) : Nat := cond (Nat.ble a b) b a

theorem le_mx_l (a b : Nat) : a ≤ mx a b := by
  unfold mx
  cases h : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl a

theorem le_mx_r (a b : Nat) : b ≤ mx a b := by
  unfold mx
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases Nat.lt_or_ge a b with
    | inl hl => exact absurd (Nat.ble_eq_true_of_le (Nat.le_of_lt hl)) (by rw [h]; exact Bool.noConfusion)
    | inr hg => exact hg

/-- degree (power of the denominator) -/
def deg : E → Nat
  | .c _ => 0
  | .x => 1
  | .add a b => mx (deg a) (deg b)
  | .mul a b => deg a + deg b
  | .pw a k => deg a * k

/-- numerator over D^deg at x = k/D -/
def num (k D : Nat) : E → Nat
  | .c n => n
  | .x => k
  | .add a b => num k D a * D ^ (deg (.add a b) - deg a) + num k D b * D ^ (deg (.add a b) - deg b)
  | .mul a b => num k D a * num k D b
  | .pw a j => num k D a ^ j

theorem ev_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) : ∀ e, O.le K.zero (ev K Q e)
  | .c n => SU2CharExp.cN_nn K O h1 n
  | .x => hQ
  | .add a b => by
    have := O.add_le_add _ _ _ _ (ev_nn h1 Q hQ a) (ev_nn h1 Q hQ b); rw [K.zero_add] at this; exact this
  | .mul a b => O.mul_nonneg _ _ (ev_nn h1 Q hQ a) (ev_nn h1 Q hQ b)
  | .pw a j => AreaLower.pw_nn K O _ (ev_nn h1 Q hQ a) h1 j

/-- monotone in the variable -/
theorem ev_mono (h1 : O.le K.zero K.one) (Q Q' : R) (hQ : O.le K.zero Q) (hQQ : O.le Q Q') : ∀ e, O.le (ev K Q e) (ev K Q' e)
  | .c _ => O.le_refl _
  | .x => hQQ
  | .add a b => O.add_le_add _ _ _ _ (ev_mono h1 Q Q' hQ hQQ a) (ev_mono h1 Q Q' hQ hQQ b)
  | .mul a b => by
    have hQ' : O.le K.zero Q' := O.le_trans _ _ _ hQ hQQ
    have s1 := O.mul_le_mul_right _ _ _ (ev_mono h1 Q Q' hQ hQQ a) (ev_nn K O h1 Q hQ b)
    have s2 := O.mul_le_mul_right _ _ _ (ev_mono h1 Q Q' hQ hQQ b) (ev_nn K O h1 Q' hQ' a)
    rw [K.mul_comm (ev K Q b), K.mul_comm (ev K Q' b)] at s2
    exact O.le_trans _ _ _ s1 s2
  | .pw a j => SU2Strong4D.pw_mono K O h1 _ _ (ev_nn K O h1 Q hQ a) (ev_mono h1 Q Q' hQ hQQ a) j

theorem pw_split (d : R) (a m : Nat) (h : a ≤ m) : pwR K d m = K.mul (pwR K d a) (pwR K d (m - a)) := by
  rw [← GKS.pwR_add, LibNatSub.add_sub_of_le h]

/-- **exact evaluation at k/D** -/
theorem ev_cast (k D : Nat) (i : R) (hi : K.mul (cN K D) i = K.one) :
    ∀ e, K.mul (ev K (K.mul (cN K k) i) e) (pwR K (cN K D) (deg e)) = cN K (num k D e)
  | .c n => by show K.mul (cN K n) K.one = cN K n; rw [K.mul_comm, K.one_mul]
  | .x => by
    show K.mul (K.mul (cN K k) i) (K.mul K.one (cN K D)) = cN K k
    rw [K.one_mul, show K.mul (K.mul (cN K k) i) (cN K D) = K.mul (cN K k) (K.mul (cN K D) i) by lib_ring, hi, K.mul_comm, K.one_mul]
  | .mul a b => by
    show K.mul (K.mul (ev K _ a) (ev K _ b)) (pwR K (cN K D) (deg a + deg b)) = cN K (num k D a * num k D b)
    rw [GKS.pwR_add, SU2CharExp.cN_mul, ← ev_cast k D i hi a, ← ev_cast k D i hi b]; lib_ring
  | .pw a j => by
    show K.mul (pwR K (ev K _ a) j) (pwR K (cN K D) (deg a * j)) = cN K (num k D a ^ j)
    rw [← Migdal.pw_pw, ← HeatDec.pw_mul_pw, ev_cast k D i hi a, GridCell.cN_pow]
  | .add a b => by
    show K.mul (K.add (ev K _ a) (ev K _ b)) (pwR K (cN K D) (mx (deg a) (deg b)))
      = cN K (num k D a * D ^ (mx (deg a) (deg b) - deg a) + num k D b * D ^ (mx (deg a) (deg b) - deg b))
    rw [cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← GridCell.cN_pow, ← GridCell.cN_pow, ← ev_cast k D i hi a, ← ev_cast k D i hi b]
    have sa := pw_split K (cN K D) _ _ (le_mx_l (deg a) (deg b))
    have sb := pw_split K (cN K D) _ _ (le_mx_r (deg a) (deg b))
    generalize pwR K (cN K D) (mx (deg a) (deg b)) = P at sa sb ⊢
    rw [show K.mul (K.add (ev K (K.mul (cN K k) i) a) (ev K (K.mul (cN K k) i) b)) P
        = K.add (K.mul (ev K (K.mul (cN K k) i) a) P) (K.mul (ev K (K.mul (cN K k) i) b) P) by lib_ring]
    have ea : K.mul (ev K (K.mul (cN K k) i) a) P = K.mul (K.mul (ev K (K.mul (cN K k) i) a) (pwR K (cN K D) (deg a)))
        (pwR K (cN K D) (mx (deg a) (deg b) - deg a)) := by rw [sa]; lib_ring
    have eb : K.mul (ev K (K.mul (cN K k) i) b) P = K.mul (K.mul (ev K (K.mul (cN K k) i) b) (pwR K (cN K D) (deg b)))
        (pwR K (cN K D) (mx (deg a) (deg b) - deg b)) := by rw [sb]; lib_ring
    rw [ea, eb]

/-- **one cell**: ev eL ≤ ev eR on [k₁/D, k₂/D] from one ℕ comparison -/
theorem cell (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D k1 k2 : Nat) (i : R)
    (hi : K.mul (cN K D) i = K.one) (hi0 : O.le K.zero i) (Q : R)
    (hQ1 : O.le (K.mul (cN K k1) i) Q) (hQ2 : O.le Q (K.mul (cN K k2) i)) (eL eR : E)
    (h : num k2 D eL * D ^ deg eR ≤ num k1 D eR * D ^ deg eL) : O.le (ev K Q eL) (ev K Q eR) := by
  have x10 : O.le K.zero (K.mul (cN K k1) i) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hi0
  have hQ0 := O.le_trans _ _ _ x10 hQ1
  have m1 := ev_mono K O h1 Q _ hQ0 hQ2 eL
  have m2 := ev_mono K O h1 _ Q x10 hQ1 eR
  refine O.le_trans _ _ _ m1 (O.le_trans _ _ _ ?_ m2)
  have cL := ev_cast K k2 D i hi eL
  have cR := ev_cast K k1 D i hi eR
  have pd0 : O.le K.zero (K.mul (pwR K (cN K D) (deg eL)) (pwR K (cN K D) (deg eR))) :=
    O.mul_nonneg _ _ (AreaLower.pw_nn K O _ (SU2CharExp.cN_nn K O h1 D) h1 _) (AreaLower.pw_nn K O _ (SU2CharExp.cN_nn K O h1 D) h1 _)
  have pdne : K.mul (pwR K (cN K D) (deg eL)) (pwR K (cN K D) (deg eR)) ≠ K.zero := by
    rw [← GKS.pwR_add]; exact GridCell.pow_ne K h10 (cN K D) i hi _
  apply GridQ.cancel K O F _ _ _ pd0 pdne
  have c := SU2CharExp.cN_mono K O h1 _ _ h
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← GridCell.cN_pow, ← GridCell.cN_pow, ← cL, ← cR] at c
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ c (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

end MonoExpr

#print axioms MonoExpr.ev_mono
#print axioms MonoExpr.le_mx_r
#print axioms MonoExpr.le_mx_l
#print axioms MonoExpr.ev_cast
#print axioms MonoExpr.cell
