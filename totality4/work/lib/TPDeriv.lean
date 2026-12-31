/-
  lib/TPDeriv.lean — T46 shared library (G925a–b): Euler derivation δ = X·d/dX on the truncated polynomial ring ([Xᵈ] δA = d·[Xᵈ]A).

    W f i          i·f(i)
    cv_leibniz     Σ_{i+j=d} (i a_i) b_j + Σ a_i (j b_j) = d·Σ a_i b_j
    dlt            δA = build (d ↦ d·coeff A d)
    dlt_mul        δ(AB) = δA·B + A·δB          dlt_add, dlt_one, dlt_iota (constants map to 0)
    dlt_Xpow       δ(X^m) = m·X^m
    dlt_inv        uv = 1 ⇒ δv = −v²·δu
  (q∂_q of theta θ is Σ k² cᵏ q^{k²}: the basis for the closed form of the logarithmic derivative (agent3 request (2)).) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPChar

namespace LibTPDeriv
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar

variable {R : Type} (K : CRing R)

def W (f : Nat → R) (i : Nat) : R := K.mul (castN K i) (f i)

theorem cv_leibniz : ∀ (d : Nat) (f g : Nat → R),
    K.add (cv K (W K f) g d) (cv K f (W K g) d) = K.mul (castN K d) (cv K f g d)
  | 0, f, g => by
    show K.add (K.mul (K.mul K.zero (f 0)) (g 0)) (K.mul (f 0) (K.mul K.zero (g 0))) = K.mul K.zero (K.mul (f 0) (g 0))
    lib_ring
  | d + 1, f, g => by
    have ih := cv_leibniz d (fun i => f (i + 1)) g
    have e1 : cv K (fun i => W K f (i + 1)) g d
        = K.add (cv K (fun i => f (i + 1)) g d) (cv K (W K (fun i => f (i + 1))) g d) := by
      rw [← cv_add_l]
      exact cv_ext K d _ _ _ _ (fun i => by show K.mul (K.add K.one (castN K i)) (f (i + 1)) = K.add (f (i + 1)) (K.mul (castN K i) (f (i + 1))); lib_ring) (fun _ => rfl)
    show K.add (K.add (K.mul (W K f 0) (g (d + 1))) (cv K (fun i => W K f (i + 1)) g d))
        (K.add (K.mul (f 0) (W K g (d + 1))) (cv K (fun i => f (i + 1)) (W K g) d))
      = K.mul (K.add K.one (castN K d)) (K.add (K.mul (f 0) (g (d + 1))) (cv K (fun i => f (i + 1)) g d))
    rw [e1]
    have hx : cv K (W K (fun i => f (i + 1))) g d
        = K.add (K.mul (castN K d) (cv K (fun i => f (i + 1)) g d)) (K.neg (cv K (fun i => f (i + 1)) (W K g) d)) := by
      rw [← ih]; lib_ring
    rw [hx]
    show K.add (K.add (K.mul (K.mul K.zero (f 0)) (g (d + 1))) _) (K.add (K.mul (f 0) (K.mul (K.add K.one (castN K d)) (g (d + 1)))) _) = _
    lib_ring

variable (N : Nat)

def dlt (A : TP R N) : TP R N := build N (fun d => K.mul (castN K d) (coeff K N A d))

theorem coeff_dlt (A : TP R N) (d : Nat) (hd : d ≤ N) : coeff K N (dlt K N A) d = K.mul (castN K d) (coeff K N A d) :=
  coeff_build K N _ d hd

/-- **Leibniz.** -/
theorem dlt_mul (A B : TP R N) :
    dlt K N ((tpR K N).mul A B) = (tpR K N).add ((tpR K N).mul (dlt K N A) B) ((tpR K N).mul A (dlt K N B)) := by
  apply tp_ext K N
  intro d hd
  rw [coeff_dlt K N _ d hd, coeff_add K N _ _ d hd, coeff_mul K N _ _ d hd, coeff_mul K N _ _ d hd, coeff_mul K N _ _ d hd]
  show _ = K.add (cv K (coeff K N (build N (fun d => K.mul (castN K d) (coeff K N A d)))) (coeff K N B) d)
    (cv K (coeff K N A) (coeff K N (build N (fun d => K.mul (castN K d) (coeff K N B d)))) d)
  rw [cv_build_l K N _ _ d hd, cv_build_r K N _ _ d hd]
  exact (cv_leibniz K d _ _).symm

theorem dlt_add (A B : TP R N) : dlt K N ((tpR K N).add A B) = (tpR K N).add (dlt K N A) (dlt K N B) := by
  apply tp_ext K N
  intro d hd
  rw [coeff_dlt K N _ d hd, coeff_add K N _ _ d hd, coeff_add K N _ _ d hd, coeff_dlt K N _ d hd, coeff_dlt K N _ d hd]
  lib_ring

theorem dlt_iota (c : R) : dlt K N (iota K N c) = (tpR K N).zero := by
  apply tp_ext K N
  intro d hd
  rw [coeff_dlt K N _ d hd, coeff_zero K N d hd]
  show K.mul (castN K d) (coeff K N (build N (dl K c)) d) = K.zero
  rw [coeff_build K N _ d hd]
  cases d with
  | zero => show K.mul K.zero c = K.zero; lib_ring
  | succ d => show K.mul _ K.zero = K.zero; lib_ring

theorem dlt_one : dlt K N (tpR K N).one = (tpR K N).zero := dlt_iota K N K.one

theorem dlt_Xpow (m : Nat) : dlt K N (pw (tpR K N) (X K N) m) = (tpR K N).mul (iota K N (castN K m)) (pw (tpR K N) (X K N) m) := by
  apply tp_ext K N
  intro d hd
  rw [coeff_dlt K N _ d hd, coeff_iota_mul K N _ _ d hd, coeff_X_pow K N m d hd]
  show K.mul (castN K d) (LibLegSum.indK _ (decide (d = m))) = K.mul (castN K m) (LibLegSum.indK _ (decide (d = m)))
  cases Nat.decEq d m with
  | isTrue e => rw [e]
  | isFalse e => rw [decide_eq_false e]; show K.mul _ K.zero = K.mul _ K.zero; lib_ring

/-- **Derivative of the inverse.** uv = 1 ⇒ δv = −v²δu. -/
theorem dlt_inv (u v : TP R N) (h : (tpR K N).mul u v = (tpR K N).one) :
    dlt K N v = (tpR K N).neg ((tpR K N).mul ((tpR K N).mul v v) (dlt K N u)) := by
  have h0 := congrArg (dlt K N) h
  rw [dlt_mul, dlt_one] at h0
  -- δu·v + u·δv = 0 ⇒ (×v) v·δu·v + (uv)δv = 0
  have e : dlt K N v = (tpR K N).mul ((tpR K N).mul u v) (dlt K N v) := by rw [h]; exact ((tpR K N).one_mul _).symm
  rw [e]
  have h1 : (tpR K N).mul v ((tpR K N).add ((tpR K N).mul (dlt K N u) v) ((tpR K N).mul u (dlt K N v))) = (tpR K N).mul v (tpR K N).zero := by
    rw [h0]
  generalize dlt K N u = du at h1 ⊢
  generalize dlt K N v = dv at h1 ⊢
  have hz : (tpR K N).mul v (tpR K N).zero = (tpR K N).zero := by lib_ring
  rw [hz] at h1
  have : (tpR K N).mul ((tpR K N).mul u v) dv
      = (tpR K N).add ((tpR K N).mul v ((tpR K N).add ((tpR K N).mul du v) ((tpR K N).mul u dv)))
          ((tpR K N).neg ((tpR K N).mul ((tpR K N).mul v v) du)) := by lib_ring
  rw [this, h1]; lib_ring

end LibTPDeriv

#print axioms LibTPDeriv.cv_leibniz
#print axioms LibTPDeriv.dlt_mul
#print axioms LibTPDeriv.dlt_iota
#print axioms LibTPDeriv.dlt_Xpow
#print axioms LibTPDeriv.dlt_inv

#print axioms LibTPDeriv.coeff_dlt
#print axioms LibTPDeriv.dlt_add
#print axioms LibTPDeriv.dlt_one
