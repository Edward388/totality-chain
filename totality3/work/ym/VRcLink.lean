/-
  ym/VRcLink — T45, G56e-4b5f (a)(I): from a one-cell kernel check to 0 ≤ p(Z) for a sparse polynomial p.
  The certificate data is the unscaled sparse list ms; scale D multiplies the coefficient of Z^e by D^(n−e), so that
      val (D·Z) 1 (scale D ms) = D^n · val Z 1 ms                               (val_scale)
  and with X = (l+d+1)·Z, cell X ∈ [l, l+d+1]:
      check1 l (d+1) n (dense (scale (l+d+1) ms)) = true,  l ≤ (l+d+1)Z ≤ l+d+1  ⇒  0 ≤ val Z 1 ms   (cert)
  Lean 4 core only, no axioms.
-/
import ym.VBox1
import ym.VSparse
import ym.B2Box

namespace VRcLink

open DetChain PolyBox VSparse SU2Char LibRing

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

def scale (D : Nat) : List (Nat × Nat × (Nat × Nat)) → List (Nat × Nat × (Nat × Nat))
  | [] => []
  | (e, f, c) :: r => (e, f, smul0 (Nat.pow D f) c) :: scale D r

theorem deg_scale (D n : Nat) : ∀ ms, degOK n (scale D ms) = degOK n ms
  | [] => rfl
  | (e, f, c) :: r => by
    show (Nat.beq (f + e) n && degOK n (scale D r)) = (Nat.beq (f + e) n && degOK n r)
    rw [deg_scale D n r]

theorem pw_add (a : R) (f : Nat) : ∀ e, pw K a (f + e) = K.mul (pw K a f) (pw K a e)
  | 0 => by show pw K a f = K.mul (pw K a f) K.one; lib_ring
  | e + 1 => by
    show K.mul (pw K a (f + e)) a = K.mul (pw K a f) (K.mul (pw K a e) a)
    rw [pw_add a f e]
    generalize pw K a f = p; generalize pw K a e = q
    lib_ring

theorem cN_pow (D : Nat) : ∀ f, cN K (Nat.pow D f) = pw K (cN K D) f
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | f + 1 => by
    show cN K (Nat.pow D f * D) = K.mul (pw K (cN K D) f) (cN K D)
    rw [SU2CharExp.cN_mul, cN_pow D f]

theorem pw_one : ∀ f, pw K K.one f = K.one
  | 0 => rfl
  | f + 1 => by
    show K.mul (pw K K.one f) K.one = K.one
    rw [pw_one f]; lib_ring

theorem val_scale (D n : Nat) (Z : R) : ∀ ms, degOK n ms = true →
    val K (K.mul (cN K D) Z) K.one (scale D ms) = K.mul (pw K (cN K D) n) (val K Z K.one ms)
  | [], _ => by show K.zero = K.mul _ K.zero; lib_ring
  | (e, f, c) :: r, h => by
    have hn : f + e = n := Nat.eq_of_beq_eq_true (RingZ.and_l h)
    show K.add (K.mul (K.mul (ev0 K (smul0 (Nat.pow D f) c)) (pw K (K.mul (cN K D) Z) e)) (pw K K.one f))
        (val K (K.mul (cN K D) Z) K.one (scale D r))
      = K.mul (pw K (cN K D) n) (K.add (K.mul (K.mul (ev0 K c) (pw K Z e)) (pw K K.one f)) (val K Z K.one r))
    rw [val_scale D n Z r (RingZ.and_r h), hsm0, cN_pow, PolyBox.pw_mul, pw_one, ← hn, pw_add]
    generalize ev0 K c = a; generalize pw K (cN K D) f = u; generalize pw K (cN K D) e = v
    generalize pw K Z e = w; generalize val K Z K.one r = t
    lib_ring

theorem cert (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Z : R) (l d n : Nat)
    (ms : List (Nat × Nat × (Nat × Nat))) (hdeg : degOK n ms = true)
    (hc : VBox1.check1 l (d + 1) n (dense (scale (l + (d + 1)) ms)) = true)
    (hlo : O.le (cN K l) (K.mul (cN K (l + (d + 1))) Z)) (hhi : O.le (K.mul (cN K (l + (d + 1))) Z) (cN K (l + (d + 1)))) :
    O.le K.zero (val K Z K.one ms) := by
  have hb := VBox1.box1_nn K O h1 (K.mul (cN K (l + (d + 1))) Z) K.one
    (K.add (K.mul (cN K (l + (d + 1))) Z) (K.neg (cN K l)))
    (K.add (cN K (l + (d + 1))) (K.neg (K.mul (cN K (l + (d + 1))) Z))) l (d + 1) n
    (by generalize K.mul (cN K (l + (d + 1))) Z = X; generalize cN K l = c; lib_ring)
    (by rw [cN_add K l (d + 1)]; generalize K.mul (K.add (cN K l) (cN K (d + 1))) Z = X
        generalize cN K l = c; generalize cN K (d + 1) = c'; lib_ring)
    (B2Box.sub_nn K O _ _ hlo) (B2Box.sub_nn K O _ _ hhi) _ hc
  rw [ev_dense K _ _ n _ (by rw [deg_scale]; exact hdeg), val_scale K _ n Z ms hdeg, ← K.mul_assoc] at hb
  have hP := B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 d) n)
    (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 (l + d)) n)
  exact B2Box.nn_cancel K O _ _ hP hb

end VRcLink

#print axioms VRcLink.deg_scale
#print axioms VRcLink.pw_add
#print axioms VRcLink.cN_pow
#print axioms VRcLink.pw_one
#print axioms VRcLink.val_scale
#print axioms VRcLink.cert
