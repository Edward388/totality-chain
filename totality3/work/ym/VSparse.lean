/-
  ym/VSparse — T45, G56e-4b5f (a)(I): sparse polynomials as dense Bernstein input lists.
  A monomial (e, f, c) with e + f = n becomes the dense list  0^e · [c] · 0^f  of length n + 1, and
      evB X W (mono e f c) (f + e) = ev0 c · X^e · W^f                       (ev_mono)
  A sparse list of monomials, all of total degree n, is summed into one dense list with zipAdd:
      evB X W (dense ms) n = Σ ev0 c · X^e · W^f                             (ev_dense)
  Lean 4 core only, no axioms.
-/
import ym.PolyBox

namespace VSparse

open DetChain PolyBox LibRing

variable {R : Type} (K : CRing R)

def zeros : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (0, 0) :: zeros k

def mono (e f : Nat) (c : Nat × Nat) : List (Nat × Nat) := zeros e ++ c :: zeros f

theorem ev00 : ev0 K (0, 0) = K.zero := by
  show K.add K.zero (K.neg K.zero) = K.zero
  lib_ring

theorem ev_zeros (X W : R) : ∀ k n, evB K (ev0 K) X W (zeros k) n = K.zero
  | 0, _ => rfl
  | k + 1, n => by
    show K.add (K.mul (ev0 K (0, 0)) (pw K W n)) (K.mul X (evB K (ev0 K) X W (zeros k) (n - 1))) = K.zero
    rw [ev00, ev_zeros X W k (n - 1)]
    lib_ring

theorem ev_mono (X W : R) (c : Nat × Nat) (f : Nat) : ∀ e,
    evB K (ev0 K) X W (mono e f c) (f + e) = K.mul (K.mul (ev0 K c) (pw K X e)) (pw K W f)
  | 0 => by
    show K.add (K.mul (ev0 K c) (pw K W f)) (K.mul X (evB K (ev0 K) X W (zeros f) (f - 1))) = _
    rw [ev_zeros]
    show _ = K.mul (K.mul (ev0 K c) K.one) (pw K W f)
    lib_ring
  | e + 1 => by
    show K.add (K.mul (ev0 K (0, 0)) (pw K W (f + e + 1))) (K.mul X (evB K (ev0 K) X W (mono e f c) (f + e))) = _
    rw [ev00, ev_mono X W c f e]
    show _ = K.mul (K.mul (ev0 K c) (K.mul (pw K X e) X)) (pw K W f)
    generalize ev0 K c = a; generalize pw K X e = p; generalize pw K W f = q
    lib_ring

/-- sparse monomial list: (e, f, c) -/
def dense : List (Nat × Nat × (Nat × Nat)) → List (Nat × Nat)
  | [] => []
  | (e, f, c) :: r => zipAdd add0 (mono e f c) (dense r)

def val (X W : R) : List (Nat × Nat × (Nat × Nat)) → R
  | [] => K.zero
  | (e, f, c) :: r => K.add (K.mul (K.mul (ev0 K c) (pw K X e)) (pw K W f)) (val X W r)

/-- every monomial has total degree n (computable) -/
def degOK (n : Nat) : List (Nat × Nat × (Nat × Nat)) → Bool
  | [] => true
  | (e, f, _) :: r => Nat.beq (f + e) n && degOK n r

theorem ev_dense (X W : R) (n : Nat) : ∀ ms, degOK n ms = true →
    evB K (ev0 K) X W (dense ms) n = val K X W ms
  | [], _ => rfl
  | (e, f, c) :: r, h => by
    have hn : f + e = n := Nat.eq_of_beq_eq_true (RingZ.and_l h)
    show evB K (ev0 K) X W (zipAdd add0 (mono e f c) (dense r)) n = _
    rw [ev_zip K add0 (ev0 K) (hadd0 K) X W, ev_dense X W n r (RingZ.and_r h), ← hn, ev_mono]
    rfl

end VSparse

#print axioms VSparse.ev00
#print axioms VSparse.ev_zeros
#print axioms VSparse.ev_mono
#print axioms VSparse.ev_dense
