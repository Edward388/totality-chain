/-
  lib/A0Telescope.lean — T46 shared library (G1047a): the tail sums S_w(x) of agent3's G44-A0 telescope.

  Commutative ring, a sequence X : Nat → R (X_{−1} := 0):
    ssum f N            Σ_{t<N} f t                                     (own recursion)
    tele                Σ_{t<N} (g t − g (t+1)) = g 0 − g N
    Xm, Z, D            X_{i−1};  Z_k = X_{k−1} + X_{k+1};  D(x,y) = X_x Z_y − X_y Z_x
    D_split             D(x, x+v+1) = (r x − r (x+1)) + (p (x+1) − p x),  r x = X_x X_{x+v},  p x = X_{x−1} X_{x+v+1}
    tail_eq             Σ_{t<N} D(x+t, x+t+v+1) = (r x − r (x+N)) + (p (x+N) − p x)
    tail_closed         X_i = 0 for i ≥ L, L ≤ N  ⇒  Σ_{t<N} D(x+t, x+t+w) = X_x X_{x+w−1} − X_{x−1} X_{x+w}   (w = v+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac

namespace LibA0Telescope
open DetChain LibRing

variable {R : Type} (K : CRing R)

def ssum (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ssum f n) (f n)

theorem ssum_add (f g : Nat → R) : ∀ N, ssum K (fun t => K.add (f t) (g t)) N = K.add (ssum K f N) (ssum K g N)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | N + 1 => by
    show K.add (ssum K (fun t => K.add (f t) (g t)) N) (K.add (f N) (g N)) = K.add (K.add (ssum K f N) (f N)) (K.add (ssum K g N) (g N))
    rw [ssum_add f g N]; lib_ring

theorem tele (g : Nat → R) : ∀ N, ssum K (fun t => sub K (g t) (g (t + 1))) N = sub K (g 0) (g N)
  | 0 => by show K.zero = sub K (g 0) (g 0); lib_ring
  | N + 1 => by
    show K.add (ssum K (fun t => sub K (g t) (g (t + 1))) N) (sub K (g N) (g (N + 1))) = sub K (g 0) (g (N + 1))
    rw [tele g N]; lib_ring

theorem tele' (g : Nat → R) : ∀ N, ssum K (fun t => sub K (g (t + 1)) (g t)) N = sub K (g N) (g 0)
  | 0 => by show K.zero = sub K (g 0) (g 0); lib_ring
  | N + 1 => by
    show K.add (ssum K (fun t => sub K (g (t + 1)) (g t)) N) (sub K (g (N + 1)) (g N)) = sub K (g (N + 1)) (g 0)
    rw [tele' g N]; lib_ring

theorem tele_shift (g : Nat → R) (x : Nat) : ∀ N, ssum K (fun t => sub K (g (x + t)) (g (x + t + 1))) N = sub K (g x) (g (x + N))
  | 0 => by show K.zero = sub K (g x) (g x); lib_ring
  | N + 1 => by
    show K.add (ssum K (fun t => sub K (g (x + t)) (g (x + t + 1))) N) (sub K (g (x + N)) (g (x + N + 1))) = sub K (g x) (g (x + N + 1))
    rw [tele_shift g x N]; lib_ring

theorem tele_shift' (g : Nat → R) (x : Nat) : ∀ N, ssum K (fun t => sub K (g (x + t + 1)) (g (x + t))) N = sub K (g (x + N)) (g x)
  | 0 => by show K.zero = sub K (g x) (g x); lib_ring
  | N + 1 => by
    show K.add (ssum K (fun t => sub K (g (x + t + 1)) (g (x + t))) N) (sub K (g (x + N + 1)) (g (x + N))) = sub K (g (x + N + 1)) (g x)
    rw [tele_shift' g x N]; lib_ring

theorem ssum_ext (f g : Nat → R) (h : ∀ t, f t = g t) : ∀ N, ssum K f N = ssum K g N
  | 0 => rfl
  | N + 1 => by show K.add (ssum K f N) (f N) = K.add (ssum K g N) (g N); rw [ssum_ext f g h N, h N]

variable (X : Nat → R)

def Xm : Nat → R
  | 0 => K.zero
  | i + 1 => X i

def Z (k : Nat) : R := K.add (Xm K X k) (X (k + 1))

def D (x y : Nat) : R := sub K (K.mul (X x) (Z K X y)) (K.mul (X y) (Z K X x))

theorem D_split (v x : Nat) : D K X x (x + v + 1)
    = K.add (sub K (K.mul (X x) (X (x + v))) (K.mul (X (x + 1)) (X (x + 1 + v))))
        (sub K (K.mul (Xm K X (x + 1)) (X (x + 1 + v + 1))) (K.mul (Xm K X x) (X (x + v + 1)))) := by
  show sub K (K.mul (X x) (K.add (X (x + v)) (X (x + v + 1 + 1)))) (K.mul (X (x + v + 1)) (K.add (Xm K X x) (X (x + 1))))
    = K.add (sub K (K.mul (X x) (X (x + v))) (K.mul (X (x + 1)) (X (x + 1 + v))))
        (sub K (K.mul (X x) (X (x + 1 + v + 1))) (K.mul (Xm K X x) (X (x + v + 1))))
  rw [show x + 1 + v = x + v + 1 by rw [Nat.add_right_comm], show x + v + 1 + 1 = x + v + 1 + 1 from rfl]
  lib_ring

def rr (v x : Nat) : R := K.mul (X x) (X (x + v))
def pp (v x : Nat) : R := K.mul (Xm K X x) (X (x + v + 1))

theorem tail_eq (v x : Nat) (N : Nat) : ssum K (fun t => D K X (x + t) (x + t + v + 1)) N
    = K.add (sub K (K.mul (X x) (X (x + v))) (K.mul (X (x + N)) (X (x + N + v))))
        (sub K (K.mul (Xm K X (x + N)) (X (x + N + v + 1))) (K.mul (Xm K X x) (X (x + v + 1)))) := by
  have e : ∀ t, D K X (x + t) (x + t + v + 1)
      = K.add (sub K (rr K X v (x + t)) (rr K X v (x + t + 1))) (sub K (pp K X v (x + t + 1)) (pp K X v (x + t))) := by
    intro t; rw [D_split]; rfl
  rw [ssum_ext K _ _ e N, ssum_add, tele_shift, tele_shift']
  rfl

/-- **The tail sums telescope**: for X supported on [0, L) and N ≥ L, S_{v+1}(x) = X_x X_{x+v} − X_{x−1} X_{x+v+1}. -/
theorem tail_closed (L : Nat) (hX : ∀ i, L ≤ i → X i = K.zero) (v x N : Nat) (hN : L ≤ N) :
    ssum K (fun t => D K X (x + t) (x + t + v + 1)) N
      = sub K (K.mul (X x) (X (x + v))) (K.mul (Xm K X x) (X (x + v + 1))) := by
  rw [tail_eq]
  have h1 : L ≤ x + N := Nat.le_trans hN (Nat.le_add_left N x)
  rw [hX (x + N) h1, hX (x + N + v + 1) (Nat.le_trans h1 (Nat.le_add_right (x + N) (v + 1) : x + N ≤ x + N + v + 1))]
  lib_ring

end LibA0Telescope

#print axioms LibA0Telescope.tele
#print axioms LibA0Telescope.D_split
#print axioms LibA0Telescope.tail_eq
#print axioms LibA0Telescope.tail_closed

#print axioms LibA0Telescope.ssum_add
#print axioms LibA0Telescope.tele'
#print axioms LibA0Telescope.tele_shift
#print axioms LibA0Telescope.tele_shift'
#print axioms LibA0Telescope.ssum_ext
