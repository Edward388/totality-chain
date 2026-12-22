/-
  T330 piece 2595. found/Pnp2595 -- W53 correction, piece R2: the MOD_{2^nu} test as a XOR of monomials.
  For the IKK construction (arXiv:2106.02947, Prop. 3.1 and eq. (1); original checked) one needs, over F_2, a polynomial of
  degree < 2^nu in y_i that is 0 exactly when the number z of true y_i is divisible by 2^nu. This module proves it
  (derived here, Lucas for p = 2): the XOR over all index sets S with 1 <= |S| <= 2^nu - 1 of AND_{i in S} y_i equals
  [z not 0 mod 2^nu] (xor_test). Parts: cb n k = parity of the binomial n choose k by Pascal's rule; Lucas cases
  (luc00, luc01, luc10, luc11); cb w (2^nu - 1) = [w + 1 divisible by 2^nu] (cb_mm); the prefix XOR ps telescopes
  (ps_succ); xor_sub: XOR over size-s subsets of [n] of the AND is cb (count) s.
    * cb, cb_zero, cb_two, cb_two1, ev, hf, ev_dbl, hf_dbl, ev_dbl1, hf_dbl1, dz, par_split, luc00, luc01, luc10,
      luc11, mm, cb_mm, ps, ps_succ, ps_zero, dz_zero, ps_dz, andL, sub, cntY, xorB_and, xor_sub, xorR, xorR_eq, xor_test.
  CIC dependence: none.
-/
import found.Pnp2593
namespace Found.Pnp2595
set_option autoImplicit false
open Found.Pnp2593 (xorB xorB_app xorB_map xorB_congr)

/-- Parity of the binomial coefficient n choose k. -/
def cb : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => true
  | n + 1, k + 1 => xor (cb n k) (cb n (k + 1))

theorem cb_zero : forall n, cb n 0 = true
  | 0 => rfl
  | _ + 1 => rfl

theorem cb_two (n k : Nat) : cb (n + 2) (k + 2) = xor (cb n k) (cb n (k + 2)) := by
  show xor (xor (cb n k) (cb n (k + 1))) (xor (cb n (k + 1)) (cb n (k + 2))) = _
  cases cb n k <;> cases cb n (k + 1) <;> cases cb n (k + 2) <;> rfl

theorem cb_two1 (n : Nat) : cb (n + 2) 1 = cb n 1 := by
  show xor (cb (n + 1) 0) (xor (cb n 0) (cb n 1)) = _
  rw [cb_zero, cb_zero]; cases cb n 1 <;> rfl

def ev : Nat -> Bool
  | 0 => true
  | 1 => false
  | n + 2 => ev n

def hf : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => hf n + 1

theorem ev_dbl : forall a, ev (2 * a) = true
  | 0 => rfl
  | a + 1 => by show ev (2 * a + 2) = true; exact ev_dbl a
theorem hf_dbl : forall a, hf (2 * a) = a
  | 0 => rfl
  | a + 1 => by show hf (2 * a + 2) = a + 1; show hf (2 * a) + 1 = a + 1; rw [hf_dbl a]
theorem ev_dbl1 : forall a, ev (2 * a + 1) = false
  | 0 => rfl
  | a + 1 => by show ev (2 * a + 1 + 2) = false; exact ev_dbl1 a
theorem hf_dbl1 : forall a, hf (2 * a + 1) = a
  | 0 => rfl
  | a + 1 => by show hf (2 * a + 1 + 2) = a + 1; show hf (2 * a + 1) + 1 = a + 1; rw [hf_dbl1 a]

/-- dz nu z: z is divisible by 2^nu. -/
def dz : Nat -> Nat -> Bool
  | 0, _ => true
  | nu + 1, z => ev z && dz nu (hf z)

theorem par_split : forall w, (exists a, w = 2 * a) \/ (exists a, w = 2 * a + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | w + 1 => by
    cases par_split w with
    | inl h => obtain ⟨a, e⟩ := h; exact Or.inr ⟨a, by rw [e]⟩
    | inr h => obtain ⟨a, e⟩ := h; exact Or.inl ⟨a + 1, by rw [e]; rfl⟩

theorem luc00 : forall a c, cb (2 * a) (2 * c) = cb a c
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => by rw [cb_zero, cb_zero]
  | a + 1, c + 1 => by
    show cb (2 * a + 2) (2 * c + 2) = _
    rw [cb_two, luc00 a c]
    show xor (cb a c) (cb (2 * a) (2 * (c + 1))) = _
    rw [luc00 a (c + 1)]; rfl

theorem luc01 : forall a c, cb (2 * a) (2 * c + 1) = false
  | 0, _ => rfl
  | a + 1, 0 => by show cb (2 * a + 2) 1 = false; rw [cb_two1]; exact luc01 a 0
  | a + 1, c + 1 => by
    show cb (2 * a + 2) (2 * c + 1 + 2) = false
    rw [cb_two, luc01 a c]
    show xor false (cb (2 * a) (2 * (c + 1) + 1)) = false
    rw [luc01 a (c + 1)]; rfl

theorem luc10 (a : Nat) : forall c, cb (2 * a + 1) (2 * c) = cb a c
  | 0 => by rw [cb_zero, cb_zero]
  | c + 1 => by
    show xor (cb (2 * a) (2 * c + 1)) (cb (2 * a) (2 * (c + 1))) = _
    rw [luc01, luc00]; cases cb a (c + 1) <;> rfl

theorem luc11 (a c : Nat) : cb (2 * a + 1) (2 * c + 1) = cb a c := by
  show xor (cb (2 * a) (2 * c)) (cb (2 * a) (2 * c + 1)) = _
  rw [luc00, luc01]; cases cb a c <;> rfl

/-- mm nu = 2^nu - 1. -/
def mm : Nat -> Nat
  | 0 => 0
  | nu + 1 => 2 * mm nu + 1

/-- **cb w (2^nu - 1) is the test [2^nu divides w + 1].** -/
theorem cb_mm : forall nu w, cb w (mm nu) = dz nu (w + 1)
  | 0, w => cb_zero w
  | nu + 1, w => by
    show cb w (2 * mm nu + 1) = (ev (w + 1) && dz nu (hf (w + 1)))
    cases par_split w with
    | inl h =>
      obtain ⟨a, e⟩ := h
      rw [e, luc01, ev_dbl1]; rfl
    | inr h =>
      obtain ⟨a, e⟩ := h
      rw [e, luc11, cb_mm nu a]
      have e1 : 2 * a + 1 + 1 = 2 * (a + 1) := rfl
      rw [e1, ev_dbl, hf_dbl]; rfl

/-- Prefix XOR of cb z s over s < m. -/
def ps (z : Nat) : Nat -> Bool
  | 0 => false
  | m + 1 => xor (ps z m) (cb z m)

theorem ps_succ (z : Nat) : forall m, ps (z + 1) (m + 1) = cb z m
  | 0 => by show xor false (cb (z + 1) 0) = cb z 0; rw [cb_zero, cb_zero]; rfl
  | m + 1 => by
    show xor (ps (z + 1) (m + 1)) (xor (cb z m) (cb z (m + 1))) = cb z (m + 1)
    rw [ps_succ z m]; cases cb z m <;> cases cb z (m + 1) <;> rfl

theorem ps_zero : forall m, ps 0 (m + 1) = true
  | 0 => rfl
  | m + 1 => by show xor (ps 0 (m + 1)) (cb 0 (m + 1)) = true; rw [ps_zero m]; rfl

theorem dz_zero : forall nu, dz nu 0 = true
  | 0 => rfl
  | nu + 1 => by show (true && dz nu 0) = true; rw [dz_zero nu]; rfl

/-- **XOR of cb z s over s <= 2^nu - 1 is [2^nu divides z].** -/
theorem ps_dz (nu z : Nat) : ps z (mm nu + 1) = dz nu z := by
  cases z with
  | zero => rw [ps_zero, dz_zero]
  | succ w => rw [ps_succ, cb_mm]

def andL (y : Nat -> Bool) : List Nat -> Bool
  | [] => true
  | i :: S => y i && andL y S

/-- Index sets of size s inside [0, n). -/
def sub : Nat -> Nat -> List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, s + 1 => sub n (s + 1) ++ (sub n s).map (fun S => n :: S)

def cntY (y : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => cntY y n + cond (y n) 1 0

theorem xorB_and {A : Type} (b : Bool) (f : A -> Bool) : forall l : List A,
    xorB (fun a => b && f a) l = (b && xorB f l)
  | [] => by cases b <;> rfl
  | a :: l => by
    show xor (b && f a) (xorB _ l) = (b && xor (f a) (xorB f l))
    rw [xorB_and b f l]; cases b <;> rfl

/-- **The XOR over size-s subsets of the AND of y is the parity of (count of true y) choose s.** -/
theorem xor_sub (y : Nat -> Bool) : forall n s, xorB (andL y) (sub n s) = cb (cntY y n) s
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by show xor true false = cb _ 0; rw [cb_zero]; rfl
  | n + 1, s + 1 => by
    show xorB (andL y) (sub n (s + 1) ++ (sub n s).map (fun S => n :: S)) = cb (cntY y n + cond (y n) 1 0) (s + 1)
    rw [xorB_app, xorB_map]
    rw [xorB_congr (fun S => andL y (n :: S)) (fun S => y n && andL y S) (fun _ => rfl), xorB_and,
      xor_sub y n (s + 1), xor_sub y n s]
    cases y n with
    | false =>
      show xor (cb (cntY y n) (s + 1)) (false && cb (cntY y n) s) = cb (cntY y n) (s + 1)
      cases cb (cntY y n) (s + 1) <;> rfl
    | true =>
      show _ = xor (cb (cntY y n) s) (cb (cntY y n) (s + 1))
      cases cb (cntY y n) s <;> cases cb (cntY y n) (s + 1) <;> rfl

/-- XOR of the subset sums for sizes 1 .. m. -/
def xorR (y : Nat -> Bool) (n : Nat) : Nat -> Bool
  | 0 => false
  | m + 1 => xor (xorR y n m) (xorB (andL y) (sub n (m + 1)))

theorem xorR_eq (y : Nat -> Bool) (n : Nat) : forall m, xorR y n m = xor (ps (cntY y n) (m + 1)) true
  | 0 => by show false = xor (xor false (cb _ 0)) true; rw [cb_zero]; rfl
  | m + 1 => by
    show xor (xorR y n m) (xorB (andL y) (sub n (m + 1))) = xor (xor (ps (cntY y n) (m + 1)) (cb (cntY y n) (m + 1))) true
    rw [xorR_eq y n m, xor_sub]
    cases ps (cntY y n) (m + 1) <;> cases cb (cntY y n) (m + 1) <;> rfl

/-- **The MOD_{2^nu} test as a XOR of monomials of degree 1 .. 2^nu - 1.** -/
theorem xor_test (y : Nat -> Bool) (n nu : Nat) : xorR y n (mm nu) = !(dz nu (cntY y n)) := by
  rw [xorR_eq, ps_dz]; cases dz nu (cntY y n) <;> rfl

end Found.Pnp2595

#print axioms Found.Pnp2595.cb_zero
#print axioms Found.Pnp2595.cb_two
#print axioms Found.Pnp2595.cb_two1
#print axioms Found.Pnp2595.ev_dbl
#print axioms Found.Pnp2595.hf_dbl
#print axioms Found.Pnp2595.ev_dbl1
#print axioms Found.Pnp2595.hf_dbl1
#print axioms Found.Pnp2595.par_split
#print axioms Found.Pnp2595.luc00
#print axioms Found.Pnp2595.luc01
#print axioms Found.Pnp2595.luc10
#print axioms Found.Pnp2595.luc11
#print axioms Found.Pnp2595.cb_mm
#print axioms Found.Pnp2595.ps_succ
#print axioms Found.Pnp2595.ps_zero
#print axioms Found.Pnp2595.dz_zero
#print axioms Found.Pnp2595.ps_dz
#print axioms Found.Pnp2595.xorB_and
#print axioms Found.Pnp2595.xor_sub
#print axioms Found.Pnp2595.xorR_eq
#print axioms Found.Pnp2595.xor_test
