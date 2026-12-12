/-
  hodge/LegendreHalf.lean — T41 (goal G529b-q, instantiation): for a prime p = 2m + 1 with m = 2j + 1 odd
  (p ≡ 3 mod 4) and the quadratic character given by Euler's criterion, f(a) = leg((a mod p)^m) ∈ {0, ±1},
      Σ_{b<p} b·f(b) ≠ 0     (B_{1,χ} ≠ 0 for the quadratic character mod p ≡ 3 (mod 4)).
  Pieces:
    tri lemmas        on a commutative ring, the set {0, 1, −1} is closed under ·, −, and leg is multiplicative there
    pw_neg_odd        (−x)^(2j+1) = −x^(2j+1)
    f_vals            1 ≤ a ≤ m ⇒ f(a) = ±1 (lib/Euler.euler_pm)
    f_odd             a + b = p ⇒ f(b) = −f(a)
    f_two             f(2a) = f(2)·f(a)
    legendre_ne       Σ_{b<p} b·f(b) ≠ 0 (hodge/HalfPair3.chi_ident, hodge/HalfPair4.half_ne, weighted_ne)
  Lean 4 core plus hodge/HalfPair3, hodge/HalfPair4, lib/Euler (copied from lib_shared).
-/
import hodge.HalfPair3
import hodge.HalfPair4
import lib.Euler

namespace LegendreHalf
open DetChain NSChain LibRing LibMod LibZp LibInt

/-! ## Three-valued elements of a commutative ring -/

section Tri
variable {R : Type} (K : CRing R)

/-- y ∈ {0, 1, −1} -/
def Tri (y : R) : Prop := y = K.zero ∨ y = K.one ∨ y = K.neg K.one

theorem tri_mul {y z : R} (hy : Tri K y) (hz : Tri K z) : Tri K (K.mul y z) := by
  rcases hy with h | h | h <;> rcases hz with g | g | g <;> rw [h, g]
  · exact Or.inl (by lib_ring)
  · exact Or.inl (by lib_ring)
  · exact Or.inl (by lib_ring)
  · exact Or.inl (by lib_ring)
  · exact Or.inr (Or.inl (by lib_ring))
  · exact Or.inr (Or.inr (by lib_ring))
  · exact Or.inl (by lib_ring)
  · exact Or.inr (Or.inr (by lib_ring))
  · exact Or.inr (Or.inl (by lib_ring))

theorem tri_neg {y : R} (hy : Tri K y) : Tri K (K.neg y) := by
  rcases hy with h | h | h <;> rw [h]
  · exact Or.inl (by lib_ring)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by lib_ring))

/-- (−1)^(2j) = 1 -/
theorem pw_negone_even : ∀ j, pw K (K.neg K.one) (2 * j) = K.one
  | 0 => rfl
  | j + 1 => by
    show pw K (K.neg K.one) (2 * j + 1 + 1) = K.one
    show K.mul (K.mul (pw K (K.neg K.one) (2 * j)) (K.neg K.one)) (K.neg K.one) = K.one
    rw [pw_negone_even j]; lib_ring

theorem pw_neg_odd (x : R) (j : Nat) : pw K (K.neg x) (2 * j + 1) = K.neg (pw K x (2 * j + 1)) := by
  have e : K.neg x = K.mul (K.neg K.one) x := by lib_ring
  rw [e, LibEuler.mul_pw_r K]
  show K.mul (K.mul (pw K (K.neg K.one) (2 * j)) (K.neg K.one)) (pw K x (2 * j + 1)) = K.neg (pw K x (2 * j + 1))
  rw [pw_negone_even K j]; lib_ring

theorem pw_zero_succ (n : Nat) : pw K K.zero (n + 1) = K.zero := by
  show K.mul (pw K K.zero n) K.zero = K.zero
  lib_ring

theorem neg_unique (x y : R) (h : K.add x y = K.zero) : y = K.neg x :=
  calc y = K.add (K.add x y) (K.neg x) := by lib_ring
    _ = K.add K.zero (K.neg x) := by rw [h]
    _ = K.neg x := by lib_ring

end Tri

/-! ## The Legendre value -/

/-- 0 ↦ 0, 1 ↦ 1, anything else ↦ −1 (non-overlapping arms) -/
def legV : Nat → Int
  | 0 => 0
  | 1 => 1
  | _ + 2 => -1

section Leg
variable (j : Nat)

/-- k = p − 1 = 2m, m = 2j + 1 -/
abbrev kk : Nat := 2 * (2 * j + 1)

theorem kk_eq : kk j = 4 * j + 2 := by
  show 2 * (2 * j + 1) = 4 * j + 2
  lib_nat

theorem one_lt : 1 < kk j + 1 := by
  rw [kk_eq]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem two_lt : 2 < kk j + 1 := by
  rw [kk_eq]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

def leg (x : ZN (kk j)) : Int := legV x.val

theorem leg_zero : leg j (znR (kk j)).zero = 0 := rfl

theorem leg_one : leg j (znR (kk j)).one = 1 := by
  show legV (md (kk j + 1) 1) = 1
  rw [md_of_lt (pos (kk j)) (one_lt j)] <;> rfl

theorem negone_val : ((znR (kk j)).neg (znR (kk j)).one).val = 4 * j + 2 := by
  show md (kk j + 1) (kk j * md (kk j + 1) 1) = 4 * j + 2
  rw [md_of_lt (pos (kk j)) (one_lt j), show kk j * 1 = kk j by lib_nat,
    md_of_lt (pos (kk j)) (Nat.lt_succ_self (kk j)), kk_eq]

theorem leg_negone : leg j ((znR (kk j)).neg (znR (kk j)).one) = -1 := by
  show legV ((znR (kk j)).neg (znR (kk j)).one).val = -1
  rw [negone_val] <;> rfl

theorem leg_mul {y z : ZN (kk j)} (hy : Tri (znR (kk j)) y) (hz : Tri (znR (kk j)) z) :
    leg j ((znR (kk j)).mul y z) = leg j y * leg j z := by
  rcases hy with h | h | h <;> rcases hz with g | g | g <;> rw [h, g]
  · rw [show (znR (kk j)).mul (znR (kk j)).zero (znR (kk j)).zero = (znR (kk j)).zero by lib_ring, leg_zero] <;> rfl
  · rw [show (znR (kk j)).mul (znR (kk j)).zero (znR (kk j)).one = (znR (kk j)).zero by lib_ring, leg_zero, leg_one] <;> rfl
  · rw [show (znR (kk j)).mul (znR (kk j)).zero ((znR (kk j)).neg (znR (kk j)).one) = (znR (kk j)).zero by lib_ring,
      leg_zero, leg_negone] <;> rfl
  · rw [show (znR (kk j)).mul (znR (kk j)).one (znR (kk j)).zero = (znR (kk j)).zero by lib_ring, leg_zero, leg_one] <;> rfl
  · rw [show (znR (kk j)).mul (znR (kk j)).one (znR (kk j)).one = (znR (kk j)).one by lib_ring, leg_one] <;> rfl
  · rw [show (znR (kk j)).mul (znR (kk j)).one ((znR (kk j)).neg (znR (kk j)).one) = (znR (kk j)).neg (znR (kk j)).one
      by lib_ring, leg_one, leg_negone] <;> rfl
  · rw [show (znR (kk j)).mul ((znR (kk j)).neg (znR (kk j)).one) (znR (kk j)).zero = (znR (kk j)).zero by lib_ring,
      leg_zero, leg_negone] <;> rfl
  · rw [show (znR (kk j)).mul ((znR (kk j)).neg (znR (kk j)).one) (znR (kk j)).one = (znR (kk j)).neg (znR (kk j)).one
      by lib_ring, leg_one, leg_negone] <;> rfl
  · rw [show (znR (kk j)).mul ((znR (kk j)).neg (znR (kk j)).one) ((znR (kk j)).neg (znR (kk j)).one) = (znR (kk j)).one
      by lib_ring, leg_one, leg_negone] <;> rfl

theorem leg_neg {y : ZN (kk j)} (hy : Tri (znR (kk j)) y) : leg j ((znR (kk j)).neg y) = -leg j y := by
  rcases hy with h | h | h <;> rw [h]
  · rw [show (znR (kk j)).neg (znR (kk j)).zero = (znR (kk j)).zero by lib_ring, leg_zero] <;> rfl
  · rw [leg_one, leg_negone]
  · rw [show (znR (kk j)).neg ((znR (kk j)).neg (znR (kk j)).one) = (znR (kk j)).one by lib_ring, leg_one, leg_negone] <;> rfl

/-- the power x^m, m = 2j + 1 -/
def ev (a : Nat) : ZN (kk j) := pw (znR (kk j)) (mk (kk j) a) (2 * j + 1)

/-- the quadratic character by Euler's criterion -/
def f (a : Nat) : Int := leg j (ev j a)

theorem ev_tri (hp : Prime1 (kk j)) (a : Nat) : Tri (znR (kk j)) (ev j a) := by
  cases hv : (mk (kk j) a).val with
  | zero =>
    have e : mk (kk j) a = (znR (kk j)).zero := eq_zero_of_val (kk j) hv
    exact Or.inl (by unfold ev; rw [e]; exact pw_zero_succ (znR (kk j)) (2 * j))
  | succ v =>
    have hx : mk (kk j) a ≠ (znR (kk j)).zero := fun h => by
      rw [val_of_eq_zero (kk j) h] at hv; exact Nat.noConfusion hv
    exact Or.inr (LibEuler.euler_pm (2 * j + 1) hp _ hx)

theorem f_zero : f j 0 = 0 := by
  show leg j (pw (znR (kk j)) (znR (kk j)).zero (2 * j + 1)) = 0
  rw [pw_zero_succ (znR (kk j)) (2 * j)] <;> rfl

theorem f_vals (hp : Prime1 (kk j)) (a : Nat) (h1 : 1 ≤ a) (h2 : a ≤ 2 * j + 1) : f j a = 1 ∨ f j a = -1 := by
  have hm : 2 * j + 1 ≤ kk j := by
    show 2 * j + 1 ≤ 2 * (2 * j + 1)
    rw [show 2 * (2 * j + 1) = (2 * j + 1) + (2 * j + 1) by lib_nat]
    exact Nat.le_add_right _ _
  have hlt : a < kk j + 1 := Nat.lt_succ_of_le (Nat.le_trans h2 hm)
  have hx : mk (kk j) a ≠ (znR (kk j)).zero := fun h => by
    have e := val_of_eq_zero (kk j) h
    have e2 : (mk (kk j) a).val = a := md_of_lt (pos (kk j)) hlt
    rw [e2] at e; rw [e] at h1; exact Nat.not_succ_le_zero 0 h1
  cases LibEuler.euler_pm (2 * j + 1) hp _ hx with
  | inl e => exact Or.inl (by unfold f ev; rw [e]; exact leg_one j)
  | inr e => exact Or.inr (by unfold f ev; rw [e]; exact leg_negone j)

theorem mk_add (a b : Nat) : (znR (kk j)).add (mk (kk j) a) (mk (kk j) b) = mk (kk j) (a + b) :=
  ext (kk j) (by
    show md (kk j + 1) (md (kk j + 1) a + md (kk j + 1) b) = md (kk j + 1) (a + b)
    rw [md_add_l (pos (kk j)), md_add_r (pos (kk j))])

theorem mk_mul (a b : Nat) : (znR (kk j)).mul (mk (kk j) a) (mk (kk j) b) = mk (kk j) (a * b) :=
  ext (kk j) (by
    show md (kk j + 1) (md (kk j + 1) a * md (kk j + 1) b) = md (kk j + 1) (a * b)
    rw [md_mul_l (pos (kk j)), md_mul_r (pos (kk j))])

theorem f_odd (hp : Prime1 (kk j)) (a b : Nat) (h : a + b = 2 * (2 * j + 1) + 1) : f j b = -f j a := by
  have hs : (znR (kk j)).add (mk (kk j) a) (mk (kk j) b) = (znR (kk j)).zero := by
    rw [mk_add, h]
    exact ext (kk j) (md_zero_of_dvd (pos (kk j)) ⟨1, by show 2 * (2 * j + 1) + 1 = (2 * (2 * j + 1) + 1) * 1; lib_nat⟩)
  have hb := neg_unique (znR (kk j)) _ _ hs
  show leg j (pw (znR (kk j)) (mk (kk j) b) (2 * j + 1)) = -leg j (pw (znR (kk j)) (mk (kk j) a) (2 * j + 1))
  rw [hb, pw_neg_odd]
  exact leg_neg j (ev_tri j hp a)

theorem f_two (hp : Prime1 (kk j)) (a : Nat) : f j (2 * a) = f j 2 * f j a := by
  show leg j (pw (znR (kk j)) (mk (kk j) (2 * a)) (2 * j + 1))
    = leg j (pw (znR (kk j)) (mk (kk j) 2) (2 * j + 1)) * leg j (pw (znR (kk j)) (mk (kk j) a) (2 * j + 1))
  rw [← mk_mul, LibEuler.mul_pw_r]
  exact leg_mul j (ev_tri j hp 2) (ev_tri j hp a)

end Leg

/-! ## Over Z -/

theorem castN_int : ∀ n : Nat, castN intR n = Int.ofNat n
  | 0 => rfl
  | n + 1 => by
    show intR.add intR.one (castN intR n) = Int.ofNat (n + 1)
    rw [castN_int n]
    show (1 : Int) + Int.ofNat n = Int.ofNat n + 1
    lib_int

theorem castN_inj (a b : Nat) (h : castN intR a = castN intR b) : a = b := by
  rw [castN_int, castN_int] at h; exact Int.ofNat.inj h

theorem f2_sq (j : Nat) (hp : Prime1 (kk j)) : f j 2 * f j 2 = 1 := by
  have hx : mk (kk j) 2 ≠ (znR (kk j)).zero := fun h => by
    have e1 := val_of_eq_zero (kk j) h
    rw [show (mk (kk j) 2).val = 2 from md_of_lt (pos (kk j)) (two_lt j)] at e1
    exact Nat.noConfusion e1
  show leg j (ev j 2) * leg j (ev j 2) = 1
  unfold ev
  cases LibEuler.euler_pm (2 * j + 1) hp _ hx with
  | inl e => rw [e, leg_one] <;> rfl
  | inr e => rw [e, leg_negone] <;> rfl

/-- **B_{1,χ} ≠ 0 for the quadratic character mod p ≡ 3 (mod 4).**  p = 2(2j + 1) + 1 prime ⇒ Σ_{b<p} b·(b/p) ≠ 0. -/
theorem legendre_ne (j : Nat) (hp : Prime1 (kk j)) :
    sumN intR (fun b => intR.mul (castN intR b) (f j b)) (2 * (2 * j + 1) + 1) ≠ intR.zero := by
  have hid := HalfPair3.chi_ident intR (2 * j + 1) (f j) (castN intR) (f j 2) (f j 2) (castN intR (2 * (2 * j + 1) + 1))
    (f2_sq j hp) (f_zero j) (fun a b h => f_odd j hp a b h)
    (fun a b h => by
      rw [← h, castN_int, castN_int, castN_int]
      show Int.ofNat b = Int.ofNat a + Int.ofNat b + -Int.ofNat a
      lib_int)
    (fun a => f_two j hp a)
    (fun a => by
      rw [castN_int, castN_int]
      exact congrArg Int.ofNat (show 2 * a = a + a by lib_nat))
  have hH := HalfPair4.half_ne intR (f j) (f_zero j) j (fun a h1 h2 => f_vals j hp a h1 h2) castN_inj
  have hP : castN intR (2 * (2 * j + 1) + 1) ≠ intR.zero := by
    rw [castN_int]; exact fun h => Nat.noConfusion (Int.ofNat.inj h)
  exact HalfPair4.weighted_ne intR _ _ _ _ hid int_noZD hP hH

end LegendreHalf

#print axioms LegendreHalf.Tri
#print axioms LegendreHalf.tri_mul
#print axioms LegendreHalf.tri_neg
#print axioms LegendreHalf.pw_negone_even
#print axioms LegendreHalf.pw_neg_odd
#print axioms LegendreHalf.pw_zero_succ
#print axioms LegendreHalf.neg_unique
#print axioms LegendreHalf.kk_eq
#print axioms LegendreHalf.leg_one
#print axioms LegendreHalf.negone_val
#print axioms LegendreHalf.leg_negone
#print axioms LegendreHalf.leg_mul
#print axioms LegendreHalf.leg_neg
#print axioms LegendreHalf.ev_tri
#print axioms LegendreHalf.f_zero
#print axioms LegendreHalf.f_vals
#print axioms LegendreHalf.mk_add
#print axioms LegendreHalf.mk_mul
#print axioms LegendreHalf.f_odd
#print axioms LegendreHalf.f_two
#print axioms LegendreHalf.castN_int
#print axioms LegendreHalf.castN_inj
#print axioms LegendreHalf.f2_sq
#print axioms LegendreHalf.legendre_ne
