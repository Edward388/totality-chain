/-
  lib/HeckeS.lean — T46 shared library (G2386–G2389, for agent1 T48 (CM newforms: a_{pⁿ}) and agent2):
  in O = ℤ[θ] (θ² = θ − K) with π = (x, y), t = tr π = 2x + y, p = N π:
    S n = Σ_{i+j=n} πⁱ π̄ʲ   (S 0 = 1, S (n+1) = πⁿ⁺¹ + π̄ S n)
    S_rec       S (n+2) = (π + π̄) S (n+1) − π π̄ S n
    S_int       S n = (hecke t p n, 0),  hecke: 1, t, t·sₙ₊₁ − p·sₙ   (the Hecke recursion of a_{pⁿ})
    cj_mul, cj_cj, cj_pw   conjugation is a ring map, cj(πⁿ) = π̄ⁿ
    T_int       πⁿ + π̄ⁿ = (lucas t p n, 0),  lucas: 2, t, t·Lₙ₊₁ − p·Lₙ
    luc_hecke   lucas (n+2) = hecke (n+2) − p · hecke n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PowCover

namespace LibHeckeS
open LibInt LibNormCS LibPiDvd LibPowCover

def add (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)

def S (K : Int) (π : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => add (pw K π (n + 1)) (mul K (cj π) (S K π n))

def hecke (t p : Int) : Nat → Int
  | 0 => 1
  | 1 => t
  | n + 2 => t * hecke t p (n + 1) - p * hecke t p n

def lucas (t p : Int) : Nat → Int
  | 0 => 2
  | 1 => t
  | n + 2 => t * lucas t p (n + 1) - p * lucas t p n

theorem core (K : Int) : ∀ π A B : Int × Int,
    add (mul K π A) (mul K (cj π) (add A (mul K (cj π) B)))
      = add (mul K (add π (cj π)) (add A (mul K (cj π) B))) (neg (mul K (mul K π (cj π)) B))
  | (x, y), (a1, a2), (b1, b2) => by
    dsimp only [add, mul, neg, cj]; unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)

/-- **Hecke recursion in O.** -/
theorem S_rec (K : Int) (π : Int × Int) (n : Nat) :
    S K π (n + 2) = add (mul K (add π (cj π)) (S K π (n + 1))) (neg (mul K (mul K π (cj π)) (S K π n))) :=
  core K π (pw K π (n + 1)) (S K π n)

/-- **Sₙ is the rational integer hecke t p n.** -/
theorem S_int (K x y : Int) : ∀ n, S K (x, y) n = (hecke (2 * x + y) (N K x y) n, 0)
  | 0 => rfl
  | 1 => by
    show add (mul K (x, y) (1, 0)) (mul K (cj (x, y)) (1, 0)) = (2 * x + y, 0)
    dsimp only [add, mul, cj]; unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)
  | n + 2 => by
    rw [S_rec, S_int K x y (n + 1), S_int K x y n]
    show _ = ((2 * x + y) * hecke (2 * x + y) (N K x y) (n + 1) - N K x y * hecke (2 * x + y) (N K x y) n, (0 : Int))
    dsimp only [add, mul, neg, cj]; unfold mulA mulB N; exact pair_eq (by lib_int) (by lib_int)

theorem cj_mul (K : Int) : ∀ a b : Int × Int, cj (mul K a b) = mul K (cj a) (cj b)
  | (a1, a2), (b1, b2) => by
    dsimp only [mul, cj]; unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)

theorem cj_cj : ∀ a : Int × Int, cj (cj a) = a
  | (a1, a2) => by dsimp only [cj]; exact pair_eq (by lib_int) (by lib_int)

theorem cj_pw (K : Int) (π : Int × Int) : ∀ n, cj (pw K π n) = pw K (cj π) n
  | 0 => by show ((1 + 0, -0) : Int × Int) = (1, 0); exact pair_eq (by lib_int) (by lib_int)
  | n + 1 => by
    show cj (mul K π (pw K π n)) = mul K (cj π) (pw K (cj π) n)
    rw [cj_mul, cj_pw K π n]

theorem core2 (K : Int) : ∀ π A C : Int × Int,
    add (mul K π (mul K π A)) (mul K (cj π) (mul K (cj π) C))
      = add (mul K (add π (cj π)) (add (mul K π A) (mul K (cj π) C))) (neg (mul K (mul K π (cj π)) (add A C)))
  | (x, y), (a1, a2), (c1, c2) => by
    dsimp only [add, mul, neg, cj]; unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)

/-- **Lucas traces**: πⁿ + π̄ⁿ = (lucas t p n, 0). -/
theorem T_int (K x y : Int) : ∀ n, add (pw K (x, y) n) (pw K (cj (x, y)) n) = (lucas (2 * x + y) (N K x y) n, 0)
  | 0 => by show ((1 + 1, 0 + 0) : Int × Int) = (2, 0); exact pair_eq (by lib_int) (by lib_int)
  | 1 => by
    show add (mul K (x, y) (1, 0)) (mul K (cj (x, y)) (1, 0)) = (2 * x + y, 0)
    dsimp only [add, mul, cj]; unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)
  | n + 2 => by
    show add (mul K (x, y) (mul K (x, y) (pw K (x, y) n))) (mul K (cj (x, y)) (mul K (cj (x, y)) (pw K (cj (x, y)) n))) = _
    rw [core2]
    have e1 : add (mul K (x, y) (pw K (x, y) n)) (mul K (cj (x, y)) (pw K (cj (x, y)) n))
        = (lucas (2 * x + y) (N K x y) (n + 1), 0) := T_int K x y (n + 1)
    rw [e1, T_int K x y n]
    show _ = ((2 * x + y) * lucas (2 * x + y) (N K x y) (n + 1) - N K x y * lucas (2 * x + y) (N K x y) n, (0 : Int))
    dsimp only [add, mul, neg, cj]; unfold mulA mulB N; exact pair_eq (by lib_int) (by lib_int)

/-- **Lucas from Hecke**: L(n+2) = s(n+2) − p·s(n). -/
theorem luc_hecke (t p : Int) : ∀ n, lucas t p (n + 2) = hecke t p (n + 2) - p * hecke t p n
  | 0 => by show t * t - p * 2 = (t * t - p * 1) - p * 1; lib_int
  | 1 => by show t * (t * t - p * 2) - p * t = (t * (t * t - p * 1) - p * t) - p * t; lib_int
  | n + 2 => by
    show t * lucas t p (n + 1 + 2) - p * lucas t p (n + 2)
      = (t * hecke t p (n + 1 + 2) - p * (t * hecke t p (n + 1) - p * hecke t p n)) - p * hecke t p (n + 2)
    rw [luc_hecke t p (n + 1), luc_hecke t p n]
    show t * (hecke t p (n + 1 + 2) - p * hecke t p (n + 1)) - p * ((t * hecke t p (n + 1) - p * hecke t p n) - p * hecke t p n)
      = (t * hecke t p (n + 1 + 2) - p * (t * hecke t p (n + 1) - p * hecke t p n)) - p * (t * hecke t p (n + 1) - p * hecke t p n)
    lib_int

end LibHeckeS

#print axioms LibHeckeS.core
#print axioms LibHeckeS.S_rec
#print axioms LibHeckeS.S_int
#print axioms LibHeckeS.cj_mul
#print axioms LibHeckeS.cj_cj
#print axioms LibHeckeS.cj_pw
#print axioms LibHeckeS.T_int
#print axioms LibHeckeS.luc_hecke

#print axioms LibHeckeS.core2
