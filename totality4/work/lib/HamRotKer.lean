/-
  lib/HamRotKer.lean — T46 shared library: kernel and invariants of the Euler–Rodrigues map u ↦ R(u) of lib/HamRot3
  (commutative ring; no zero divisors and 2 ≠ 0 only for the kernel):
    rot_ker         R(u) = N(u) I ⇒ b = c = d = 0
    rot_ker_unit    N(u) = 1, R(u) = I ⇒ u = 1 ∨ u = −1
    rot_dot         (R v)·(R w) = N² (v·w)
    rot_cross       (R v) × (R w) = N · R(v × w)
    rot_trace       tr R(u) = (2a)² − N(u)          (χ_1 = χ_{1/2}² − χ_0 on SU(2))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamRot3

namespace LibHamRotKer
open DetChain LibRing LibHamSplit LibHamSplitInj LibHamSL2 LibHamAdj LibHamRot3

variable {R : Type} (K : CRing R)

theorem sq_zero (hK : NoZD K) (t : R) (h : K.mul t t = K.zero) : t = K.zero := by
  cases hK _ _ h with
  | inl h' => exact h'
  | inr h' => exact h'

theorem rot_ker (hK : NoZD K) (h2 : K.add K.one K.one ≠ K.zero) :
    ∀ u : Q4 R, rot3 K u = sc3 K (hnorm K u) → u.b = K.zero ∧ u.c = K.zero ∧ u.d = K.zero
  | ⟨a, b, c, d⟩, h => by
    have e1 : K.add (K.add (K.mul a a) (K.mul b b)) (K.neg (K.add (K.mul c c) (K.mul d d)))
        = K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)) := congrArg M3.r11 h
    have e2 : K.add (K.add (K.mul a a) (K.neg (K.mul b b))) (K.add (K.mul c c) (K.neg (K.mul d d)))
        = K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)) := congrArg M3.r22 h
    have e3 : K.add (K.add (K.mul a a) (K.neg (K.mul b b))) (K.add (K.neg (K.mul c c)) (K.mul d d))
        = K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)) := congrArg M3.r33 h
    -- s1 = c² + d², s2 = b² + d², s3 = b² + c² are all killed by 2
    have k1 : K.mul (K.add K.one K.one) (K.add (K.mul c c) (K.mul d d)) = K.zero := by
      calc _ = K.add (K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)))
              (K.neg (K.add (K.add (K.mul a a) (K.mul b b)) (K.neg (K.add (K.mul c c) (K.mul d d))))) := by lib_ring
        _ = K.zero := by rw [e1]; lib_ring
    have k2 : K.mul (K.add K.one K.one) (K.add (K.mul b b) (K.mul d d)) = K.zero := by
      calc _ = K.add (K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)))
              (K.neg (K.add (K.add (K.mul a a) (K.neg (K.mul b b))) (K.add (K.mul c c) (K.neg (K.mul d d))))) := by lib_ring
        _ = K.zero := by rw [e2]; lib_ring
    have k3 : K.mul (K.add K.one K.one) (K.add (K.mul b b) (K.mul c c)) = K.zero := by
      calc _ = K.add (K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)))
              (K.neg (K.add (K.add (K.mul a a) (K.neg (K.mul b b))) (K.add (K.neg (K.mul c c)) (K.mul d d)))) := by lib_ring
        _ = K.zero := by rw [e3]; lib_ring
    have s1 := two_cancel K hK h2 _ k1
    have s2 := two_cancel K hK h2 _ k2
    have s3 := two_cancel K hK h2 _ k3
    have hb : K.mul b b = K.zero := two_cancel K hK h2 _ (by
      calc K.mul (K.add K.one K.one) (K.mul b b)
          = K.add (K.add (K.add (K.mul b b) (K.mul d d)) (K.add (K.mul b b) (K.mul c c))) (K.neg (K.add (K.mul c c) (K.mul d d))) := by lib_ring
        _ = K.zero := by rw [s1, s2, s3]; lib_ring)
    have hc : K.mul c c = K.zero := two_cancel K hK h2 _ (by
      calc K.mul (K.add K.one K.one) (K.mul c c)
          = K.add (K.add (K.add (K.mul c c) (K.mul d d)) (K.add (K.mul b b) (K.mul c c))) (K.neg (K.add (K.mul b b) (K.mul d d))) := by lib_ring
        _ = K.zero := by rw [s1, s2, s3]; lib_ring)
    have hd : K.mul d d = K.zero := two_cancel K hK h2 _ (by
      calc K.mul (K.add K.one K.one) (K.mul d d)
          = K.add (K.add (K.add (K.mul c c) (K.mul d d)) (K.add (K.mul b b) (K.mul d d))) (K.neg (K.add (K.mul b b) (K.mul c c))) := by lib_ring
        _ = K.zero := by rw [s1, s2, s3]; lib_ring)
    exact ⟨sq_zero K hK b hb, sq_zero K hK c hc, sq_zero K hK d hd⟩

theorem rot_ker_unit (hK : NoZD K) (h2 : K.add K.one K.one ≠ K.zero) (u : Q4 R) (hN : hnorm K u = K.one)
    (h : rot3 K u = sc3 K K.one) : u = hone K ∨ u = hneg K (hone K) := by
  match u, rot_ker K hK h2 u (by rw [hN]; exact h) with
  | ⟨a, b, c, d⟩, ⟨hb, hc, hd⟩ =>
    have hb' : b = K.zero := hb
    have hc' : c = K.zero := hc
    have hd' : d = K.zero := hd
    subst hb' hc' hd'
    have ha : K.mul (K.add a (K.neg K.one)) (K.add a K.one) = K.zero := by
      have hN' : K.add (K.add (K.mul a a) (K.mul K.zero K.zero)) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.one := hN
      calc _ = K.add (K.add (K.add (K.mul a a) (K.mul K.zero K.zero)) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.neg K.one) := by lib_ring
        _ = K.zero := by rw [hN']; lib_ring
    cases hK _ _ ha with
    | inl h1 =>
      refine Or.inl (q4_ext ?_ rfl rfl rfl)
      show a = K.one
      calc a = K.add (K.add a (K.neg K.one)) K.one := by lib_ring
        _ = K.one := by rw [h1]; lib_ring
    | inr h1 =>
      refine Or.inr (q4_ext ?_ (show K.zero = K.neg K.zero by lib_ring) (show K.zero = K.neg K.zero by lib_ring)
        (show K.zero = K.neg K.zero by lib_ring))
      show a = K.neg K.one
      calc a = K.add (K.add a K.one) (K.neg K.one) := by lib_ring
        _ = K.neg K.one := by rw [h1]; lib_ring

def dot (v w : R × R × R) : R := K.add (K.add (K.mul v.1 w.1) (K.mul v.2.1 w.2.1)) (K.mul v.2.2 w.2.2)

def cross (v w : R × R × R) : R × R × R :=
  (K.add (K.mul v.2.1 w.2.2) (K.neg (K.mul v.2.2 w.2.1)),
   K.add (K.mul v.2.2 w.1) (K.neg (K.mul v.1 w.2.2)),
   K.add (K.mul v.1 w.2.1) (K.neg (K.mul v.2.1 w.1)))

def app (P : M3 R) (v : R × R × R) : R × R × R :=
  (K.add (K.add (K.mul P.r11 v.1) (K.mul P.r12 v.2.1)) (K.mul P.r13 v.2.2),
   K.add (K.add (K.mul P.r21 v.1) (K.mul P.r22 v.2.1)) (K.mul P.r23 v.2.2),
   K.add (K.add (K.mul P.r31 v.1) (K.mul P.r32 v.2.1)) (K.mul P.r33 v.2.2))

theorem rot_dot : ∀ (u : Q4 R) (v w : R × R × R),
    dot K (app K (rot3 K u) v) (app K (rot3 K u) w) = K.mul (K.mul (hnorm K u) (hnorm K u)) (dot K v w)
  | ⟨a, b, c, d⟩, (x1, x2, x3), (y1, y2, y3) => by
    simp only [dot, app, rot3, hnorm, two]; lib_ring

theorem rot_cross : ∀ (u : Q4 R) (v w : R × R × R),
    cross K (app K (rot3 K u) v) (app K (rot3 K u) w) =
      (K.mul (hnorm K u) (app K (rot3 K u) (cross K v w)).1, K.mul (hnorm K u) (app K (rot3 K u) (cross K v w)).2.1,
       K.mul (hnorm K u) (app K (rot3 K u) (cross K v w)).2.2)
  | ⟨a, b, c, d⟩, (x1, x2, x3), (y1, y2, y3) => by
    apply Prod.ext
    · simp only [cross, app, rot3, hnorm, two]; lib_ring
    apply Prod.ext
    · simp only [cross, app, rot3, hnorm, two]; lib_ring
    · simp only [cross, app, rot3, hnorm, two]; lib_ring

theorem rot_trace (x y : R) : ∀ u : Q4 R,
    K.add (K.add (rot3 K u).r11 (rot3 K u).r22) (rot3 K u).r33 =
      K.add (K.mul (tr2 K (phi K x y u)) (tr2 K (phi K x y u))) (K.neg (hnorm K u))
  | ⟨a, b, c, d⟩ => by
    rw [tr_phi]; simp only [rot3, hnorm]; lib_ring

end LibHamRotKer

#print axioms LibHamRotKer.sq_zero
#print axioms LibHamRotKer.rot_ker
#print axioms LibHamRotKer.rot_ker_unit
#print axioms LibHamRotKer.rot_dot
#print axioms LibHamRotKer.rot_cross
#print axioms LibHamRotKer.rot_trace
