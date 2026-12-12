/-
  lang/UnitNil — units modulo ℓ^N from a residue Bézout identity and a nilpotent (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG8-a: towards "Dedekind's criterion ⇒ the layer Z_ℓ[θ] is integrally closed"). In any commutative ring:
      (1 − m) · (1 + m + … + m^(n−1)) = 1 − m^n                                                    (geo)
      (x + ℓ y)^k = x^k + ℓ Z                                                                      (bin_l)
      a b = 1 − m,  m^e = ℓ c   ⇒   a X = 1 − ℓ^N c^N                                              (unit_lift)
  and for θ with G(θ) = t^e + ℓ F = 0 (t = φ(θ), F = F(θ)) and the residue Bézout identity F U + t V = 1 + ℓ W
  (φ̄ ∤ F̄, Dedekind's condition), F is a unit modulo every ℓ^N: F X = 1 + ℓ^N Y                   (unit_ded)
    gs, geo, bin_l, pw_mul', unit_lift, unit_ded
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace UnitNil

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- 1 + m + … + m^(n−1). -/
def gs (m : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (gs m n) (pw K m n)

theorem geo (m : R) : ∀ n, K.mul (sub K K.one m) (gs K m n) = sub K K.one (pw K m n)
  | 0 => by
    show K.mul (sub K K.one m) K.zero = sub K K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (sub K K.one m) (K.add (gs K m n) (pw K m n)) = sub K K.one (K.mul (pw K m n) m)
    have e := geo m n
    calc K.mul (sub K K.one m) (K.add (gs K m n) (pw K m n))
        = K.add (K.mul (sub K K.one m) (gs K m n)) (K.mul (sub K K.one m) (pw K m n)) := by lib_ring
      _ = K.add (sub K K.one (pw K m n)) (K.mul (sub K K.one m) (pw K m n)) := by rw [e]
      _ = sub K K.one (K.mul (pw K m n) m) := by lib_ring

/-- (x + ℓ y)^k = x^k + ℓ Z. -/
theorem bin_l (x y l : R) : ∀ k, Exists fun Z : R => pw K (K.add x (K.mul l y)) k = K.add (pw K x k) (K.mul l Z)
  | 0 => ⟨K.zero, by
    show K.one = K.add K.one (K.mul l K.zero)
    lib_ring⟩
  | k + 1 => by
    obtain ⟨Z, hZ⟩ := bin_l x y l k
    refine ⟨K.add (K.mul Z (K.add x (K.mul l y))) (K.mul (pw K x k) y), ?_⟩
    show K.mul (pw K (K.add x (K.mul l y)) k) (K.add x (K.mul l y))
      = K.add (K.mul (pw K x k) x) (K.mul l (K.add (K.mul Z (K.add x (K.mul l y))) (K.mul (pw K x k) y)))
    rw [hZ]
    lib_ring

theorem pw_mul' (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul' a b n]
    lib_ring

/-- **a unit modulo a nilpotent lifts to a unit modulo every ℓ^N.** -/
theorem unit_lift (a b m l c : R) (e : Nat) (hab : K.mul a b = sub K K.one m) (hm : pw K m e = K.mul l c) (N : Nat) :
    Exists fun X : R => K.mul a X = sub K K.one (K.mul (pw K l N) (pw K c N)) := by
  refine ⟨K.mul (K.mul b (gs K m e)) (gs K (K.mul l c) N), ?_⟩
  have e1 := geo K m e
  have e2 := geo K (K.mul l c) N
  rw [hm] at e1
  rw [pw_mul'] at e2
  calc K.mul a (K.mul (K.mul b (gs K m e)) (gs K (K.mul l c) N))
      = K.mul (K.mul (K.mul a b) (gs K m e)) (gs K (K.mul l c) N) := by lib_ring
    _ = K.mul (K.mul (sub K K.one m) (gs K m e)) (gs K (K.mul l c) N) := by rw [hab]
    _ = K.mul (sub K K.one (K.mul l c)) (gs K (K.mul l c) N) := by rw [e1]
    _ = sub K K.one (K.mul (pw K l N) (pw K c N)) := e2

/-- **Dedekind's condition makes F(θ) a unit modulo every ℓ^N.** -/
theorem unit_ded (t F U V W l : R) (e : Nat) (hG : K.add (pw K t e) (K.mul l F) = K.zero)
    (hB : K.add (K.mul F U) (K.mul t V) = K.add K.one (K.mul l W)) (N : Nat) :
    Exists fun X : R => Exists fun Y : R => K.mul F X = K.add K.one (K.mul (pw K l N) Y) := by
  obtain ⟨Z, hZ⟩ := bin_l K (K.mul t V) (K.neg W) l e
  have hab : K.mul F U = sub K K.one (K.add (K.mul t V) (K.mul l (K.neg W))) := by
    calc K.mul F U = K.add (K.add (K.mul F U) (K.mul t V)) (K.neg (K.mul t V)) := by lib_ring
      _ = K.add (K.add K.one (K.mul l W)) (K.neg (K.mul t V)) := by rw [hB]
      _ = _ := by lib_ring
  have ht : pw K t e = K.neg (K.mul l F) := by
    calc pw K t e = K.add (K.add (pw K t e) (K.mul l F)) (K.neg (K.mul l F)) := by lib_ring
      _ = K.add K.zero (K.neg (K.mul l F)) := by rw [hG]
      _ = K.neg (K.mul l F) := by lib_ring
  have hm : pw K (K.add (K.mul t V) (K.mul l (K.neg W))) e
      = K.mul l (K.add Z (K.neg (K.mul F (pw K V e)))) := by
    rw [hZ, pw_mul', ht]
    lib_ring
  obtain ⟨X, hX⟩ := unit_lift K F U _ l _ e hab hm N
  refine ⟨X, K.neg (pw K (K.add Z (K.neg (K.mul F (pw K V e)))) N), ?_⟩
  rw [hX]
  show K.add K.one (K.neg (K.mul (pw K l N) (pw K (K.add Z (K.neg (K.mul F (pw K V e)))) N))) = _
  lib_ring

end

end UnitNil

#print axioms UnitNil.gs
#print axioms UnitNil.geo
#print axioms UnitNil.bin_l
#print axioms UnitNil.pw_mul'
#print axioms UnitNil.unit_lift
#print axioms UnitNil.unit_ded
