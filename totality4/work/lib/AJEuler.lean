/-
  lib/AJEuler.lean — T46 shared library (G2545, for agent1 (local L-factors of the weight j + 1 CM forms)):
    cf_congr      cf respects pointwise equality of sequences
    cf_V          the Euler factor 1 − tX + pX² inverts Σ V_m(t, p) X^m
    aJ_ps         split p:  (1 − W_j X + p^j X²) · Σ aJ_j(p^m) X^m = 1    (coefficientwise)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AJRec
import lib.AEulerPS

namespace LibAJEuler
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec
  LibAHeckeJ LibFactorStrict LibHeckeS LibAVPoly LibAJRec LibAEulerPS LibAPn

theorem cf_congr (a b : Nat → Int) (t p : Int) (h : ∀ m, a m = b m) : ∀ n, cf a t p n = cf b t p n
  | 0 => h 0
  | 1 => by show a 1 - t * a 0 = b 1 - t * b 0; rw [h 1, h 0]
  | m + 2 => by
    show a (m + 2) - t * a (m + 1) + p * a m = b (m + 2) - t * b (m + 1) + p * b m
    rw [h (m + 2), h (m + 1), h m]

theorem cf_V (t p : Int) : ∀ n, cf (V t p) t p n = if n = 0 then 1 else 0
  | 0 => rfl
  | 1 => by show t - t * 1 = 0; lib_int
  | m + 2 => by
    show t * V t p (m + 1) - p * V t p m - t * V t p (m + 1) + p * V t p m = 0
    generalize V t p (m + 1) = A
    generalize V t p m = B
    lib_int

/-- **Local Euler factor of ψ^j at a split prime.** -/
theorem aJ_ps (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (n : Nat) :
    cf (fun m => (aJ k e j (pN p m)).1) (lucas (2 * x + y) (p : Int) j) (powI (p : Int) j) n = if n = 0 then 1 else 0 := by
  rw [cf_congr _ (V (lucas (2 * x + y) (p : Int) j) (powI (p : Int) j)) _ _ (fun m => by
    show (aJ k e j (pN p m)).1 = _
    rw [aJ_pow k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]) n]
  exact cf_V _ _ n

end LibAJEuler

#print axioms LibAJEuler.cf_congr
#print axioms LibAJEuler.cf_V
#print axioms LibAJEuler.aJ_ps
