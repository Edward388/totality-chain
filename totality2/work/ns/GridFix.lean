/-
  ns/GridFix.lean — T37 goal NS-CN1c-6 (an approximate fixed point of the clamped map): put the grid
  {0, …, c + 1}ᵐ (c + 1 = 2K) into the box [−ρ, ρ]ᵐ, ρ = hK, by ns/GridMap.gs, and let D(v)_q = clamp(y(v)_q) − s(v)_q
  be the displacement of the clamped map at the grid point v. D ≥ 0 on the bottom faces and D ≤ 0 on the top faces
  (ns/BoxClamp.clamp_box), so if D changes by at most L between grid neighbours, the Sperner walk (ns/Kuhn28)
  gives a grid point with 0 ≤ D_q ≤ L for every q < m.
    ble_of_nn   x ≥ 0 ⇒ bleQ 0 x = true
    grid_fix    the statement
  Lean 4 core plus ns/Kuhn28, ns/BoxClamp, ns/GridMap. Proofs by hand.
-/
import ns.Kuhn28
import ns.BoxClamp
import ns.GridMap

namespace GridFix
open Kuhn3 Kuhn10 LibRat LibRing QBle BoxClamp GridMap

theorem ble_of_nn (x : Q) (hx : ratPos.nn x) : bleQ zeroQ x = true := by
  cases hb : bleQ zeroQ x with
  | true => rfl
  | false =>
    have hz : x = ratR.zero := rat_antisymm x hx (Kuhn28.nn_neg_of x hb)
    rw [hz] at hb
    exact Bool.noConfusion hb

/-- The displacement of the clamped map at the grid point v. -/
def disp (h : Q) (K : Nat) (y : List Nat → Nat → Q) (v : List Nat) (q : Nat) : Q :=
  ratR.add (clampQ (ratR.mul h (castN ratR K)) (y v q)) (ratR.neg (gs h K v q))

/-- **A grid point of small nonnegative displacement.** -/
theorem grid_fix (dec : DecidableEq Kuhn10.Cfg) (c K m : Nat) (hc : c + 1 = K + K) (h L : Q) (hh : ratPos.nn h)
    (y : List Nat → Nat → Q)
    (hlip : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (ratR.add (ratR.add L (disp h K y v q)) (ratR.neg (disp h K y w q)))) :
    ∃ w : List Nat, w.length = m ∧ (∀ q, q < m → atN w q ≤ c + 1) ∧ ∀ q, q < m →
      ratPos.nn (disp h K y w q) ∧ ratPos.nn (ratR.add L (ratR.neg (disp h K y w q))) := by
  have hρ : ratPos.nn (ratR.mul h (castN ratR K)) := ratPos.nn_mul _ _ hh (castN_nn K)
  refine Kuhn28.small_disp_q dec c m (disp h K y) L ?_ ?_ hlip
  · intro v q h0
    apply ble_of_nn
    unfold disp
    rw [gs_bot h K v q h0]
    exact (clamp_box _ (y v q) hρ).1
  · intro v q h0
    rw [hc] at h0
    unfold disp
    rw [gs_top h K v q h0]
    have e : ratR.neg (ratR.add (clampQ (ratR.mul h (castN ratR K)) (y v q)) (ratR.neg (ratR.mul h (castN ratR K))))
        = ratR.add (ratR.mul h (castN ratR K)) (ratR.neg (clampQ (ratR.mul h (castN ratR K)) (y v q))) := by
      generalize clampQ (ratR.mul h (castN ratR K)) (y v q) = C
      generalize ratR.mul h (castN ratR K) = R
      lib_ring
    rw [e]
    exact (clamp_box _ (y v q) hρ).2

end GridFix

#print axioms GridFix.ble_of_nn
#print axioms GridFix.disp
#print axioms GridFix.grid_fix
