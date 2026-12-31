/-
  lib/NormP0C.lean — T46 shared library (G1535b, theta series of x² + c·y²): covering at a split prime.

  π = u + v√−c, N(π) = p prime, p ∤ 4c (c = c' + 1).  A w: π ∣ w,  B w: π̄ ∣ w  (Boolean tests piB).
    v_ndvd            p ∤ v
    cA*, cB*          coordinates of π̄·w and π·w
    cover             p ∣ N(w) ⇒ A w ∨ B w
    both_dvd          A w ∧ B w ⇒ p ∣ x ∧ p ∣ y;  dvd_both: the converse
  (cnt_incl_excl is LibNormPiC.cnt_incl_excl.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormP0B
import lib.NormPiC

namespace LibNormP0C
open LibMod LibGcd LibIntBox LibNormPiA LibNormP0B LibNormPiC

section
variable {c' : Nat} {u v : Int} {p : Nat}

theorem v_ndvd (hp : N0 (c' + 1) u v = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) :
    ¬ IDv (p : Int) v := fun hv => by
  have hu2 : IDv (p : Int) (u * u) := idv_eq (idv_lin (idv_self (p : Int)) hv 1 (-(((c' + 1 : Nat) : Int) * v)))
    (by rw [← hp]; unfold N0; lib_int)
  have hu : IDv (p : Int) u := (euclid_int hP hu2).elim id id
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨v', hv'⟩ := hv
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * N0 (c' + 1) u' v') := by
    rw [show (p : Int) * ((p : Int) * N0 (c' + 1) u' v') = N0 (c' + 1) ((p : Int) * u') ((p : Int) * v') by rw [N0_smul]; lib_int,
      ← hu', ← hv', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

/-- coordinates of π̄·w -/
theorem cA1 (x y : Int) : (mulO (c' + 1) u (-v) x y).1 = u * x + ((c' + 1 : Nat) : Int) * v * y := by
  unfold mulO; dsimp only; lib_int
theorem cA2 (x y : Int) : (mulO (c' + 1) u (-v) x y).2 = u * y - v * x := by
  unfold mulO; dsimp only; lib_int
/-- coordinates of π·w -/
theorem cB1 (x y : Int) : (mulO (c' + 1) u (- -v) x y).1 = u * x - ((c' + 1 : Nat) : Int) * v * y := by
  unfold mulO; dsimp only; lib_int
theorem cB2 (x y : Int) : (mulO (c' + 1) u (- -v) x y).2 = u * y + v * x := by
  unfold mulO; dsimp only; lib_int

theorem cover (hp : N0 (c' + 1) u v = (p : Int)) (hp0 : 0 < p) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    {x y : Int} (hN : IDv (p : Int) (N0 (c' + 1) x y)) :
    piB (c' + 1) u v p x y = true ∨ piB (c' + 1) u (-v) p x y = true := by
  have hv := v_ndvd hp hp1 hP
  have prod : IDv (p : Int) ((u * y - v * x) * (u * y + v * x)) :=
    idv_eq (idv_lin (idv_self (p : Int)) hN (y * y) (-(v * v)))
      (by rw [← hp]; unfold N0; lib_int)
  cases euclid_int hP prod with
  | inl h2 =>
    left
    have h1' : IDv (p : Int) (v * (u * x + ((c' + 1 : Nat) : Int) * v * y)) :=
      idv_eq (idv_lin h2 (idv_self (p : Int)) (-u) y) (by rw [← hp]; unfold N0; lib_int)
    have h1 := (euclid_int hP h1').resolve_left hv
    unfold piB; rw [cA1, cA2, dB_of hp0 h1, dB_of hp0 h2]; rfl
  | inr h2 =>
    right
    have h1' : IDv (p : Int) (v * (u * x - ((c' + 1 : Nat) : Int) * v * y)) :=
      idv_eq (idv_lin h2 (idv_self (p : Int)) u (-y)) (by rw [← hp]; unfold N0; lib_int)
    have h1 := (euclid_int hP h1').resolve_left hv
    unfold piB; rw [cB1, cB2, dB_of hp0 h1, dB_of hp0 h2]; rfl

theorem both_dvd (hp : N0 (c' + 1) u v = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hD : ¬ p ∣ 4 * (c' + 1)) {x y : Int}
    (hA : piB (c' + 1) u v p x y = true) (hB : piB (c' + 1) u (-v) p x y = true) :
    IDv (p : Int) x ∧ IDv (p : Int) y := by
  have hv := v_ndvd hp hp1 hP
  unfold piB at hA hB
  rw [cA1, cA2] at hA
  rw [cB1, cB2] at hB
  have a2 := dB_true (LibTwoSqPiQ.and_split hA).2
  have b2 := dB_true (LibTwoSqPiQ.and_split hB).2
  have s : IDv (p : Int) ((2 * u) * y) := idv_eq (idv_lin a2 b2 1 1) (by lib_int)
  have h2u : ¬ IDv (p : Int) (2 * u) := fun h => by
    have e : IDv (p : Int) (((4 * (c' + 1) : Nat) : Int) * (v * v)) :=
      idv_eq (idv_lin (idv_self (p : Int)) h 4 (-(2 * u))) (by
        rw [← hp]; unfold N0
        show (4 * ((c' : Int) + 1)) * (v * v) = 4 * (u * u + ((c' : Int) + 1) * (v * v)) + -(2 * u) * (2 * u)
        lib_int)
    cases euclid_int hP e with
    | inl h' => exact hD (idv_natAbs h')
    | inr h' => exact hv ((euclid_int hP h').elim id id)
  have hy := (euclid_int hP s).resolve_left h2u
  have hvx : IDv (p : Int) (v * x) := idv_eq (idv_lin (idv_mul_l u hy) a2 1 (-1)) (by lib_int)
  exact ⟨(euclid_int hP hvx).resolve_left hv, hy⟩

theorem dvd_both (hp0 : 0 < p) {x y : Int} (hx : IDv (p : Int) x) (hy : IDv (p : Int) y) :
    piB (c' + 1) u v p x y = true ∧ piB (c' + 1) u (-v) p x y = true := by
  unfold piB
  rw [cA1, cA2, cB1, cB2,
    dB_of hp0 (idv_eq (idv_lin hx hy u (((c' + 1 : Nat) : Int) * v)) (by lib_int)),
    dB_of hp0 (idv_eq (idv_lin hy hx u (-v)) (by lib_int)),
    dB_of hp0 (idv_eq (idv_lin hx hy u (-(((c' + 1 : Nat) : Int) * v))) (by lib_int)),
    dB_of hp0 (idv_eq (idv_lin hy hx u v) (by lib_int))]
  exact ⟨rfl, rfl⟩

end

end LibNormP0C

#print axioms LibNormP0C.v_ndvd
#print axioms LibNormP0C.cA1
#print axioms LibNormP0C.cB2
#print axioms LibNormP0C.cover
#print axioms LibNormP0C.both_dvd
#print axioms LibNormP0C.dvd_both

#print axioms LibNormP0C.cA2
#print axioms LibNormP0C.cB1
