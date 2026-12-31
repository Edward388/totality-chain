/-
  lib/Pair59.lean — T46 shared library (G1588b, discriminant −59, class number 3, 2 inert): f₀ = x² + xy + 15y²,
  f_Q = 3x² + xy + 5y² (LibPairQd with Q = 3, d = 5); 𝔞 = (3, ω), 𝔞³ = (3 + ω).

    M        f_Q → f_Q through 𝔞̄ → 𝔞:  ((a + 2b)x + (2a − b)y, (a − b)x − (a + 2b)y),  M∘M = p
    trip     FTri f_Q f₀ f_Q p          (p = f_Q(a, b), p ≠ 3, 5, 59)
    pair01_3, trip_3, pair01_5, trip_5  the packages at 3 = f_Q(1, 0) and 5 = f_Q(0, 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairQd

namespace LibPair59
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3 LibPairQd

abbrev F0 : Int → Int → Int := f0 2 4
abbrev FQ : Int → Int → Int := fQ 2 4

theorem q3 : Qi 2 = 3 := rfl
theorem d5 : Di 4 = 5 := rfl

def M (a b : Int) (x y : Int) : Int × Int := ((a + 2 * b) * x + (2 * a - b) * y, (a - b) * x - (a + 2 * b) * y)

section
variable {a b : Int} {p : Nat} (hp : fQ 2 4 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (hQ : ¬ IDv (p : Int) (Qi 2)) (hd : ¬ IDv (p : Int) (Di 4)) (hD : ¬ IDv (p : Int) (4 * (Qi 2 * Di 4) - 1))

include hp hp1 hP hQ in
theorem amb_ndvd : ¬ IDv (p : Int) (a - b) := fun h => by
  have h9 : IDv (p : Int) (Qi 2 * (3 * (b * b))) :=
    idv_eq (idv_lin (idv_self (p : Int)) h 1 (-(3 * a + 4 * b))) (by rw [← hp]; unfold fQ; (try rw [q3]); (try rw [d5]); lib_int)
  cases euclid_int hP h9 with
  | inl h' => exact hQ h'
  | inr h' =>
    cases euclid_int hP h' with
    | inl h'' => exact hQ h''
    | inr h'' => exact b_ndvd1 2 4 hp hp1 hP hQ ((euclid_int hP h'').elim id id)

include hp hp1 hP hQ hd hD in
/-- **Prime of the class of 𝔞, f_Q → (f₀, f_Q).** -/
def trip : FTri (fQ 2 4) (f0 2 4) (fQ 2 4) p where
  A := B01 2 4 a b
  B := A01 2 4 a b
  A' := M a b
  B' := M a b
  hp1 := hp1
  hP := hP
  hFb := fQ_bound 2 4
  hGb := f0_bound 2 4
  hFs := fQ_s 2 4
  hGs := f0_s 2 4
  hHb := fQ_bound 2 4
  hHs := fQ_s 2 4
  hFA := fun x y => by unfold LibPairQd.B01; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hGB := fun x y => by unfold LibPairQd.A01; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hBA1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hBA2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hAB1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hAB2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hA1 := fun k u v => by unfold LibPairQd.B01; dsimp only; (try rw [q3]); (try rw [d5]); lib_int
  hA2 := fun k u v => by unfold LibPairQd.B01; dsimp only; (try rw [q3]); (try rw [d5]); lib_int
  hFA' := fun x y => by unfold M; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hGB' := fun x y => by unfold M; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hBA1' := fun x y => by unfold M; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hBA2' := fun x y => by unfold M; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hAB1' := fun x y => by unfold M; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hAB2' := fun x y => by unfold M; dsimp only; rw [← hp]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); lib_int
  hA1' := fun k u v => by unfold M; dsimp only; (try rw [q3]); (try rw [d5]); lib_int
  hA2' := fun k u v => by unfold M; dsimp only; (try rw [q3]); (try rw [d5]); lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have ha := a_ndvd1 2 4 hp hp1 hP hd
    have hab := amb_ndvd hp hp1 hP hQ
    have prod : IDv (p : Int) (Di 4 * ((a * y - b * x) * ((a - b) * x - (a + 2 * b) * y))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (x * x + 2 * (x * y)) (-(a * a + 2 * (a * b)))) (by rw [← hp]; unfold fQ; (try rw [q3]); (try rw [d5]); lib_int)
    have prod' : IDv (p : Int) ((a * y - b * x) * ((a - b) * x - (a + 2 * b) * y)) := by
      cases euclid_int hP prod with
      | inl h => exact absurd h hd
      | inr h => exact h
    cases euclid_int hP prod' with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * (Qi 2 * (a * x) + b * x + Di 4 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (5 * b)) (by rw [← hp]; unfold fQ; (try rw [q3]); (try rw [d5]); lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (Qi 2 * (a * x) + b * x + Di 4 * (b * y)) && dB p (a * y - b * x)) = true
      rw [LibPairQd.dB_t hp0 h1', LibPairQd.dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) ((a - b) * ((a + 2 * b) * x + (2 * a - b) * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (a + 2 * b)) (by rw [← hp]; unfold fQ; (try rw [q3]); (try rw [d5]); lib_int)
      have h1' := (euclid_int hP h1).resolve_left hab
      show (dB p ((a + 2 * b) * x + (2 * a - b) * y) && dB p ((a - b) * x - (a + 2 * b) * y)) = true
      rw [LibPairQd.dB_t hp0 h1', LibPairQd.dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((4 * (Qi 2 * Di 4) - 1) * a * x) :=
      idv_eq (idv_lin (idv_lin d1 d2 10 5) (idv_lin d3 d4 8 21) 1 1) (by unfold LibPairQd.A01 M; dsimp only; (try rw [q3]); (try rw [d5]); lib_int)
    have hy : IDv (p : Int) ((4 * (Qi 2 * Di 4) - 1) * a * y) :=
      idv_eq (idv_lin (idv_lin d1 d2 (-1) 29) (idv_lin d3 d4 11 (-8)) 1 1) (by unfold LibPairQd.A01 M; dsimp only; (try rw [q3]); (try rw [d5]); lib_int)
    exact ⟨from_a 2 4 hp hp1 hP hd hD hx, from_a 2 4 hp hp1 hP hd hD hy⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (Qi 2 * (a * x) + b * x + Di 4 * (b * y)) && dB p (a * y - b * x)) = true
      rw [LibPairQd.dB_t hp0 (idv_eq (idv_lin hx hy (Qi 2 * a + b) (Di 4 * b)) (by lib_int)), LibPairQd.dB_t hp0 (idv_eq (idv_lin hx hy (-b) a) (by lib_int))]; rfl
    · show (dB p ((a + 2 * b) * x + (2 * a - b) * y) && dB p ((a - b) * x - (a + 2 * b) * y)) = true
      rw [LibPairQd.dB_t hp0 (idv_eq (idv_lin hx hy (a + 2 * b) (2 * a - b)) (by lib_int)), LibPairQd.dB_t hp0 (idv_eq (idv_lin hx hy (a - b) (-(a + 2 * b))) (by lib_int))]; rfl

end

theorem e3 : ((3 : Nat) : Int) = fQ 2 4 1 0 := rfl
theorem e5 : ((5 : Nat) : Int) = fQ 2 4 0 1 := rfl
theorem c3 : ((3 : Nat) : Int) = 3 := rfl
theorem c5 : ((5 : Nat) : Int) = 5 := rfl
theorem P3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)

/-- **p = 3, f₀ ↔ f_Q.** -/
def pair01_3 : FPair (f0 2 4) (fQ 2 4) 3 where
  A := LibPairQd.A01 2 4 1 0
  B := LibPairQd.B01 2 4 1 0
  A' := LibPairQd.A01' 2 4 1 0
  B' := LibPairQd.B01' 2 4 1 0
  hFA := fun x y => by unfold LibPairQd.A01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hGB := fun x y => by unfold LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA1 := fun k u v => by unfold LibPairQd.A01; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA2 := fun k u v => by unfold LibPairQd.A01; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hFA' := fun x y => by unfold LibPairQd.A01'; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hGB' := fun x y => by unfold LibPairQd.B01'; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA1' := fun x y => by unfold LibPairQd.A01' LibPairQd.B01'; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA2' := fun x y => by unfold LibPairQd.A01' LibPairQd.B01'; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB1' := fun x y => by unfold LibPairQd.A01' LibPairQd.B01'; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB2' := fun x y => by unfold LibPairQd.A01' LibPairQd.B01'; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA1' := fun k u v => by unfold LibPairQd.A01'; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA2' := fun k u v => by unfold LibPairQd.A01'; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hp1 := by decide
  hP := P3.2
  hFb := f0_bound 2 4
  hGb := fQ_bound 2 4
  hFs := f0_s 2 4
  hGs := fQ_s 2 4
  cover := fun x y hF => by
    have hd : IDv ((3 : Nat) : Int) (x * (x + y)) := idv_eq (idv_lin hF (idv_self ((3 : Nat) : Int)) 1 (-(5 * (y * y)))) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)
    cases euclid_int P3.2 hd with
    | inl h =>
      left; show (dB 3 (1 * x - Di 4 * (0 * y)) && dB 3 (0 * x + 0 * y + Qi 2 * (1 * y))) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq h (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (⟨y, by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int⟩ : IDv ((3 : Nat) : Int) _)]; rfl
    | inr h =>
      right; show (dB 3 (1 * x + 1 * y + Di 4 * (0 * y)) && dB 3 (0 * x - Qi 2 * (1 * y))) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq h (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (⟨-y, by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int⟩ : IDv ((3 : Nat) : Int) _)]; rfl
  both := fun x y e1 e2 => by
    have d1 := dB_true (LibTwoSqPiQ.and_split e1).1
    have d3 := dB_true (LibTwoSqPiQ.and_split e2).1
    exact ⟨idv_eq d1 (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int), idv_eq (idv_lin d3 d1 1 (-1)) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)⟩
  dvdb := fun x y hx hy => ⟨by
      show (dB 3 (1 * x - Di 4 * (0 * y)) && dB 3 (0 * x + 0 * y + Qi 2 * (1 * y))) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq hx (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l 3 hy) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl, by
      show (dB 3 (1 * x + 1 * y + Di 4 * (0 * y)) && dB 3 (0 * x - Qi 2 * (1 * y))) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_lin hx hy 1 1) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l (-3) hy) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl⟩

/-- **p = 3, f_Q → (f₀, f_Q).** -/
def trip_3 : FTri (fQ 2 4) (f0 2 4) (fQ 2 4) 3 where
  A := LibPairQd.B01 2 4 1 0
  B := LibPairQd.A01 2 4 1 0
  A' := M 1 0
  B' := M 1 0
  hFA := fun x y => by unfold LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hGB := fun x y => by unfold LibPairQd.A01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA1 := fun k u v => by unfold LibPairQd.B01; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA2 := fun k u v => by unfold LibPairQd.B01; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hFA' := fun x y => by unfold M; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hGB' := fun x y => by unfold M; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA1' := fun x y => by unfold M; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA2' := fun x y => by unfold M; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB1' := fun x y => by unfold M; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB2' := fun x y => by unfold M; dsimp only; rw [e3]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA1' := fun k u v => by unfold M; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA2' := fun k u v => by unfold M; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hp1 := by decide
  hP := P3.2
  hFb := fQ_bound 2 4
  hGb := f0_bound 2 4
  hFs := fQ_s 2 4
  hGs := f0_s 2 4
  hHb := fQ_bound 2 4
  hHs := fQ_s 2 4
  cover := fun x y hF => by
    have hd : IDv ((3 : Nat) : Int) (y * (x + 2 * y)) := idv_eq (idv_lin hF (idv_self ((3 : Nat) : Int)) 1 (-(x * x + y * y))) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)
    cases euclid_int P3.2 hd with
    | inl h =>
      left; show (dB 3 (Qi 2 * (1 * x) + 0 * x + Di 4 * (0 * y)) && dB 3 (1 * y - 0 * x)) = true
      rw [LibPairQd.dB_t (by decide) (⟨x, by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int⟩ : IDv ((3 : Nat) : Int) _), LibPairQd.dB_t (by decide) (idv_eq h (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl
    | inr h =>
      right; show (dB 3 ((1 + 2 * 0) * x + (2 * 1 - 0) * y) && dB 3 ((1 - 0) * x - (1 + 2 * 0) * y)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq h (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_lin h (idv_self ((3 : Nat) : Int)) 1 (-y)) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl
  both := fun x y e1 e2 => by
    have d2 := dB_true (LibTwoSqPiQ.and_split e1).2
    have d4 := dB_true (LibTwoSqPiQ.and_split e2).2
    exact ⟨idv_eq (idv_lin d4 d2 1 1) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int), idv_eq d2 (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)⟩
  dvdb := fun x y hx hy => ⟨by
      show (dB 3 (Qi 2 * (1 * x) + 0 * x + Di 4 * (0 * y)) && dB 3 (1 * y - 0 * x)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l 3 hx) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq hy (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl, by
      show (dB 3 ((1 + 2 * 0) * x + (2 * 1 - 0) * y) && dB 3 ((1 - 0) * x - (1 + 2 * 0) * y)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_lin hx hy 1 2) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_lin hx hy 1 (-1)) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl⟩

/-- **p = 5, f₀ ↔ f_Q.** -/
def pair01_5 : FPair (f0 2 4) (fQ 2 4) 5 where
  A := LibPairQd.A01 2 4 0 1
  B := LibPairQd.B01 2 4 0 1
  A' := LibPairQd.A01' 2 4 0 1
  B' := LibPairQd.B01' 2 4 0 1
  hFA := fun x y => by unfold LibPairQd.A01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hGB := fun x y => by unfold LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA1 := fun k u v => by unfold LibPairQd.A01; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA2 := fun k u v => by unfold LibPairQd.A01; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hFA' := fun x y => by unfold LibPairQd.A01'; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hGB' := fun x y => by unfold LibPairQd.B01'; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA1' := fun x y => by unfold LibPairQd.A01' LibPairQd.B01'; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA2' := fun x y => by unfold LibPairQd.A01' LibPairQd.B01'; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB1' := fun x y => by unfold LibPairQd.A01' LibPairQd.B01'; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB2' := fun x y => by unfold LibPairQd.A01' LibPairQd.B01'; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA1' := fun k u v => by unfold LibPairQd.A01'; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA2' := fun k u v => by unfold LibPairQd.A01'; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hp1 := by decide
  hP := P5.2
  hFb := f0_bound 2 4
  hGb := fQ_bound 2 4
  hFs := f0_s 2 4
  hGs := fQ_s 2 4
  cover := fun x y hF => by
    have hd : IDv ((5 : Nat) : Int) (x * (x + y)) := idv_eq (idv_lin hF (idv_self ((5 : Nat) : Int)) 1 (-(3 * (y * y)))) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)
    cases euclid_int P5.2 hd with
    | inl h =>
      right; show (dB 5 (0 * x + 0 * y + Di 4 * (1 * y)) && dB 5 (1 * x - Qi 2 * (0 * y))) = true
      rw [LibPairQd.dB_t (by decide) (⟨y, by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int⟩ : IDv ((5 : Nat) : Int) _), LibPairQd.dB_t (by decide) (idv_eq h (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl
    | inr h =>
      left; show (dB 5 (0 * x - Di 4 * (1 * y)) && dB 5 (1 * x + 1 * y + Qi 2 * (0 * y))) = true
      rw [LibPairQd.dB_t (by decide) (⟨-y, by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int⟩ : IDv ((5 : Nat) : Int) _), LibPairQd.dB_t (by decide) (idv_eq h (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl
  both := fun x y e1 e2 => by
    have d2 := dB_true (LibTwoSqPiQ.and_split e1).2
    have d4 := dB_true (LibTwoSqPiQ.and_split e2).2
    exact ⟨idv_eq d4 (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int), idv_eq (idv_lin d2 d4 1 (-1)) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)⟩
  dvdb := fun x y hx hy => ⟨by
      show (dB 5 (0 * x - Di 4 * (1 * y)) && dB 5 (1 * x + 1 * y + Qi 2 * (0 * y))) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l (-5) hy) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_lin hx hy 1 1) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl, by
      show (dB 5 (0 * x + 0 * y + Di 4 * (1 * y)) && dB 5 (1 * x - Qi 2 * (0 * y))) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l 5 hy) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq hx (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl⟩

/-- **p = 5, f_Q → (f₀, f_Q).** -/
def trip_5 : FTri (fQ 2 4) (f0 2 4) (fQ 2 4) 5 where
  A := LibPairQd.B01 2 4 0 1
  B := LibPairQd.A01 2 4 0 1
  A' := M 0 1
  B' := M 0 1
  hFA := fun x y => by unfold LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hGB := fun x y => by unfold LibPairQd.A01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB1 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB2 := fun x y => by unfold LibPairQd.A01 LibPairQd.B01; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA1 := fun k u v => by unfold LibPairQd.B01; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA2 := fun k u v => by unfold LibPairQd.B01; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hFA' := fun x y => by unfold M; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hGB' := fun x y => by unfold M; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA1' := fun x y => by unfold M; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hBA2' := fun x y => by unfold M; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB1' := fun x y => by unfold M; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hAB2' := fun x y => by unfold M; dsimp only; rw [e5]; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA1' := fun k u v => by unfold M; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hA2' := fun k u v => by unfold M; dsimp only; (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int
  hp1 := by decide
  hP := P5.2
  hFb := fQ_bound 2 4
  hGb := f0_bound 2 4
  hFs := fQ_s 2 4
  hGs := f0_s 2 4
  hHb := fQ_bound 2 4
  hHs := fQ_s 2 4
  cover := fun x y hF => by
    have hd : IDv ((5 : Nat) : Int) (x * (3 * x + y)) := idv_eq (idv_lin hF (idv_self ((5 : Nat) : Int)) 1 (-(y * y))) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)
    cases euclid_int P5.2 hd with
    | inl h =>
      left; show (dB 5 (Qi 2 * (0 * x) + 1 * x + Di 4 * (1 * y)) && dB 5 (0 * y - 1 * x)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_lin h (idv_self ((5 : Nat) : Int)) 1 y) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l (-1) h) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl
    | inr h =>
      right; show (dB 5 ((0 + 2 * 1) * x + (2 * 0 - 1) * y) && dB 5 ((0 - 1) * x - (0 + 2 * 1) * y)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_lin h (idv_self ((5 : Nat) : Int)) (-1) x) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_lin h (idv_self ((5 : Nat) : Int)) (-2) x) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl
  both := fun x y e1 e2 => by
    have d2 := dB_true (LibTwoSqPiQ.and_split e1).2
    have d3 := dB_true (LibTwoSqPiQ.and_split e2).1
    exact ⟨idv_eq (idv_mul_l (-1) d2) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int), idv_eq (idv_lin d3 d2 (-1) (-2)) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)⟩
  dvdb := fun x y hx hy => ⟨by
      show (dB 5 (Qi 2 * (0 * x) + 1 * x + Di 4 * (1 * y)) && dB 5 (0 * y - 1 * x)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_lin hx hy 1 5) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l (-1) hx) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl, by
      show (dB 5 ((0 + 2 * 1) * x + (2 * 0 - 1) * y) && dB 5 ((0 - 1) * x - (0 + 2 * 1) * y)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_lin hx hy 2 (-1)) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int)), LibPairQd.dB_t (by decide) (idv_eq (idv_lin hx hy (-1) (-2)) (by (try unfold LibPairQd.f0); (try unfold LibPairQd.fQ); (try unfold LibPairQd.A01); (try unfold LibPairQd.B01); (try unfold LibPairQd.A01'); (try unfold LibPairQd.B01'); (try unfold M); (try dsimp only); (try rw [q3]); (try rw [d5]); (try rw [c3]); (try rw [c5]); lib_int))]; rfl⟩

end LibPair59

#print axioms LibPair59.trip
#print axioms LibPair59.pair01_3
#print axioms LibPair59.trip_3
#print axioms LibPair59.pair01_5
#print axioms LibPair59.trip_5

#print axioms LibPair59.q3
#print axioms LibPair59.d5
#print axioms LibPair59.amb_ndvd
#print axioms LibPair59.e3
#print axioms LibPair59.e5
#print axioms LibPair59.c3
#print axioms LibPair59.c5
#print axioms LibPair59.P3
#print axioms LibPair59.P5
