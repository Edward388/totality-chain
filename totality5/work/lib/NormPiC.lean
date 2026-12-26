/-
  lib/NormPiC.lean — T46 shared library (G1518, theta series of x² + xy + c·y²): the split prime relation.

  π = u + vω, N(π) = p prime, p ∤ 4c − 1 (c = c' + 1).  A w: π ∣ w,  B w: π̄ ∣ w  (Boolean tests piB).
    v_ndvd            p ∤ v
    cover             p ∣ N(w) ⇒ A w ∨ B w
    both_dvd          A w ∧ B w ⇒ p ∣ x ∧ p ∣ y;  dvd_both: the converse
    cnt_incl_excl     P ⇒ A ∨ B gives  #P + #(P∧A∧B) = #(P∧A) + #(P∧B)
    split_ndvd        p ∤ n ⇒ R(pn) = 2R(n)
    split_dvd         R(p·pm) + R(m) = 2R(pm)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPiB

namespace LibNormPiC
open LibMod LibSumScale LibGcd LibIntBox LibNormPiA LibNormPiB

section
variable {c' : Nat} {u v : Int} {p : Nat}

theorem idv_eq {d E F : Int} (h : IDv d F) (e : E = F) : IDv d E := by rw [e]; exact h

theorem idv_mul_l {d : Int} (a : Int) {x : Int} (h : IDv d x) : IDv d (a * x) := by
  obtain ⟨k, hk⟩ := h; exact ⟨a * k, by rw [hk]; lib_int⟩

theorem idv_self (d : Int) : IDv d d := ⟨1, by lib_int⟩

theorem v_ndvd (hp : Nf (c' + 1) u v = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) :
    ¬ IDv (p : Int) v := fun hv => by
  have hu2 : IDv (p : Int) (u * u) := idv_eq (idv_lin (idv_self (p : Int)) hv 1 (-u - ((c' + 1 : Nat) : Int) * v))
    (by rw [← hp]; unfold Nf; lib_int)
  have hu : IDv (p : Int) u := (euclid_int hP hu2).elim id id
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨v', hv'⟩ := hv
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * Nf (c' + 1) u' v') := by
    rw [show (p : Int) * ((p : Int) * Nf (c' + 1) u' v') = Nf (c' + 1) ((p : Int) * u') ((p : Int) * v') by rw [Nf_smul]; lib_int,
      ← hu', ← hv', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

/-- coordinates of π̄·w -/
theorem cA1 (x y : Int) : (mulO (c' + 1) (u + v) (-v) x y).1 = (u + v) * x + ((c' + 1 : Nat) : Int) * v * y := by
  unfold mulO; dsimp only; lib_int
theorem cA2 (x y : Int) : (mulO (c' + 1) (u + v) (-v) x y).2 = u * y - v * x := by
  unfold mulO; dsimp only; lib_int
/-- coordinates of π·w (π̄̄ = π) -/
theorem cB1 (x y : Int) : (mulO (c' + 1) (u + v + -v) (- -v) x y).1 = u * x - ((c' + 1 : Nat) : Int) * v * y := by
  unfold mulO; dsimp only; lib_int
theorem cB2 (x y : Int) : (mulO (c' + 1) (u + v + -v) (- -v) x y).2 = u * y + v * x + v * y := by
  unfold mulO; dsimp only; lib_int

theorem cover (hp : Nf (c' + 1) u v = (p : Int)) (hp0 : 0 < p) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    {x y : Int} (hN : IDv (p : Int) (Nf (c' + 1) x y)) :
    piB (c' + 1) u v p x y = true ∨ piB (c' + 1) (u + v) (-v) p x y = true := by
  have hv := v_ndvd hp hp1 hP
  have prod : IDv (p : Int) ((u * y - v * x) * (u * y + v * x + v * y)) :=
    idv_eq (idv_lin (idv_self (p : Int)) hN (y * y) (-(v * v)))
      (by rw [← hp]; unfold Nf; lib_int)
  cases euclid_int hP prod with
  | inl h2 =>
    left
    have h1' : IDv (p : Int) (v * ((u + v) * x + ((c' + 1 : Nat) : Int) * v * y)) :=
      idv_eq (idv_lin h2 (idv_self (p : Int)) (-(u + v)) y) (by rw [← hp]; unfold Nf; lib_int)
    have h1 := (euclid_int hP h1').resolve_left hv
    unfold piB; rw [cA1, cA2, dB_of hp0 h1, dB_of hp0 h2]; rfl
  | inr h2 =>
    right
    have h1' : IDv (p : Int) (v * (u * x - ((c' + 1 : Nat) : Int) * v * y)) :=
      idv_eq (idv_lin h2 (idv_self (p : Int)) u (-y)) (by rw [← hp]; unfold Nf; lib_int)
    have h1 := (euclid_int hP h1').resolve_left hv
    unfold piB; rw [cB1, cB2, dB_of hp0 h1, dB_of hp0 h2]; rfl

theorem both_dvd (hp : Nf (c' + 1) u v = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hD : ¬ p ∣ 4 * c' + 3) {x y : Int}
    (hA : piB (c' + 1) u v p x y = true) (hB : piB (c' + 1) (u + v) (-v) p x y = true) :
    IDv (p : Int) x ∧ IDv (p : Int) y := by
  have hv := v_ndvd hp hp1 hP
  unfold piB at hA hB
  rw [cA1, cA2] at hA
  rw [cB1, cB2] at hB
  have a2 := dB_true (LibTwoSqPiQ.and_split hA).2
  have b2 := dB_true (LibTwoSqPiQ.and_split hB).2
  -- p ∣ (2u + v) y
  have s : IDv (p : Int) ((2 * u + v) * y) := idv_eq (idv_lin a2 b2 1 1) (by lib_int)
  have h2uv : ¬ IDv (p : Int) (2 * u + v) := fun h => by
    have e : IDv (p : Int) (((4 * c' + 3 : Nat) : Int) * (v * v)) :=
      idv_eq (idv_lin (idv_self (p : Int)) h 4 (-(2 * u + v))) (by
        rw [← hp]; unfold Nf
        show (4 * (c' : Int) + 3) * (v * v) = 4 * (u * u + u * v + ((c' : Int) + 1) * (v * v)) + -(2 * u + v) * (2 * u + v)
        lib_int)
    cases euclid_int hP e with
    | inl h' => exact hD (idv_natAbs h')
    | inr h' => exact hv ((euclid_int hP h').elim id id)
  have hy := (euclid_int hP s).resolve_left h2uv
  have hvx : IDv (p : Int) (v * x) := idv_eq (idv_lin (idv_mul_l u hy) a2 1 (-1)) (by lib_int)
  exact ⟨(euclid_int hP hvx).resolve_left hv, hy⟩

theorem dvd_both (hp0 : 0 < p) {x y : Int} (hx : IDv (p : Int) x) (hy : IDv (p : Int) y) :
    piB (c' + 1) u v p x y = true ∧ piB (c' + 1) (u + v) (-v) p x y = true := by
  unfold piB
  rw [cA1, cA2, cB1, cB2,
    dB_of hp0 (idv_eq (idv_lin hx hy (u + v) (((c' + 1 : Nat) : Int) * v)) (by lib_int)),
    dB_of hp0 (idv_eq (idv_lin hy hx u (-v)) (by lib_int)),
    dB_of hp0 (idv_eq (idv_lin hx hy u (-(((c' + 1 : Nat) : Int) * v))) (by lib_int)),
    dB_of hp0 (idv_eq (idv_lin hy hx (u + v) v) (by lib_int))]
  exact ⟨rfl, rfl⟩

end

theorem cnt_incl_excl (P A B : Int → Int → Bool) (L : Nat) (h : ∀ x y, P x y = true → A x y = true ∨ B x y = true) :
    CntZ P L + CntZ (fun x y => P x y && A x y && B x y) L = CntZ (fun x y => P x y && A x y) L + CntZ (fun x y => P x y && B x y) L := by
  unfold CntZ
  rw [← LibCountBij.S1_add2, ← LibCountBij.S1_add2]
  exact S1_ext _ _ _ (fun i _ => LibTwoSqPiQ.incl_excl _ _ _ (h _ _))

end LibNormPiC

#print axioms LibNormPiC.idv_eq
#print axioms LibNormPiC.idv_mul_l
#print axioms LibNormPiC.idv_self
#print axioms LibNormPiC.v_ndvd
#print axioms LibNormPiC.cA1
#print axioms LibNormPiC.cA2
#print axioms LibNormPiC.cB1
#print axioms LibNormPiC.cB2
#print axioms LibNormPiC.cover
#print axioms LibNormPiC.both_dvd
#print axioms LibNormPiC.dvd_both
#print axioms LibNormPiC.cnt_incl_excl
