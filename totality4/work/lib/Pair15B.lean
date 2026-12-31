/-
  lib/Pair15B.lean — T46 shared library (G1557c, discriminant −15): the cross packages at an odd prime p = f₂(a, b)
  (ρ = 2a + bω ∈ I = (2, ω), N ρ = 2p), p ∤ 30; the second prime uses the swapped point (b, a) (f₂ is symmetric).

    a_ndvd, b_ndvd, sq_ndvd   p ∤ a, p ∤ b, p ∤ a² − b²
    AX, BX                    AX(u, v) = ρ̄β/2 (f₁(AX) = p f₂),  BX(x, y) = ρw in I-coordinates (f₂(BX) = p f₁)
    pairB12                   FPair f₁ f₂ p   (A = AX, B = BX)
    pairB21                   FPair f₂ f₁ p   (A = BX, B = AX)
    relB                      r₁(pn) + [p ∣ n] r₁(n/p) = 2 r₂(n),  r₂(pn) + [p ∣ n] r₂(n/p) = 2 r₁(n)
  Cover identities: BX₁BX₁′ = ab·f₁ − xy·p, a·BX₂ = yp + b·BX₁;  2·AX₂AX₂′ = ab·f₂ − uv·p, a·AX₁ = up + 2b·AX₂.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair15A

namespace LibPair15B
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibSplit15 LibFormCount LibFormRel LibPair15A

def AX (a b : Int) (u v : Int) : Int × Int := ((2 * a + b) * u + 2 * (b * v), a * v - b * u)
def BX (a b : Int) (x y : Int) : Int × Int := (a * x - 2 * (b * y), b * x + 2 * (a * y) + b * y)

section
variable {a b : Int} {p : Nat} (hp : f2 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3) (h5 : ¬ p ∣ 5)

theorem hp' (hp : f2 a b = (p : Int)) : f2 b a = (p : Int) := by rw [← hp]; unfold f2; lib_int

include hp hp1 in
theorem ab_ndvd (ha : IDv (p : Int) a) (hb : IDv (p : Int) b) : False := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * f2 a' b') := by
    rw [show (p : Int) * ((p : Int) * f2 a' b') = f2 ((p : Int) * a') ((p : Int) * b') by rw [f2_s]; lib_int,
      ← ha', ← hb', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

include hp hp1 hP h2 in
theorem a_ndvd : ¬ IDv (p : Int) a := fun ha => by
  have hb2 : IDv (p : Int) (2 * (b * b)) :=
    idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-(2 * a + b))) (by rw [← hp]; unfold f2; lib_int)
  have hb : IDv (p : Int) b := ((euclid_int hP ((euclid_int hP hb2).resolve_left (fun h => h2 (idv_natAbs h)))).elim id id)
  exact ab_ndvd hp hp1 ha hb

include hp hp1 hP h2 in
theorem b_ndvd : ¬ IDv (p : Int) b := fun hb =>
  a_ndvd (hp' hp) hp1 hP h2 hb

include hp hp1 hP h2 h3 h5 in
theorem sq_ndvd : ¬ IDv (p : Int) (a * a - b * b) := fun h => by
  have ha := a_ndvd hp hp1 hP h2
  have e : a * a - b * b = (a + b) * (a - b) := by lib_int
  rw [e] at h
  cases euclid_int hP h with
  | inl hs =>
    have h3a : IDv (p : Int) (3 * (a * a)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hs 1 (-(2 * b - a))) (by rw [← hp]; unfold f2; lib_int)
    cases euclid_int hP h3a with
    | inl h' => exact h3 (idv_natAbs h')
    | inr h' => exact ha ((euclid_int hP h').elim id id)
  | inr hd =>
    have h5a : IDv (p : Int) (5 * (a * a)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hd 1 (2 * b + 3 * a)) (by rw [← hp]; unfold f2; lib_int)
    cases euclid_int hP h5a with
    | inl h' => exact h5 (idv_natAbs h')
    | inr h' => exact ha ((euclid_int hP h').elim id id)

include hp hp1 hP h2 h3 h5 in
def pairB12 : FPair f1 f2 p where
  A := AX a b
  B := BX a b
  A' := AX b a
  B' := BX b a
  hp1 := hp1
  hP := hP
  hFb := f1_bound
  hGb := f2_bound
  hFs := f1_s
  hGs := f2_s
  hFA := fun x y => by unfold AX; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB := fun x y => by unfold BX; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hBA2 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB1 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB2 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hA1 := fun k u v => by unfold AX; dsimp only; lib_int
  hA2 := fun k u v => by unfold AX; dsimp only; lib_int
  hFA' := fun x y => by unfold AX; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB' := fun x y => by unfold BX; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hBA2' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB1' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB2' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hA1' := fun k u v => by unfold AX; dsimp only; lib_int
  hA2' := fun k u v => by unfold AX; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have prod : IDv (p : Int) ((a * x - 2 * (b * y)) * (b * x - 2 * (a * y))) :=
      idv_eq (idv_lin hF (idv_self (p : Int)) (a * b) (-(x * y))) (by rw [← hp]; unfold f1 f2; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * (b * x + 2 * (a * y) + b * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y b) (by rw [← hp]; unfold f2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left (a_ndvd hp hp1 hP h2)
      show (dB p (a * x - 2 * (b * y)) && dB p (b * x + 2 * (a * y) + b * y)) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (a * x + 2 * (b * y) + a * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y a) (by rw [← hp]; unfold f2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left (b_ndvd hp hp1 hP h2)
      show (dB p (b * x - 2 * (a * y)) && dB p (a * x + 2 * (b * y) + a * y)) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
  both := fun x y e1 e2 => by
    have hs := sq_ndvd hp hp1 hP h2 h3 h5
    obtain ⟨u1, _⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, _⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d3 := dB_true w1
    have hx : IDv (p : Int) ((a * a - b * b) * x) := idv_eq (idv_lin d1 d3 a (-b)) (by unfold BX; dsimp only; lib_int)
    have hy : IDv (p : Int) (2 * ((a * a - b * b) * y)) := idv_eq (idv_lin d1 d3 b (-a)) (by unfold BX; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs,
      (euclid_int hP (two_ndvd' h2 hP hy)).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (a * x - 2 * (b * y)) && dB p (b * x + 2 * (a * y) + b * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(2 * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hx hy b (2 * a + b)) (by lib_int))]; rfl
    · show (dB p (b * x - 2 * (a * y)) && dB p (a * x + 2 * (b * y) + a * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy b (-(2 * a))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hx hy a (2 * b + a)) (by lib_int))]; rfl
where
  two_ndvd' {z : Int} (h2 : ¬ p ∣ 2) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h : IDv (p : Int) (2 * z)) : IDv (p : Int) z :=
    (euclid_int hP h).resolve_left (fun h' => h2 (idv_natAbs (show IDv (p : Int) ((2 : Nat) : Int) from h')))

include hp hp1 hP h2 h3 h5 in
def pairB21 : FPair f2 f1 p where
  A := BX a b
  B := AX a b
  A' := BX b a
  B' := AX b a
  hp1 := hp1
  hP := hP
  hFb := f2_bound
  hGb := f1_bound
  hFs := f2_s
  hGs := f1_s
  hFA := fun x y => by unfold BX; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB := fun x y => by unfold AX; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hBA2 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB1 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB2 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hA1 := fun k u v => by unfold BX; dsimp only; lib_int
  hA2 := fun k u v => by unfold BX; dsimp only; lib_int
  hFA' := fun x y => by unfold BX; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB' := fun x y => by unfold AX; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hBA2' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB1' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB2' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2; lib_int
  hA1' := fun k u v => by unfold BX; dsimp only; lib_int
  hA2' := fun k u v => by unfold BX; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have prod2 : IDv (p : Int) (2 * ((a * y - b * x) * (b * y - a * x))) :=
      idv_eq (idv_lin hF (idv_self (p : Int)) (a * b) (-(x * y))) (by rw [← hp]; unfold f2; lib_int)
    have prod := (euclid_int hP prod2).resolve_left (fun h' => h2 (idv_natAbs h'))
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * ((2 * a + b) * x + 2 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (2 * b)) (by rw [← hp]; unfold f2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left (a_ndvd hp hp1 hP h2)
      show (dB p ((2 * a + b) * x + 2 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * ((2 * b + a) * x + 2 * (a * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (2 * a)) (by rw [← hp]; unfold f2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left (b_ndvd hp hp1 hP h2)
      show (dB p ((2 * b + a) * x + 2 * (a * y)) && dB p (b * y - a * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := sq_ndvd hp hp1 hP h2 h3 h5
    obtain ⟨_, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨_, w2⟩ := LibTwoSqPiQ.and_split e2
    have d2 := dB_true u2; have d4 := dB_true w2
    have hx : IDv (p : Int) ((a * a - b * b) * x) := idv_eq (idv_lin d2 d4 b (-a)) (by unfold AX; dsimp only; lib_int)
    have hy : IDv (p : Int) ((a * a - b * b) * y) := idv_eq (idv_lin d2 d4 a (-b)) (by unfold AX; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((2 * a + b) * x + 2 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * a + b) (2 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p ((2 * b + a) * x + 2 * (a * y)) && dB p (b * y - a * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * b + a) (2 * a)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx b (-a)) (by lib_int))]; rfl

include hp hp1 hP h2 h3 h5 in
/-- **f₂-prime relations.** p = f₂(a, b) odd, p ∤ 15: the two forms are exchanged by T_p. -/
theorem relB (n : Nat) : RF f1 (p * n) + Cn (pairB12 hp hp1 hP h2 h3 h5) n = RF f2 n + RF f2 n
    ∧ RF f2 (p * n) + Cn (pairB21 hp hp1 hP h2 h3 h5) n = RF f1 n + RF f1 n :=
  ⟨rel _ n, rel _ n⟩

end

end LibPair15B

#print axioms LibPair15B.a_ndvd
#print axioms LibPair15B.sq_ndvd
#print axioms LibPair15B.pairB12
#print axioms LibPair15B.pairB21
#print axioms LibPair15B.relB

#print axioms LibPair15B.hp'
#print axioms LibPair15B.ab_ndvd
#print axioms LibPair15B.b_ndvd
