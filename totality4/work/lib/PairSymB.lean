/-
  lib/PairSymB.lean — T46 shared library (G1562b): the cross packages of the genus pair f₁ = x² + xy + q²y²,
  f₂ = qx² + xy + qy² (q = qN + 1, LibPairSymA) at a prime p = f₂(a, b) (ρ = qa + bω ∈ I = (q, ω), N ρ = qp),
  p ∤ q(2q − 1)(2q + 1); the second prime uses the swapped point (b, a) (f₂ is symmetric). Generalises Pair15B.

    a_ndvd, b_ndvd, sq_ndvd   p ∤ a, p ∤ b, p ∤ a² − b²
    AX, BX                    AX(u, v) = ρ̄β/q (f₁(AX) = p f₂),  BX(x, y) = ρw in I-coordinates (f₂(BX) = p f₁)
    pairB12                   FPair f₁ f₂ p   (A = AX, B = BX)
    pairB21                   FPair f₂ f₁ p   (A = BX, B = AX)
  Cover identities: BX₁BX₁′ = ab·f₁ − xy·p, a·BX₂ = yp + b·BX₁;  q·AX₂AX₂′ = ab·f₂ − uv·p, a·AX₁ = up + qb·AX₂.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairSymA

namespace LibPairSymB
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibPairSymA

def AX (q a b : Int) (u v : Int) : Int × Int := ((q * a + b) * u + q * (b * v), a * v - b * u)
def BX (q a b : Int) (x y : Int) : Int × Int := (a * x - q * (b * y), b * x + q * (a * y) + b * y)

section
variable {qN : Nat} {a b : Int} {p : Nat} (hp : f2q (Qc qN) a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (hq : ¬ IDv (p : Int) (Qc qN)) (hm : ¬ IDv (p : Int) (2 * Qc qN - 1)) (hpl : ¬ IDv (p : Int) (2 * Qc qN + 1))

theorem hp' (hp : f2q (Qc qN) a b = (p : Int)) : f2q (Qc qN) b a = (p : Int) := by rw [← hp]; unfold f2q; lib_int

include hp hp1 in
theorem ab_ndvd (ha : IDv (p : Int) a) (hb : IDv (p : Int) b) : False := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * f2q (Qc qN) a' b') := by
    rw [show (p : Int) * ((p : Int) * f2q (Qc qN) a' b') = f2q (Qc qN) ((p : Int) * a') ((p : Int) * b') by rw [f2q_s]; lib_int,
      ← ha', ← hb', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

include hp hp1 hP hq in
theorem a_ndvd : ¬ IDv (p : Int) a := fun ha => by
  have hb2 : IDv (p : Int) (Qc qN * (b * b)) :=
    idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-(Qc qN * a + b))) (by rw [← hp]; unfold f2q; lib_int)
  have hb : IDv (p : Int) b := ((euclid_int hP ((euclid_int hP hb2).resolve_left hq)).elim id id)
  exact ab_ndvd hp hp1 ha hb

include hp hp1 hP hq in
theorem b_ndvd : ¬ IDv (p : Int) b := fun hb =>
  a_ndvd (hp' hp) hp1 hP hq hb

include hp hp1 hP hq hm hpl in
theorem sq_ndvd : ¬ IDv (p : Int) (a * a - b * b) := fun h => by
  have ha := a_ndvd hp hp1 hP hq
  have e : a * a - b * b = (a + b) * (a - b) := by lib_int
  rw [e] at h
  cases euclid_int hP h with
  | inl hs =>
    have h3a : IDv (p : Int) ((2 * Qc qN - 1) * (a * a)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hs 1 (-(Qc qN * b - (Qc qN - 1) * a))) (by rw [← hp]; unfold f2q; lib_int)
    cases euclid_int hP h3a with
    | inl h' => exact hm h'
    | inr h' => exact ha ((euclid_int hP h').elim id id)
  | inr hd =>
    have h5a : IDv (p : Int) ((2 * Qc qN + 1) * (a * a)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hd 1 (Qc qN * b + (Qc qN + 1) * a)) (by rw [← hp]; unfold f2q; lib_int)
    cases euclid_int hP h5a with
    | inl h' => exact hpl h'
    | inr h' => exact ha ((euclid_int hP h').elim id id)

include hp hp1 hP hq hm hpl in
def pairB12 : FPair (f1q (Qc qN)) (f2q (Qc qN)) p where
  A := AX (Qc qN) a b
  B := BX (Qc qN) a b
  A' := AX (Qc qN) b a
  B' := BX (Qc qN) b a
  hp1 := hp1
  hP := hP
  hFb := f1q_bound qN
  hGb := f2q_bound qN
  hFs := f1q_s (Qc qN)
  hGs := f2q_s (Qc qN)
  hFA := fun x y => by unfold AX; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hGB := fun x y => by unfold BX; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hBA1 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hBA2 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hAB1 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hAB2 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hA1 := fun k u v => by unfold AX; dsimp only; lib_int
  hA2 := fun k u v => by unfold AX; dsimp only; lib_int
  hFA' := fun x y => by unfold AX; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hGB' := fun x y => by unfold BX; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hBA1' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hBA2' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hAB1' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hAB2' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hA1' := fun k u v => by unfold AX; dsimp only; lib_int
  hA2' := fun k u v => by unfold AX; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have prod : IDv (p : Int) ((a * x - Qc qN * (b * y)) * (b * x - Qc qN * (a * y))) :=
      idv_eq (idv_lin hF (idv_self (p : Int)) (a * b) (-(x * y))) (by rw [← hp]; unfold f1q f2q; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * (b * x + Qc qN * (a * y) + b * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y b) (by rw [← hp]; unfold f2q; lib_int)
      have h1' := (euclid_int hP h1).resolve_left (a_ndvd hp hp1 hP hq)
      show (dB p (a * x - Qc qN * (b * y)) && dB p (b * x + Qc qN * (a * y) + b * y)) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (a * x + Qc qN * (b * y) + a * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y a) (by rw [← hp]; unfold f2q; lib_int)
      have h1' := (euclid_int hP h1).resolve_left (b_ndvd hp hp1 hP hq)
      show (dB p (b * x - Qc qN * (a * y)) && dB p (a * x + Qc qN * (b * y) + a * y)) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
  both := fun x y e1 e2 => by
    have hs := sq_ndvd hp hp1 hP hq hm hpl
    obtain ⟨u1, _⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, _⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d3 := dB_true w1
    have hx : IDv (p : Int) ((a * a - b * b) * x) := idv_eq (idv_lin d1 d3 a (-b)) (by unfold BX; dsimp only; lib_int)
    have hy : IDv (p : Int) (Qc qN * ((a * a - b * b) * y)) := idv_eq (idv_lin d1 d3 b (-a)) (by unfold BX; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs,
      (euclid_int hP ((euclid_int hP hy).resolve_left hq)).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (a * x - Qc qN * (b * y)) && dB p (b * x + Qc qN * (a * y) + b * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(Qc qN * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hx hy b (Qc qN * a + b)) (by lib_int))]; rfl
    · show (dB p (b * x - Qc qN * (a * y)) && dB p (a * x + Qc qN * (b * y) + a * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy b (-(Qc qN * a))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hx hy a (Qc qN * b + a)) (by lib_int))]; rfl

include hp hp1 hP hq hm hpl in
def pairB21 : FPair (f2q (Qc qN)) (f1q (Qc qN)) p where
  A := BX (Qc qN) a b
  B := AX (Qc qN) a b
  A' := BX (Qc qN) b a
  B' := AX (Qc qN) b a
  hp1 := hp1
  hP := hP
  hFb := f2q_bound qN
  hGb := f1q_bound qN
  hFs := f2q_s (Qc qN)
  hGs := f1q_s (Qc qN)
  hFA := fun x y => by unfold BX; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hGB := fun x y => by unfold AX; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hBA1 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hBA2 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hAB1 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hAB2 := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hA1 := fun k u v => by unfold BX; dsimp only; lib_int
  hA2 := fun k u v => by unfold BX; dsimp only; lib_int
  hFA' := fun x y => by unfold BX; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hGB' := fun x y => by unfold AX; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hBA1' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hBA2' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hAB1' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hAB2' := fun x y => by unfold AX BX; dsimp only; rw [← hp]; unfold f2q; lib_int
  hA1' := fun k u v => by unfold BX; dsimp only; lib_int
  hA2' := fun k u v => by unfold BX; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have prodq : IDv (p : Int) (Qc qN * ((a * y - b * x) * (b * y - a * x))) :=
      idv_eq (idv_lin hF (idv_self (p : Int)) (a * b) (-(x * y))) (by rw [← hp]; unfold f2q; lib_int)
    have prod := (euclid_int hP prodq).resolve_left hq
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * ((Qc qN * a + b) * x + Qc qN * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (Qc qN * b)) (by rw [← hp]; unfold f2q; lib_int)
      have h1' := (euclid_int hP h1).resolve_left (a_ndvd hp hp1 hP hq)
      show (dB p ((Qc qN * a + b) * x + Qc qN * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * ((Qc qN * b + a) * x + Qc qN * (a * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (Qc qN * a)) (by rw [← hp]; unfold f2q; lib_int)
      have h1' := (euclid_int hP h1).resolve_left (b_ndvd hp hp1 hP hq)
      show (dB p ((Qc qN * b + a) * x + Qc qN * (a * y)) && dB p (b * y - a * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := sq_ndvd hp hp1 hP hq hm hpl
    obtain ⟨_, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨_, w2⟩ := LibTwoSqPiQ.and_split e2
    have d2 := dB_true u2; have d4 := dB_true w2
    have hx : IDv (p : Int) ((a * a - b * b) * x) := idv_eq (idv_lin d2 d4 b (-a)) (by unfold AX; dsimp only; lib_int)
    have hy : IDv (p : Int) ((a * a - b * b) * y) := idv_eq (idv_lin d2 d4 a (-b)) (by unfold AX; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((Qc qN * a + b) * x + Qc qN * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (Qc qN * a + b) (Qc qN * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p ((Qc qN * b + a) * x + Qc qN * (a * y)) && dB p (b * y - a * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (Qc qN * b + a) (Qc qN * a)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx b (-a)) (by lib_int))]; rfl

end

end LibPairSymB

#print axioms LibPairSymB.a_ndvd
#print axioms LibPairSymB.sq_ndvd
#print axioms LibPairSymB.pairB12
#print axioms LibPairSymB.pairB21

#print axioms LibPairSymB.hp'
#print axioms LibPairSymB.ab_ndvd
#print axioms LibPairSymB.b_ndvd
