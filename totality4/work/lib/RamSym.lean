/-
  lib/RamSym.lean — T46 shared library (G1562c): ramified primes and descent steps for the genus pair
  f₁ = x² + xy + q²y², f₂ = qx² + xy + qy² (q = qN + 1, LibPairSymA/B).

    ram_m        L = 2q − 1 prime:  RF f₁ (Ln) = RF f₂ n,  RF f₂ (Ln) = RF f₁ n     (L = f₂(1, −1), f₁ ≡ (x + qy)²)
    ram_p        L = 2q + 1 prime:  the same                                         (L = f₂(1, 1),  f₁ ≡ (x − qy)²)
    desc_gen     f₂(a, b) = ℓ, ℓ ∣ BX(x, y), f₁(x, y) = ℓm  ⇒  f₂(BX/ℓ) = m
    desc_gen2    f₂(a, b) = ℓ, ℓ ∣ AX(u, v), f₂(u, v) = ℓm  ⇒  f₁(AX/ℓ) = m
    desc_m, desc_p   f₁(x, y) = Lm (L = 2q ∓ 1 prime) ⇒ f₂(·, ·) = m
    desc_q1      q prime, f₁(a, b) = qm ⇒ f₂(·, ·) = m;   desc_q2   q prime, f₂(a, b) = qm ⇒ f₁(·, ·) = m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairSymB
import lib.FormRam

namespace LibRamSym
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRam LibPairSymA LibPairSymB

section
variable {qN : Nat} {L : Nat}

theorem L_ndvd_q {s : Int} (hL : (L : Int) = 2 * Qc qN + s) (hs : s * s = 1) (hL1 : 1 < L) : ¬ IDv (L : Int) (Qc qN) := fun h => by
  have h1 : IDv (L : Int) (s * s) := idv_eq (idv_lin (idv_self (L : Int)) h s (-(2 * s))) (by rw [hL]; lib_int)
  rw [hs] at h1
  have := LibGcd.dvd_one' (idv_natAbs h1)
  rw [this] at hL1; exact Nat.lt_irrefl 1 hL1

theorem ram_m (hL : (L : Int) = 2 * Qc qN - 1) (hLP : LibPrimePow.Prime L) (n : Nat) :
    RF (f1q (Qc qN)) (L * n) = RF (f2q (Qc qN)) n ∧ RF (f2q (Qc qN)) (L * n) = RF (f1q (Qc qN)) n := by
  have hL0 : 0 < L := Nat.lt_trans Nat.zero_lt_one hLP.1
  have hLq := L_ndvd_q (qN := qN) (s := -1) (by rw [hL]; lib_int) (by decide) hLP.1
  refine ⟨ram_gen (f1q (Qc qN)) (f2q (Qc qN)) (AX (Qc qN) 1 (-1)) (BX (Qc qN) 1 (-1)) (p := L) hL0 n (f1q_bound qN) (f2q_bound qN)
    (fun x y => by unfold AX f1q f2q; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold BX f1q f2q; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun k u v => by unfold AX; dsimp only; lib_int) (fun k u v => by unfold AX; dsimp only; lib_int) (f2q_s (Qc qN))
    (fun x y hF => ?_),
    ram_gen (f2q (Qc qN)) (f1q (Qc qN)) (BX (Qc qN) 1 (-1)) (AX (Qc qN) 1 (-1)) (p := L) hL0 n (f2q_bound qN) (f1q_bound qN)
    (fun x y => by unfold BX f1q f2q; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX f1q f2q; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun k u v => by unfold BX; dsimp only; lib_int) (fun k u v => by unfold BX; dsimp only; lib_int) (f1q_s (Qc qN))
    (fun x y hF => ?_)⟩
  · have hs : IDv (L : Int) ((x + Qc qN * y) * (x + Qc qN * y)) :=
      idv_eq (idv_lin hF (idv_self (L : Int)) 1 (x * y)) (by unfold f1q; rw [hL]; lib_int)
    have h := (euclid_int hLP.2 hs).elim id id
    show (dB L (1 * x - Qc qN * (-1 * y)) && dB L (-1 * x + Qc qN * (1 * y) + -1 * y)) = true
    rw [dB_t hL0 (idv_eq (E := 1 * x - Qc qN * (-1 * y)) h (by lib_int)),
      dB_t hL0 (idv_eq (E := -1 * x + Qc qN * (1 * y) + -1 * y) (idv_lin h (idv_self (L : Int)) (-1) y) (by rw [hL]; lib_int))]; rfl
  · have hs : IDv (L : Int) (Qc qN * ((x + y) * (x + y))) :=
      idv_eq (idv_lin hF (idv_self (L : Int)) 1 (x * y)) (by unfold f2q; rw [hL]; lib_int)
    have h := (euclid_int hLP.2 ((euclid_int hLP.2 hs).resolve_left hLq)).elim id id
    show (dB L ((Qc qN * 1 + -1) * x + Qc qN * (-1 * y)) && dB L (1 * y - -1 * x)) = true
    rw [dB_t hL0 (idv_eq (E := (Qc qN * 1 + -1) * x + Qc qN * (-1 * y)) (idv_lin h (idv_self (L : Int)) (-Qc qN) x) (by rw [hL]; lib_int)),
      dB_t hL0 (idv_eq (E := 1 * y - -1 * x) h (by lib_int))]; rfl

theorem ram_p (hL : (L : Int) = 2 * Qc qN + 1) (hLP : LibPrimePow.Prime L) (n : Nat) :
    RF (f1q (Qc qN)) (L * n) = RF (f2q (Qc qN)) n ∧ RF (f2q (Qc qN)) (L * n) = RF (f1q (Qc qN)) n := by
  have hL0 : 0 < L := Nat.lt_trans Nat.zero_lt_one hLP.1
  have hLq := L_ndvd_q (s := 1) hL (by decide) hLP.1
  refine ⟨ram_gen (f1q (Qc qN)) (f2q (Qc qN)) (AX (Qc qN) 1 1) (BX (Qc qN) 1 1) (p := L) hL0 n (f1q_bound qN) (f2q_bound qN)
    (fun x y => by unfold AX f1q f2q; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold BX f1q f2q; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun k u v => by unfold AX; dsimp only; lib_int) (fun k u v => by unfold AX; dsimp only; lib_int) (f2q_s (Qc qN))
    (fun x y hF => ?_),
    ram_gen (f2q (Qc qN)) (f1q (Qc qN)) (BX (Qc qN) 1 1) (AX (Qc qN) 1 1) (p := L) hL0 n (f2q_bound qN) (f1q_bound qN)
    (fun x y => by unfold BX f1q f2q; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX f1q f2q; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [hL]; lib_int)
    (fun k u v => by unfold BX; dsimp only; lib_int) (fun k u v => by unfold BX; dsimp only; lib_int) (f1q_s (Qc qN))
    (fun x y hF => ?_)⟩
  · have hs : IDv (L : Int) ((x - Qc qN * y) * (x - Qc qN * y)) :=
      idv_eq (idv_lin hF (idv_self (L : Int)) 1 (-(x * y))) (by unfold f1q; rw [hL]; lib_int)
    have h := (euclid_int hLP.2 hs).elim id id
    show (dB L (1 * x - Qc qN * (1 * y)) && dB L (1 * x + Qc qN * (1 * y) + 1 * y)) = true
    rw [dB_t hL0 (idv_eq (E := 1 * x - Qc qN * (1 * y)) h (by lib_int)),
      dB_t hL0 (idv_eq (E := 1 * x + Qc qN * (1 * y) + 1 * y) (idv_lin h (idv_self (L : Int)) 1 y) (by rw [hL]; lib_int))]; rfl
  · have hs : IDv (L : Int) (Qc qN * ((x - y) * (x - y))) :=
      idv_eq (idv_lin hF (idv_self (L : Int)) 1 (-(x * y))) (by unfold f2q; rw [hL]; lib_int)
    have h := (euclid_int hLP.2 ((euclid_int hLP.2 hs).resolve_left hLq)).elim id id
    show (dB L ((Qc qN * 1 + 1) * x + Qc qN * (1 * y)) && dB L (1 * y - 1 * x)) = true
    rw [dB_t hL0 (idv_eq (E := (Qc qN * 1 + 1) * x + Qc qN * (1 * y)) (idv_lin h (idv_self (L : Int)) (-Qc qN) x) (by rw [hL]; lib_int)),
      dB_t hL0 (idv_eq (E := 1 * y - 1 * x) (idv_mul_l (-1) h) (by lib_int))]; rfl

end

section
variable {qN : Nat}

theorem desc_gen {a b ℓ x y m U V : Int} (hab : f2q (Qc qN) a b = ℓ) (hℓ : ℓ ≠ 0)
    (h1 : (BX (Qc qN) a b x y).1 = ℓ * U) (h2 : (BX (Qc qN) a b x y).2 = ℓ * V) (hf : f1q (Qc qN) x y = ℓ * m) :
    f2q (Qc qN) U V = m := by
  have e : f2q (Qc qN) (BX (Qc qN) a b x y).1 (BX (Qc qN) a b x y).2 = ℓ * f1q (Qc qN) x y := by
    unfold BX; dsimp only; rw [← hab]; unfold f1q f2q; lib_int
  rw [h1, h2, f2q_s, hf] at e
  exact cancel_int hℓ (cancel_int hℓ (by rw [show ℓ * (ℓ * f2q (Qc qN) U V) = ℓ * ℓ * f2q (Qc qN) U V by lib_int, e]))

theorem desc_gen2 {a b ℓ u v m U V : Int} (hab : f2q (Qc qN) a b = ℓ) (hℓ : ℓ ≠ 0)
    (h1 : (AX (Qc qN) a b u v).1 = ℓ * U) (h2 : (AX (Qc qN) a b u v).2 = ℓ * V) (hf : f2q (Qc qN) u v = ℓ * m) :
    f1q (Qc qN) U V = m := by
  have e : f1q (Qc qN) (AX (Qc qN) a b u v).1 (AX (Qc qN) a b u v).2 = ℓ * f2q (Qc qN) u v := by
    unfold AX; dsimp only; rw [← hab]; unfold f1q f2q; lib_int
  rw [h1, h2, f1q_s, hf] at e
  exact cancel_int hℓ (cancel_int hℓ (by rw [show ℓ * (ℓ * f1q (Qc qN) U V) = ℓ * ℓ * f1q (Qc qN) U V by lib_int, e]))

theorem desc_m {L : Nat} (hL : (L : Int) = 2 * Qc qN - 1) (hLP : LibPrimePow.Prime L) {x y m : Int}
    (h : f1q (Qc qN) x y = (L : Int) * m) : ∃ u v : Int, f2q (Qc qN) u v = m := by
  have hF : IDv (L : Int) (f1q (Qc qN) x y) := ⟨m, h⟩
  have hs : IDv (L : Int) ((x + Qc qN * y) * (x + Qc qN * y)) :=
    idv_eq (idv_lin hF (idv_self (L : Int)) 1 (x * y)) (by unfold f1q; rw [hL]; lib_int)
  obtain ⟨e, he⟩ := (euclid_int hLP.2 hs).elim id id
  have he' : x + Qc qN * y = (L : Int) * e := he
  refine ⟨e, y - e, desc_gen (a := 1) (b := -1) (by unfold f2q; rw [hL]; lib_int)
    (natCast_ne (Nat.lt_trans Nat.zero_lt_one hLP.1)) (by unfold BX; dsimp only; rw [← he']; lib_int)
    (by unfold BX; dsimp only
        rw [show -1 * x + Qc qN * (1 * y) + -1 * y = -(x + Qc qN * y) + (2 * Qc qN - 1) * y by lib_int, he', ← hL]; lib_int) h⟩

theorem desc_p {L : Nat} (hL : (L : Int) = 2 * Qc qN + 1) (hLP : LibPrimePow.Prime L) {x y m : Int}
    (h : f1q (Qc qN) x y = (L : Int) * m) : ∃ u v : Int, f2q (Qc qN) u v = m := by
  have hF : IDv (L : Int) (f1q (Qc qN) x y) := ⟨m, h⟩
  have hs : IDv (L : Int) ((x - Qc qN * y) * (x - Qc qN * y)) :=
    idv_eq (idv_lin hF (idv_self (L : Int)) 1 (-(x * y))) (by unfold f1q; rw [hL]; lib_int)
  obtain ⟨e, he⟩ := (euclid_int hLP.2 hs).elim id id
  have he' : x - Qc qN * y = (L : Int) * e := he
  refine ⟨e, e + y, desc_gen (a := 1) (b := 1) (by unfold f2q; rw [hL]; lib_int)
    (natCast_ne (Nat.lt_trans Nat.zero_lt_one hLP.1)) (by unfold BX; dsimp only; rw [← he']; lib_int)
    (by unfold BX; dsimp only
        rw [show 1 * x + Qc qN * (1 * y) + 1 * y = (x - Qc qN * y) + (2 * Qc qN + 1) * y by lib_int, he', ← hL]; lib_int) h⟩

theorem desc_q1 (hQ : LibPrimePow.Prime (qN + 1)) {a b m : Int} (h : f1q (Qc qN) a b = Qc qN * m) :
    ∃ u v : Int, f2q (Qc qN) u v = m := by
  have hQ0 : Qc qN ≠ 0 := natCast_ne (Nat.succ_pos qN)
  have hF : IDv (Qc qN) (f1q (Qc qN) a b) := ⟨m, h⟩
  have hd : IDv (Qc qN) (a * (a + b)) :=
    idv_eq (idv_lin hF (idv_self (Qc qN)) 1 (-(Qc qN * (b * b)))) (by unfold f1q; lib_int)
  cases euclid_int hQ.2 hd with
  | inl ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨c, b, cancel_int hQ0 (by rw [← h, show a = Qc qN * c from hc]; unfold f1q f2q; lib_int)⟩
  | inr ha =>
    obtain ⟨c, hc⟩ := ha
    have hab : a = Qc qN * c - b := by rw [← show a + b = Qc qN * c from hc]; lib_int
    exact ⟨c, -b, cancel_int hQ0 (by rw [← h, hab]; unfold f1q f2q; lib_int)⟩

theorem desc_q2 (hQ : LibPrimePow.Prime (qN + 1)) {a b m : Int} (h : f2q (Qc qN) a b = Qc qN * m) :
    ∃ u v : Int, f1q (Qc qN) u v = m := by
  have hQ0 : Qc qN ≠ 0 := natCast_ne (Nat.succ_pos qN)
  have hF : IDv (Qc qN) (f2q (Qc qN) a b) := ⟨m, h⟩
  have hd : IDv (Qc qN) (a * b) :=
    idv_eq (idv_lin hF (idv_self (Qc qN)) 1 (-(a * a + b * b))) (by unfold f2q; lib_int)
  cases euclid_int hQ.2 hd with
  | inl ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨b, c, cancel_int hQ0 (by rw [← h, show a = Qc qN * c from hc]; unfold f1q f2q; lib_int)⟩
  | inr hb =>
    obtain ⟨c, hc⟩ := hb
    exact ⟨a, c, cancel_int hQ0 (by rw [← h, show b = Qc qN * c from hc]; unfold f1q f2q; lib_int)⟩

end

end LibRamSym

#print axioms LibRamSym.ram_m
#print axioms LibRamSym.ram_p
#print axioms LibRamSym.desc_gen
#print axioms LibRamSym.desc_gen2
#print axioms LibRamSym.desc_m
#print axioms LibRamSym.desc_p
#print axioms LibRamSym.desc_q1
#print axioms LibRamSym.desc_q2

#print axioms LibRamSym.L_ndvd_q
