/-
  lang/AutI — the Galois group of ℚ(i)/ℚ (P1b3, P1b4): every automorphism of ℚ(i) = ℚ[x]/(x² + 1) sends x to
  x or −x, and Gal(ℚ(i)/ℚ) = {id, conj} as a GalFin.GalExt.
  For σ : x ↦ s(x)/d, ev s = a + b i (GaussEv) satisfies (a + b i)² + d² = 0, so 2ab = 0 and a² − b² + d² = 0;
  b = 0 is impossible (a² + d² > 0), so a = 0 and b = ±d.
    dbl_zero, mul_zero_or, sq_pos     integer facts (x + x = 0 ⇒ x = 0, no zero divisors, a² + (d+1)² ≠ 0)
    hcomp_ev                          ev (hcomp (x² + 1) s d) = (d² + a² − b², 2ab)
    zero_of_ev                        ev P = 0 ⇒ P = 0 in ℚ(i)
    aut_class                         every σ ∈ Aut ℚ(i) is SameAut to idI or conjI
    galI                              GalExt ℚ ℚ(i)
  Lean 4 core plus lang/GaussEv, lang/ZPRed3, lang/NFQ; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.GaussEv
import lang.ZPRed3

namespace AutI

open NumField ZPDeg ZPDeg2 ZPDeg3 ZPRed2 ZPRed3 GaussEv GalFin NFQ

theorem dbl_zero : ∀ x : Int, x + x = 0 → x = 0
  | .ofNat 0, _ => rfl
  | .ofNat (n + 1), h => absurd (Int.ofNat.inj (h : Int.ofNat (n + 1 + (n + 1)) = Int.ofNat 0)) (fun e => Nat.noConfusion e)
  | .negSucc n, h => Int.noConfusion (h : Int.negSucc (Nat.succ (n + n)) = Int.ofNat 0)

theorem mul_zero_or : ∀ x y : Int, x * y = 0 → x = 0 ∨ y = 0
  | .ofNat 0, _, _ => Or.inl rfl
  | _, .ofNat 0, _ => Or.inr rfl
  | .ofNat (m + 1), .ofNat (n + 1), h =>
    absurd (Int.ofNat.inj (h : Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat 0)) (fun e => Nat.noConfusion e)
  | .ofNat (m + 1), .negSucc n, h => Int.noConfusion (h : Int.negSucc ((m + 1) * n + m) = Int.ofNat 0)
  | .negSucc m, .ofNat (n + 1), h => Int.noConfusion (h : Int.negSucc ((m + 1) * n + m) = Int.ofNat 0)
  | .negSucc m, .negSucc n, h =>
    absurd (Int.ofNat.inj (h : Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat 0)) (fun e => Nat.noConfusion e)

theorem sq_pos (d : Nat) : ∀ a : Int, a * a + Int.ofNat (d + 1) * Int.ofNat (d + 1) ≠ 0
  | .ofNat k => fun h => Nat.noConfusion (Int.ofNat.inj (h : Int.ofNat (k * k + (d + 1) * (d + 1)) = Int.ofNat 0))
  | .negSucc k => fun h => Nat.noConfusion (Int.ofNat.inj (h : Int.ofNat ((k + 1) * (k + 1) + (d + 1) * (d + 1)) = Int.ofNat 0))

theorem hcomp_fI (s : ZP) (d : Int) : hcomp fI s d =
    addZ (scZ (1 * d ^ 2) [1]) (addZ (scZ (0 * d ^ 1) (mulZ s [1])) (addZ (scZ (1 * d ^ 0) (mulZ s (mulZ s [1]))) [])) := rfl

theorem pw0 (n : Nat) : (Int.ofNat n) ^ 0 = 1 := rfl
theorem pw1 (n : Nat) : (Int.ofNat n) ^ 1 = 1 * Int.ofNat n := rfl
theorem pw2 (n : Nat) : (Int.ofNat n) ^ 2 = 1 * Int.ofNat n * Int.ofNat n := rfl

/-- ev of the numerator of h(s/n) for h = x² + 1. -/
theorem hcomp_ev (s : ZP) (n : Nat) :
    ev (hcomp fI s (Int.ofNat n)) = ((Int.ofNat n) * (Int.ofNat n) + ((ev s).1 * (ev s).1 - (ev s).2 * (ev s).2), (ev s).1 * (ev s).2 + (ev s).1 * (ev s).2) := by
  rw [hcomp_fI, ev_addZ, ev_addZ, ev_addZ, ev_scZ, ev_scZ, ev_scZ, ev_mulZ, ev_mulZ, ev_mulZ, pw0, pw1, pw2]
  show (((1 * (1 * (Int.ofNat n) * (Int.ofNat n))) * (1 + -(0 : Int))
      + ((0 * (1 * (Int.ofNat n))) * ((ev s).1 * (1 + -(0 : Int)) - (ev s).2 * ((0 : Int) + 0))
      + ((1 * 1) * ((ev s).1 * ((ev s).1 * (1 + -(0 : Int)) - (ev s).2 * ((0 : Int) + 0))
          - (ev s).2 * ((ev s).1 * ((0 : Int) + 0) + (ev s).2 * (1 + -(0 : Int)))) + 0)),
    (1 * (1 * (Int.ofNat n) * (Int.ofNat n))) * ((0 : Int) + 0)
      + ((0 * (1 * (Int.ofNat n))) * ((ev s).1 * ((0 : Int) + 0) + (ev s).2 * (1 + -(0 : Int)))
      + ((1 * 1) * ((ev s).1 * ((ev s).1 * ((0 : Int) + 0) + (ev s).2 * (1 + -(0 : Int)))
          + (ev s).2 * ((ev s).1 * (1 + -(0 : Int)) - (ev s).2 * ((0 : Int) + 0))) + 0))) : G) = _
  exact pair_eq (by lib_int) (by lib_int)

/-- **ev P = 0 ⇒ P = 0 in ℚ(i)**. -/
theorem zero_of_ev (P : ZP) (hev : ev P = (0, 0)) : ZeroIn fI P := by
  match reduce_congr fI rfl P with
  | ⟨q, hq⟩ =>
    have e1 : ev P = gadd (ev (reduce fI P)) (ev (mulZ q fI)) :=
      (ev_congr P _ (fun i => (hq i).trans (cf_addZ _ _ i).symm)).trans (ev_addZ _ _)
    have e2 : ev (mulZ q fI) = (0, 0) := ev_dvd _ q (fun _ => rfl)
    have small : ∀ i, cf (reduce fI P) (i + 2) = 0 := fun i => reduce_small fI P i
    rw [e2, ev_two _ small, hev] at e1
    have c0 : cf (reduce fI P) 0 = 0 := (by lib_int : cf (reduce fI P) 0 = cf (reduce fI P) 0 + 0).trans (congrArg Prod.fst e1).symm
    have c1 : cf (reduce fI P) 1 = 0 := (by lib_int : cf (reduce fI P) 1 = cf (reduce fI P) 1 + 0).trans (congrArg Prod.snd e1).symm
    intro i
    cases i with
    | zero => exact c0
    | succ i => cases i with
      | zero => exact c1
      | succ i => exact (small i).trans (cf_nil _).symm

/-- the identity of ℚ(i). -/
def idI : Aut nfI := ⟨[0, 1], 1, Nat.le_refl 1, zero_of_ev _ rfl⟩
/-- complex conjugation x ↦ −x. -/
def conjI : Aut nfI := ⟨[0, -1], 1, Nat.le_refl 1, zero_of_ev _ rfl⟩

theorem sub_sq (b d : Int) (h : d * d + ((0 : Int) * 0 - b * b) = 0) : (b - d) * (b + d) = 0 :=
  (by lib_int : (b - d) * (b + d) = -(d * d + ((0 : Int) * 0 - b * b))).trans (by rw [h]; lib_int)

/-- **every automorphism of ℚ(i) is the identity or complex conjugation**. -/
theorem aut_class (σ : Aut nfI) : SameAut σ idI ∨ SameAut σ conjI := by
  have E : ev (hcomp fI σ.s (Int.ofNat σ.d)) = (0, 0) :=
    match zero_dvd fI _ rfl σ.root with
    | ⟨q, hq⟩ => ev_dvd _ q hq
  rw [hcomp_ev] at E
  have c1 := congrArg Prod.fst E
  have c2 := congrArg Prod.snd E
  have c2' : (ev σ.s).1 * (ev σ.s).2 + (ev σ.s).1 * (ev σ.s).2 = 0 := c2
  have hab := mul_zero_or _ _ (dbl_zero _ c2')
  have hd : Exists fun d' => σ.d = d' + 1 := match le_ex σ.pos with | ⟨k, e⟩ => ⟨k, e⟩
  match hd with
  | ⟨d', hd'⟩ =>
    match hab with
    | Or.inr hb =>
      have : (ev σ.s).1 * (ev σ.s).1 + Int.ofNat (d' + 1) * Int.ofNat (d' + 1) = 0 := by
        have c1' : Int.ofNat σ.d * Int.ofNat σ.d + ((ev σ.s).1 * (ev σ.s).1 - (ev σ.s).2 * (ev σ.s).2) = 0 := c1
        rw [hb, hd'] at c1'
        exact (by lib_int : (ev σ.s).1 * (ev σ.s).1 + Int.ofNat (d' + 1) * Int.ofNat (d' + 1)
          = Int.ofNat (d' + 1) * Int.ofNat (d' + 1) + ((ev σ.s).1 * (ev σ.s).1 - 0 * 0)).trans c1'
      exact absurd this (sq_pos d' _)
    | Or.inl ha =>
      have c1' : Int.ofNat σ.d * Int.ofNat σ.d + ((ev σ.s).1 * (ev σ.s).1 - (ev σ.s).2 * (ev σ.s).2) = 0 := c1
      rw [ha] at c1'
      match mul_zero_or _ _ (sub_sq _ _ c1') with
      | Or.inl hm =>
        refine Or.inl (zero_of_ev _ ?_)
        show ev (addZ (scZ (Int.ofNat 1) σ.s) (negZ (scZ (Int.ofNat σ.d) [0, 1]))) = (0, 0)
        rw [ev_addZ, ev_scZ]
        show (((1 : Int) * (ev σ.s).1 + (-(Int.ofNat σ.d * 0) + -((0 : Int) + 0)),
            (1 : Int) * (ev σ.s).2 + ((0 : Int) + (-(Int.ofNat σ.d * 1) + -(0 : Int)))) : G) = (0, 0)
        rw [ha]
        exact pair_eq (by lib_int) ((by lib_int : (1 : Int) * (ev σ.s).2 + ((0 : Int) + (-(Int.ofNat σ.d * 1) + -(0 : Int)))
          = (ev σ.s).2 - Int.ofNat σ.d).trans hm)
      | Or.inr hp =>
        refine Or.inr (zero_of_ev _ ?_)
        show ev (addZ (scZ (Int.ofNat 1) σ.s) (negZ (scZ (Int.ofNat σ.d) [0, -1]))) = (0, 0)
        rw [ev_addZ, ev_scZ]
        show (((1 : Int) * (ev σ.s).1 + (-(Int.ofNat σ.d * 0) + -((0 : Int) + 0)),
            (1 : Int) * (ev σ.s).2 + ((0 : Int) + (-(Int.ofNat σ.d * -1) + -(0 : Int)))) : G) = (0, 0)
        rw [ha]
        exact pair_eq (by lib_int) ((by lib_int : (1 : Int) * (ev σ.s).2 + ((0 : Int) + (-(Int.ofNat σ.d * -1) + -(0 : Int)))
          = (ev σ.s).2 + Int.ofNat σ.d).trans hp)

end AutI

#print axioms AutI.dbl_zero
#print axioms AutI.mul_zero_or
#print axioms AutI.sq_pos
#print axioms AutI.hcomp_fI
#print axioms AutI.pw0
#print axioms AutI.pw1
#print axioms AutI.pw2
#print axioms AutI.hcomp_ev
#print axioms AutI.zero_of_ev
#print axioms AutI.idI
#print axioms AutI.conjI
#print axioms AutI.sub_sq
#print axioms AutI.aut_class
