/-
  lang/TowerPow — T43, cycle 174: y² = x³ − x over every level 𝔽_{p^(2^L)} of the tower: a = 2 Re π^N, |level| = p^N.

    Good            characteristic p, ker(ℤ → F) = pℤ, |F| = p^(N+1), i ∈ F
    pickNR, tower2  the tower 𝔽_p ⊂ 𝔽_{p²} ⊂ 𝔽_{p⁴} ⊂ …, each level F[√y] at a searched non-residue y
    good_quad       Good passes to F[√y]                       (FinPow2, TowerTrace.iE for i)
    good_tower      every level is Good
    tower_pow       at every level: −Σ χ(z³ − z) = 2 Re π^(N+1), |level| = p^(N+1)   (FinPow2.fin_pow')
  The Frobenius trace of the CM curve over 𝔽_{p^(2^L)} is α^(2^L) + β^(2^L) with α + β = a_p, αβ = p, for every L.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.FinPow2
import lang.TowerTrace

namespace TowerPow

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor FieldTower
open LibRing (castZ castN)

def Good {R : Type} [DecidableEq R] (P : Nat) (F : FinField.FF R) : Prop :=
  nsm F.K P F.K.one = F.K.zero ∧ (∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat P * w) ∧
  (∃ N, Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat P) (N + 1)) ∧ (∃ i, F.K.mul i i = F.K.neg F.K.one)

/-- a non-residue with its properties (no choice principle: search in the element list). -/
def pickNR {R : Type} [DecidableEq R] (F : FinField.FF R) : {y : R // y ≠ F.K.zero ∧ Frobenius.pw F.K y F.h ≠ F.K.one} :=
  match hf : findNR F F.els with
  | some y => ⟨y, findNR_spec F F.els y hf⟩
  | none => False.elim (by
      match F.nonres with
      | ⟨x, hx0, hx1⟩ =>
        match findNR_some F F.els x (FinList.mem_els F x) hx0 hx1 with
        | ⟨y, hy⟩ => rw [hf] at hy; exact nomatch hy)

/-- the tower, each level the quadratic extension at the picked non-residue. -/
def tower2 (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∀ L, Level m L
  | 0 => ⟨FinField.ffp m hpr, m, rfl⟩
  | L + 1 =>
    ⟨@QuadExt.quadExt _ (instDec m L) (tower2 m hpr L).F (@pickNR _ (instDec m L) (tower2 m hpr L).F).1 (tower2 m hpr L).j
      (tower2 m hpr L).hj (@pickNR _ (instDec m L) (tower2 m hpr L).F).2.1 (@pickNR _ (instDec m L) (tower2 m hpr L).F).2.2,
      2 * (tower2 m hpr L).j * (tower2 m hpr L).j + 6 * (tower2 m hpr L).j + 3, rfl⟩

theorem good_quad {R : Type} [DecidableEq R] (P : Nat) (F : FinField.FF R) (y : R) (j : Nat) (hj : F.h = j + 1)
    (hy0 : y ≠ F.K.zero) (hy1 : Frobenius.pw F.K y F.h ≠ F.K.one) (hG : Good P F) :
    Good P (QuadExt.quadExt F y j hj hy0 hy1) := by
  match hG with
  | ⟨hc, hz, ⟨N, hN⟩, _⟩ =>
    exact ⟨FinPow2.quad_char F y j hj hy0 hy1 P hc, FinPow2.quad_cast F y j hj hy0 hy1 P hz,
      ⟨N + 1 + N, by rw [FinPow2.quad_size F y j hj hy0 hy1 _ (N + 1) hN]; rfl⟩,
      ⟨TowerTrace.iE F y, TowerTrace.iE_sq F y hy0 hy1⟩⟩

theorem good_tower (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1 + 1 + 1)) :
    ∀ L, @Good _ (instDec (2 * k + 1) L) (2 * (2 * k + 1) + 1 + 1 + 1) (tower2 (2 * k + 1) hpr L).F
  | 0 => ⟨ZMod.char_p _, fun z h => HasseDavenport.castZ_zero_dvd _ z h, ⟨0, by
      show Int.ofNat (2 * ((2 * k + 1) + 1) + 1) = 1 * Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)
      rw [show 2 * ((2 * k + 1) + 1) + 1 = (2 * (2 * k + 1) + 1 + 1 + 1) by lib_nat]
      exact (show (1 : Int) * Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) by lib_int).symm⟩, GaussAp.exists_i k hpr⟩
  | L + 1 => @good_quad _ (instDec (2 * k + 1) L) (2 * (2 * k + 1) + 1 + 1 + 1) (tower2 (2 * k + 1) hpr L).F (@pickNR _ (instDec (2 * k + 1) L) (tower2 (2 * k + 1) hpr L).F).1 (tower2 (2 * k + 1) hpr L).j (tower2 (2 * k + 1) hpr L).hj
      (@pickNR _ (instDec (2 * k + 1) L) (tower2 (2 * k + 1) hpr L).F).2.1 (@pickNR _ (instDec (2 * k + 1) L) (tower2 (2 * k + 1) hpr L).F).2.2 (good_tower k hpr L)

/-- **Every level of the tower: a = 2 Re π^(N+1), |level| = p^(N+1).** -/
theorem tower_pow (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1 + 1 + 1)) (L : Nat) :
    ∃ N : Nat, Int.ofNat (2 * (tower2 (2 * k + 1) hpr L).F.h + 1) = ipow (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) (N + 1) ∧
      ∃ a b : Int, a * a + b * b = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) ∧ Primary ⟨a, b⟩ ∧ -(sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) = 2 * a ∧
        -(sumK LibInt.intR (fun x => @FinField.chi _ (instDec (2 * k + 1) L) (tower2 (2 * k + 1) hpr L).F (@FinSign.f _ (instDec (2 * k + 1) L) (tower2 (2 * k + 1) hpr L).F x)) (tower2 (2 * k + 1) hpr L).F.els) = 2 * (gpow ⟨a, b⟩ (N + 1)).re := by
  match good_tower k hpr L with
  | ⟨hc, hz, ⟨N, hN⟩, ⟨i, hi⟩⟩ =>
    exact ⟨N, hN, @FinPow2.fin_pow' _ (instDec (2 * k + 1) L) k hpr (tower2 (2 * k + 1) hpr L).F hc hz N hN (TowerTrace.keyT (2 * k + 1) L)
      (TowerTrace.keyT_inj (2 * k + 1) L) i hi⟩

end TowerPow

#print axioms TowerPow.Good
#print axioms TowerPow.pickNR
#print axioms TowerPow.tower2
#print axioms TowerPow.good_quad
#print axioms TowerPow.good_tower
#print axioms TowerPow.tower_pow
