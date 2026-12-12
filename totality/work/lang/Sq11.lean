/-
  lang/Sq11 — T51 / G4 (b1) at all n, step (d1) of the split/inert dichotomy for ℤ[θ], θ = (1 + √−11)/2:
  **−11 is a square modulo every prime q ≡ 1, 3, 4, 5, 9 (mod 11)**, from quadratic reciprocity (GaussQR.qr_gauss at
  p = 11, where p* = −11) and the converse of Euler's criterion (QuadDiagonal.sq_root):
    prime11      the divisors of 11 are 1 and 11
    chi11_res    χ₁₁(q) = 1 for q ≡ 1, 3, 4, 5, 9 (mod 11)
    pstar11      p* = −11 in 𝔽_q, and it is nonzero
    neg11_sq     ∃ c ∈ 𝔽_q, c² = p* (= −11)
  Lean 4 core only, proofs by hand, concrete residues by rfl, no axioms.
-/
import lang.GaussQR
import lang.QuadDiagonal
import lang.IntCast

namespace Sq11

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QChar
open LibRing (castZ castN)

theorem prime11 : ∀ d, Dv d (2 * 4 + 1 + 1 + 1) → d = 1 ∨ d = 2 * 4 + 1 + 1 + 1
  | 0, ⟨q, e⟩ => absurd (e.trans (Nat.mul_zero q)) (fun e' => Nat.noConfusion e')
  | 1, _ => Or.inl rfl
  | 2, h => absurd ((rfl : (1 : Nat) = md 1 11).trans (dv_md_zero 1 11 h)) (fun e => Nat.noConfusion e)
  | 3, h => absurd ((rfl : (2 : Nat) = md 2 11).trans (dv_md_zero 2 11 h)) (fun e => Nat.noConfusion e)
  | 4, h => absurd ((rfl : (3 : Nat) = md 3 11).trans (dv_md_zero 3 11 h)) (fun e => Nat.noConfusion e)
  | 5, h => absurd ((rfl : (1 : Nat) = md 4 11).trans (dv_md_zero 4 11 h)) (fun e => Nat.noConfusion e)
  | 6, h => absurd ((rfl : (5 : Nat) = md 5 11).trans (dv_md_zero 5 11 h)) (fun e => Nat.noConfusion e)
  | 7, h => absurd ((rfl : (4 : Nat) = md 6 11).trans (dv_md_zero 6 11 h)) (fun e => Nat.noConfusion e)
  | 8, h => absurd ((rfl : (3 : Nat) = md 7 11).trans (dv_md_zero 7 11 h)) (fun e => Nat.noConfusion e)
  | 9, h => absurd ((rfl : (2 : Nat) = md 8 11).trans (dv_md_zero 8 11 h)) (fun e => Nat.noConfusion e)
  | 10, h => absurd ((rfl : (1 : Nat) = md 9 11).trans (dv_md_zero 9 11 h)) (fun e => Nat.noConfusion e)
  | 11, _ => Or.inr rfl
  | d + 12, h => by
    exfalso
    obtain ⟨k, hk⟩ := dv_le (d + 12) 10 h
    have a : 12 ≤ d + 12 + k := Nat.le_trans (Nat.le_add_left 12 d) (Nat.le_add_right (d + 12) k)
    rw [hk] at a
    exact Nat.not_succ_le_self 11 a

/-- The residues mod 11 with χ₁₁ = 1. -/
def Res (q : Nat) : Prop := md 10 q = 1 ∨ md 10 q = 3 ∨ md 10 q = 4 ∨ md 10 q = 5 ∨ md 10 q = 9

theorem mk_md (n : Nat) : mk 10 n = mk 10 (md 10 n) := Subtype.ext (md_idem 10 n).symm

theorem nsm_q (q : Nat) : nsm (ring (2 * 4 + 1 + 1)) q (ring (2 * 4 + 1 + 1)).one = mk 10 q :=
  Subtype.ext (nsm_one_val 10 q)

theorem chi11_res (q : Nat) (h : Res q) : chi 4 (nsm (ring (2 * 4 + 1 + 1)) q (ring (2 * 4 + 1 + 1)).one) = 1 := by
  rw [nsm_q, mk_md]
  rcases h with e | e | e | e | e <;> rw [e] <;> exact rfl

theorem nsm_ne (q : Nat) (h : Res q) :
    nsm (ring (2 * 4 + 1 + 1)) q (ring (2 * 4 + 1 + 1)).one ≠ (ring (2 * 4 + 1 + 1)).zero := by
  intro e
  have hv : md 10 q = 0 := (nsm_one_val 10 q).symm.trans (congrArg Subtype.val e)
  rcases h with e' | e' | e' | e' | e' <;> rw [e'] at hv <;> exact Nat.noConfusion hv

theorem mk_v (m a : Nat) : (mk m a).val = md m a := rfl

theorem zero_v (m : Nat) : (ring m).zero.val = 0 := rfl

theorem neg1_eq : (ring (2 * 4 + 1 + 1)).neg (ring (2 * 4 + 1 + 1)).one = mk 10 10 := Subtype.ext rfl

set_option maxRecDepth 100000 in
theorem chi11_neg1 : chi 4 ((ring (2 * 4 + 1 + 1)).neg (ring (2 * 4 + 1 + 1)).one) = -1 := by
  rw [neg1_eq]
  exact rfl

theorem pstar11 (r : Nat) : GaussQR.P 4 r = (ring (2 * r + 1 + 1)).neg (mk (2 * r + 1 + 1) 11) := by
  show castZ (ring (2 * r + 1 + 1)) (chi 4 ((ring (2 * 4 + 1 + 1)).neg (ring (2 * 4 + 1 + 1)).one) * Int.ofNat (2 * 4 + 1 + 1 + 1)) = _
  rw [chi11_neg1]
  have e : (-1 : Int) * Int.ofNat (2 * 4 + 1 + 1 + 1) = -Int.ofNat 11 := rfl
  rw [e, IntCast.castZ_neg_nat, IntCast.castN_mk]

theorem pstar11_ne (r : Nat) (_hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1) (h : Res (2 * r + 1 + 1 + 1)) :
    GaussQR.P 4 r ≠ (ring (2 * r + 1 + 1)).zero := by
  intro e
  rw [pstar11] at e
  have e2 : mk (2 * r + 1 + 1) 11 = (ring (2 * r + 1 + 1)).zero := by
    rw [← neg_neg' (ring (2 * r + 1 + 1)) (mk (2 * r + 1 + 1) 11), e]
    exact (neg_unique (ring (2 * r + 1 + 1)) _ _ ((ring (2 * r + 1 + 1)).zero_add (ring (2 * r + 1 + 1)).zero)).symm
  have hv := congrArg Subtype.val e2
  rw [mk_v, zero_v] at hv
  have hd : Dv (2 * r + 1 + 1 + 1) 11 := md_zero_dv (2 * r + 1 + 1) 11 hv
  rcases prime11 (2 * r + 1 + 1 + 1) hd with e1 | e11
  · exact Nat.noConfusion (Nat.succ.inj e1)
  · rw [e11] at h
    rcases h with e' | e' | e' | e' | e' <;> exact Nat.noConfusion ((rfl : (0 : Nat) = md 10 11).trans e')

theorem neg11_sq (r : Nat) (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1) (h : Res (2 * r + 1 + 1 + 1)) :
    ∃ c, (ring (2 * r + 1 + 1)).mul c c = (ring (2 * r + 1 + 1)).neg (mk (2 * r + 1 + 1) 11) := by
  have hP := pstar11_ne r hq h
  have hqr := GaussQR.qr_gauss 4 r prime11 hq (nsm_ne _ h) hP
  rw [chi11_res _ h] at hqr
  have hpw : pw (ring (2 * r + 1 + 1)) (GaussQR.P 4 r) (r + 1) = (ring (2 * r + 1 + 1)).one := by
    unfold chi at hqr
    rw [ite_neg' _ _ hP] at hqr
    by_cases hc : pw (ring (2 * r + 1 + 1)) (GaussQR.P 4 r) (r + 1) = (ring (2 * r + 1 + 1)).one
    · exact hc
    · rw [ite_neg' _ _ hc] at hqr
      exact absurd hqr (fun e => Int.noConfusion e)
  obtain ⟨c, hc⟩ := QuadDiagonal.sq_root r hq (GaussQR.P 4 r) hP hpw
  exact ⟨c, hc.trans (pstar11 r)⟩

end Sq11

#print axioms Sq11.prime11
#print axioms Sq11.mk_md
#print axioms Sq11.nsm_q
#print axioms Sq11.chi11_res
#print axioms Sq11.nsm_ne
#print axioms Sq11.mk_v
#print axioms Sq11.zero_v
#print axioms Sq11.neg1_eq
#print axioms Sq11.chi11_neg1
#print axioms Sq11.pstar11
#print axioms Sq11.pstar11_ne
#print axioms Sq11.neg11_sq
