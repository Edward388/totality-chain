/-
  lib/acc/AccYCoefP.lean — T46 shared library, P vs NP cell 5' (round 260, route (ii) for a general prime p: Smolensky
  counting modulo p): coefficient lists of ±1-multilinear polynomials modulo P = m + 1, the P-analogue of AccYCoef.
  clP m k d p lists the residues rp m of the coefficients of the monomials of degree < d; it has length nm k d
  (len_clP), lies in allVp (m+1) (nm k d) (clP_mem), and the reader AccYCoef.mkR rebuilds from it a polynomial
  coefficientwise congruent to p modulo P when DegZ k d p (mkR_clP), hence with the same values modulo P (ev_congPm).
    CongPm, ev_congPm, clP, len_clP, mkR_clP, mem_clP, clP_mem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccResidP
import lib.acc.AccAllVp
import lib.acc.AccYCoef

namespace LibAccYCoefP
open LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccYCoef LibAccFpDeg LibAccResidP LibAccAllVp

def CongPm (m : Nat) : (k : Nat) → YP k → YP k → Prop
  | 0, a, b => CongM ((m + 1 : Nat) : Int) a b
  | k + 1, p, q => CongPm m k p.1 q.1 ∧ CongPm m k p.2 q.2

theorem ev_congPm (m : Nat) : ∀ (k : Nat) (p q : YP k) (x : List Bool), CongPm m k p q →
    CongM ((m + 1 : Nat) : Int) (evL k p x) (evL k q x)
  | 0, _, _, _, h => h
  | k + 1, _, _, [], h => cm_add (ev_congPm m k _ _ [] h.1) (ev_congPm m k _ _ [] h.2)
  | k + 1, _, _, b :: x, h => cm_add (ev_congPm m k _ _ x h.1) (cm_mul (cm_refl _ (yv b)) (ev_congPm m k _ _ x h.2))

/-- residues modulo m + 1 of the coefficients of the monomials of degree < d. -/
def clP (m : Nat) : (k : Nat) → Nat → YP k → List Nat
  | 0, 0, _ => []
  | 0, _ + 1, c => [rp m c]
  | k + 1, d, p => clP m k d p.1 ++ clP m k (d - 1) p.2

theorem len_clP (m : Nat) : ∀ (k d : Nat) (p : YP k), (clP m k d p).length = nm k d
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | k + 1, d, p => by
    show (clP m k d p.1 ++ clP m k (d - 1) p.2).length = nm k d + nm k (d - 1)
    rw [lenN, len_clP m k d p.1, len_clP m k (d - 1) p.2]

/-- **Reading back a coefficient list modulo m + 1.** -/
theorem mkR_clP (m : Nat) : ∀ (k d : Nat) (p : YP k) (rest : List Nat), DegZ k d p →
    (mkR k d (clP m k d p ++ rest)).2 = rest ∧ CongPm m k (mkR k d (clP m k d p ++ rest)).1 p
  | 0, 0, p, rest, h => by
    refine ⟨rfl, ?_⟩
    show CongM _ 0 p
    have hp : p = (0 : Int) := h
    rw [hp]; exact cm_refl _ 0
  | 0, _ + 1, p, rest, _ => ⟨rfl, cm_symm (rp_dv m p)⟩
  | k + 1, d, p, rest, h => by
    have hu := degZ_unpair k p d h
    show (mkR k (d - 1) (mkR k d ((clP m k d p.1 ++ clP m k (d - 1) p.2) ++ rest)).2).2 = rest ∧
      (CongPm m k (mkR k d ((clP m k d p.1 ++ clP m k (d - 1) p.2) ++ rest)).1 p.1 ∧
       CongPm m k (mkR k (d - 1) (mkR k d ((clP m k d p.1 ++ clP m k (d - 1) p.2) ++ rest)).2).1 p.2)
    rw [appN_assoc]
    have h1 := mkR_clP m k d p.1 (clP m k (d - 1) p.2 ++ rest) hu.1
    rw [h1.1]
    have h2 := mkR_clP m k (d - 1) p.2 rest hu.2
    exact ⟨h2.1, h1.2, h2.2⟩

theorem mem_clP (m : Nat) : ∀ (k d : Nat) (p : YP k) (a : Nat), a ∈ clP m k d p → a < m + 1
  | 0, 0, _, _, h => nomatch h
  | 0, _ + 1, p, _, List.Mem.head _ => rp_lt m p
  | k + 1, d, p, a, h => match memN_or _ _ a h with
    | Or.inl h1 => mem_clP m k d p.1 a h1
    | Or.inr h2 => mem_clP m k (d - 1) p.2 a h2

/-- **Coefficient lists are residue vectors of the right length.** -/
theorem clP_mem (m k d : Nat) (p : YP k) : clP m k d p ∈ allVp (m + 1) (nm k d) := by
  have h := allVp_mem (m + 1) (clP m k d p) (mem_clP m k d p)
  rw [len_clP] at h
  exact h

end LibAccYCoefP

#print axioms LibAccYCoefP.ev_congPm
#print axioms LibAccYCoefP.len_clP
#print axioms LibAccYCoefP.mkR_clP
#print axioms LibAccYCoefP.mem_clP
#print axioms LibAccYCoefP.clP_mem
