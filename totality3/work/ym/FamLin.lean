/-
  ym/FamLin — T45C-g5 step 9 (one plaquette → finite families, route (1) bilinearity): finite linear combinations
  of observables and the bilinear expansion of the truncated Wilson integral Z_N of stmt/clay/WilsonG.
  For a family A = [(c_i, F_i)] write lin A = Σ c_i F_i.  Then
      Z_N(lin A) = Σ_i c_i Z_N(F_i),
      Z_N(lin A · lin B) = Σ_i Σ_j c_i d_j Z_N(F_i G_j)       (as the family pairF A B),
  so the centred correlation Γ(lin A, lin B) = z (z Z_N(lin A · lin B) − Z_N(lin A) Z_N(lin B)) is the bilinear
  sum of the Γ(F_i, G_j).
    linF, sumZ, appF, mapF, pairF     families, their sums and the pair family
    evP_linF, evP_app, evP_pair        values under evaluation
    zng_lin                            Z_N(lin A) = Σ c_i Z_N(F_i)
    zng_pair                           Z_N(lin A · lin B) = Z_N(lin (pairF A B))
  Lean 4 core only, no axioms.
-/
import ym.ZLin

namespace FamLin

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

/-- lin A = Σ c_i F_i -/
def linF : List (Q × MP) → MP
  | [] => mpMul (mpC zeroQ) (mpC oneQ)
  | u :: t => mpAdd (mpMul (mpC u.1) u.2) (linF t)

/-- the family concatenation -/
def appF : List (Q × MP) → List (Q × MP) → List (Q × MP)
  | [], l => l
  | u :: t, l => u :: appF t l

/-- (c, F) times every member of B -/
def mapF (u : Q × MP) : List (Q × MP) → List (Q × MP)
  | [] => []
  | v :: t => (mulQ u.1 v.1, mpMul u.2 v.2) :: mapF u t

/-- the pair family [(c_i d_j, F_i G_j)] -/
def pairF : List (Q × MP) → List (Q × MP) → List (Q × MP)
  | [], _ => []
  | u :: t, l => appF (mapF u l) (pairF t l)

/-- Σ c_i Z_N(F_i) -/
def sumZ (G : GG) (h : MP → Q) (H : Nat) (β : Q) (N : Nat) : List (Q × MP) → Q
  | [] => zeroQ
  | u :: t => addQ (mulQ u.1 (ZNG G h H β u.2 N)) (sumZ G h H β N t)

/-- Σ c_i evP ρ F_i -/
def sumE (ρ : Nat → Q) : List (Q × MP) → Q
  | [] => zeroQ
  | u :: t => addQ (mulQ u.1 (evP ρ u.2)) (sumE ρ t)

theorem evP_linF (ρ : Nat → Q) : ∀ A, evP ρ (linF A) = sumE ρ A
  | [] => by
    show evP ρ (mpMul (mpC zeroQ) (mpC oneQ)) = zeroQ
    rw [evP_mul, evP_C, evP_C]
    show ratR.mul ratR.zero ratR.one = ratR.zero
    lib_ring
  | u :: t => by
    show evP ρ (mpAdd (mpMul (mpC u.1) u.2) (linF t)) = addQ (mulQ u.1 (evP ρ u.2)) (sumE ρ t)
    rw [evP_add, evP_mul, evP_C, evP_linF ρ t]

theorem sumE_app (ρ : Nat → Q) (B : List (Q × MP)) : ∀ A, sumE ρ (appF A B) = addQ (sumE ρ A) (sumE ρ B)
  | [] => by
    show sumE ρ B = ratR.add ratR.zero (sumE ρ B)
    generalize sumE ρ B = w; lib_ring
  | u :: t => by
    show addQ (mulQ u.1 (evP ρ u.2)) (sumE ρ (appF t B)) = addQ (addQ (mulQ u.1 (evP ρ u.2)) (sumE ρ t)) (sumE ρ B)
    rw [sumE_app ρ B t]
    show ratR.add (ratR.mul u.1 (evP ρ u.2)) (ratR.add (sumE ρ t) (sumE ρ B)) =
      ratR.add (ratR.add (ratR.mul u.1 (evP ρ u.2)) (sumE ρ t)) (sumE ρ B)
    generalize sumE ρ t = a; generalize sumE ρ B = b; generalize ratR.mul u.1 (evP ρ u.2) = c
    lib_ring

theorem sumE_map (ρ : Nat → Q) (u : Q × MP) : ∀ B, sumE ρ (mapF u B) = mulQ (mulQ u.1 (evP ρ u.2)) (sumE ρ B)
  | [] => by
    show zeroQ = ratR.mul (ratR.mul u.1 (evP ρ u.2)) ratR.zero
    generalize ratR.mul u.1 (evP ρ u.2) = w; show ratR.zero = _; lib_ring
  | v :: t => by
    show addQ (mulQ (mulQ u.1 v.1) (evP ρ (mpMul u.2 v.2))) (sumE ρ (mapF u t)) =
      mulQ (mulQ u.1 (evP ρ u.2)) (addQ (mulQ v.1 (evP ρ v.2)) (sumE ρ t))
    rw [evP_mul, sumE_map ρ u t]
    show ratR.add (ratR.mul (ratR.mul u.1 v.1) (ratR.mul (evP ρ u.2) (evP ρ v.2)))
        (ratR.mul (ratR.mul u.1 (evP ρ u.2)) (sumE ρ t)) =
      ratR.mul (ratR.mul u.1 (evP ρ u.2)) (ratR.add (ratR.mul v.1 (evP ρ v.2)) (sumE ρ t))
    generalize evP ρ u.2 = a; generalize evP ρ v.2 = b; generalize sumE ρ t = s
    generalize u.1 = x; generalize v.1 = y
    lib_ring

theorem sumE_pair (ρ : Nat → Q) (B : List (Q × MP)) : ∀ A, sumE ρ (pairF A B) = mulQ (sumE ρ A) (sumE ρ B)
  | [] => by
    show zeroQ = ratR.mul ratR.zero (sumE ρ B)
    generalize sumE ρ B = w; show ratR.zero = _; lib_ring
  | u :: t => by
    show sumE ρ (appF (mapF u B) (pairF t B)) = mulQ (addQ (mulQ u.1 (evP ρ u.2)) (sumE ρ t)) (sumE ρ B)
    rw [sumE_app, sumE_map, sumE_pair ρ B t]
    show ratR.add (ratR.mul (ratR.mul u.1 (evP ρ u.2)) (sumE ρ B)) (ratR.mul (sumE ρ t) (sumE ρ B)) =
      ratR.mul (ratR.add (ratR.mul u.1 (evP ρ u.2)) (sumE ρ t)) (sumE ρ B)
    generalize ratR.mul u.1 (evP ρ u.2) = a; generalize sumE ρ t = s; generalize sumE ρ B = b
    lib_ring

/-- lin A · lin B and lin (pairF A B) have the same values -/
theorem peq_pair (A B : List (Q × MP)) : PEq (mpMul (linF A) (linF B)) (linF (pairF A B)) := fun ρ => by
  rw [evP_mul, evP_linF, evP_linF, evP_linF, sumE_pair]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem zng_lin (H : Nat) (β : Q) (N : Nat) : ∀ A, ZNG G h H β (linF A) N = sumZ G h H β N A
  | [] => by
    show ZNG G h H β (mpMul (mpC zeroQ) (mpC oneQ)) N = zeroQ
    rw [ZLin.zng_smul G h hh]
    show ratR.mul ratR.zero (ZNG G h H β (mpC oneQ) N) = ratR.zero
    generalize ZNG G h H β (mpC oneQ) N = w; lib_ring
  | u :: t => by
    show ZNG G h H β (mpAdd (mpMul (mpC u.1) u.2) (linF t)) N = addQ (mulQ u.1 (ZNG G h H β u.2 N)) (sumZ G h H β N t)
    rw [ZLin.zng_add G h hh, ZLin.zng_smul G h hh, zng_lin H β N t]
    all_goals rfl

include hh in
/-- **the bilinear expansion** Z_N(lin A · lin B) = Σ_i Σ_j c_i d_j Z_N(F_i G_j) -/
theorem zng_pair (H : Nat) (β : Q) (N : Nat) (A B : List (Q × MP)) :
    ZNG G h H β (mpMul (linF A) (linF B)) N = sumZ G h H β N (pairF A B) := by
  rw [PlaqShift.zng_peq G h hh H β _ _ (peq_pair A B) N]
  exact zng_lin G h hh H β N (pairF A B)

end

end FamLin

#print axioms FamLin.evP_linF
#print axioms FamLin.sumE_app
#print axioms FamLin.sumE_map
#print axioms FamLin.sumE_pair
#print axioms FamLin.peq_pair
#print axioms FamLin.zng_lin
#print axioms FamLin.zng_pair
