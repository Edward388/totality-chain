/-
  lib/acc/AccSatCostB13.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  thirteenth piece of the counted build (AccSatCostB): term counts and widths of the building blocks of the gate
  polynomials (AccGateI, AccAndRS, AccOrRS), for the hypothesis GOK of AccSatCostB12.
    nT_constI, nT_varI, wd_constI, wd_varI, wd_notI, nT_notI
    nT_powI, wd_powI         nT (powI r d) = nT r ^ d; width ≤ d·W
    nT_esymI, wd_esymI       nT (esymI ys m) ≤ 2^|ys|; width ≤ |ys|
    nT_linN, wd_linN         nT (linN ys a) = 2·|ys|; width ≤ 1
    nT_linI, wd_linI         nT (linI ys a) = |ys|; width ≤ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB12

namespace LibAccSatCostB13
open LibAccGateI LibAccSubstI LibAccSatCostB7 LibAccSatCostB8 LibAccSatCostB9 LibAccAndRS LibAccOrRS LibAccRSCount

theorem nT_constI (c : Int) : nT (constI c) = 1 := rfl
theorem nT_varI (y : Nat) : nT (varI y) = 1 := rfl
theorem wd_constI (W : Nat) (c : Int) : WdLe W (constI c) := ⟨Nat.zero_le W, trivial⟩
theorem wd_varI (W : Nat) (y : Nat) (h : 1 ≤ W) : WdLe W (varI y) := ⟨h, trivial⟩

theorem nT_notI (r : List (Int × List Nat)) : nT (notI r) = nT r + 1 := by
  show nT (constI 1 ++ scI (-1) r) = nT r + 1
  rw [nT_app, nT_scI]; exact Nat.add_comm _ _

theorem wd_notI (W : Nat) (r : List (Int × List Nat)) (h : WdLe W r) : WdLe W (notI r) :=
  wd_app W _ _ (wd_constI W 1) (wd_scI W (-1) r h)

theorem nT_powI (r : List (Int × List Nat)) : ∀ d, nT (powI r d) = nT r ^ d
  | 0 => rfl
  | d + 1 => by show nT (mulI (powI r d) r) = nT r ^ d * nT r; rw [nT_mulI, nT_powI r d]

theorem wd_powI (W : Nat) (r : List (Int × List Nat)) (h : WdLe W r) : ∀ d, WdLe (d * W) (powI r d)
  | 0 => by rw [Nat.zero_mul]; exact wd_constI 0 1
  | d + 1 => by
    show WdLe ((d + 1) * W) (mulI (powI r d) r)
    rw [Nat.succ_mul d W]
    exact wd_mulI _ _ _ _ (wd_powI W r h d) h

theorem nT_esymI : ∀ (ys : List Nat) (m : Nat), nT (esymI ys m) ≤ 2 ^ ys.length
  | [], 0 => Nat.le_refl 1
  | [], _ + 1 => Nat.zero_le _
  | _ :: ys, 0 => Nat.le_trans (Nat.le_of_eq rfl) (LibAccSatCostB8.pow_ge1 (by decide) _)
  | y :: ys, m + 1 => by
    show nT (esymI ys (m + 1) ++ mulI (varI y) (esymI ys m)) ≤ 2 ^ ys.length * 2
    rw [nT_app, nT_mulI, nT_varI, Nat.one_mul]
    refine Nat.le_trans (Nat.add_le_add (nT_esymI ys (m + 1)) (nT_esymI ys m)) (Nat.le_of_eq ?_)
    generalize 2 ^ ys.length = P; lib_nat

theorem wd_esymI : ∀ (ys : List Nat) (m : Nat), WdLe ys.length (esymI ys m)
  | [], 0 => wd_constI 0 1
  | [], _ + 1 => trivial
  | _ :: ys, 0 => wd_constI _ 1
  | y :: ys, m + 1 => by
    show WdLe (ys.length + 1) (esymI ys (m + 1) ++ mulI (varI y) (esymI ys m))
    refine wd_app _ _ _ (wd_mono _ _ _ (Nat.le_succ _) (wd_esymI ys (m + 1))) ?_
    rw [Nat.add_comm]
    exact wd_mulI 1 ys.length _ _ (wd_varI 1 y (Nat.le_refl 1)) (wd_esymI ys m)

theorem nT_linN : ∀ (ys a : List Nat), nT (linN ys a) = 2 * ys.length
  | [], _ => rfl
  | y :: ys, a => by
    show nT (scI _ (constI 1 ++ scI (-1) (varI y)) ++ linN ys (tl a)) = 2 * (ys.length + 1)
    rw [nT_app, nT_scI, nT_app, nT_scI, nT_linN ys (tl a)]
    show 1 + 1 + 2 * ys.length = 2 * (ys.length + 1)
    generalize ys.length = l; lib_nat

theorem wd_linN : ∀ (ys a : List Nat), WdLe 1 (linN ys a)
  | [], _ => trivial
  | y :: ys, a => wd_app 1 _ _ (wd_scI 1 _ _ (wd_app 1 _ _ (wd_constI 1 1) (wd_scI 1 (-1) _ (wd_varI 1 y (Nat.le_refl 1)))))
      (wd_linN ys (tl a))

theorem nT_linI : ∀ (ys a : List Nat), nT (linI ys a) = ys.length
  | [], _ => rfl
  | y :: ys, a => by
    show nT (scI _ (varI y) ++ linI ys (tl a)) = ys.length + 1
    rw [nT_app, nT_scI, nT_linI ys (tl a)]; exact Nat.add_comm _ _

theorem wd_linI : ∀ (ys a : List Nat), WdLe 1 (linI ys a)
  | [], _ => trivial
  | y :: ys, a => wd_app 1 _ _ (wd_scI 1 _ _ (wd_varI 1 y (Nat.le_refl 1))) (wd_linI ys (tl a))

end LibAccSatCostB13

#print axioms LibAccSatCostB13.nT_constI
#print axioms LibAccSatCostB13.nT_varI
#print axioms LibAccSatCostB13.wd_constI
#print axioms LibAccSatCostB13.wd_varI
#print axioms LibAccSatCostB13.nT_notI
#print axioms LibAccSatCostB13.wd_notI
#print axioms LibAccSatCostB13.nT_powI
#print axioms LibAccSatCostB13.wd_powI
#print axioms LibAccSatCostB13.nT_esymI
#print axioms LibAccSatCostB13.wd_esymI
#print axioms LibAccSatCostB13.nT_linN
#print axioms LibAccSatCostB13.wd_linN
#print axioms LibAccSatCostB13.nT_linI
#print axioms LibAccSatCostB13.wd_linI
