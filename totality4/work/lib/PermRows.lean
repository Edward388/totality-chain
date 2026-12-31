/-
  lib/PermRows.lean — T46 shared library, cycle 625 (G395a): determinants of permutation matrices with rows replaced.

  Any commutative ring, W n×n a permutation matrix (W ρ = e_{π ρ}, π a bijection of {0..n−1}):
    perm1    det(W with row ρ := v) = v_{πρ} det W
    perm2    det(W with rows ρ₁, ρ₂ := v, w) = (v_{π₁} w_{π₂} − v_{π₂} w_{π₁}) det W
  Lean 4 core only, no axioms.
-/
import lib.E3Sym2Three

namespace LibPermRows
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCharLin LibTwoRow LibTwoRowDet

variable {R : Type} (K : CRing R) (n : Nat) (W : Nat → Nat → R) (π : Nat → Nat)
  (hW : ∀ ρ c, ρ < n → W ρ c = idM K (π ρ) c)
  (hsurj : ∀ c, c < n → ∃ ρ, ρ < n ∧ π ρ = c)

include hW in
theorem restore (ρ : Nat) (hρ : ρ < n) : det K n (setRow W ρ (idM K (π ρ))) = det K n W :=
  det_ext K n _ _ (fun a c ha _ => by
    cases Nat.decEq a ρ with
    | isTrue e => subst e; rw [sr_i]; exact (hW a c ha).symm
    | isFalse e => rw [sr_o _ _ _ _ _ e])

include hW hsurj in
/-- 0 if it is the same unit row as another row. -/
theorem dup (M : Nat → Nat → R) (ρ : Nat) (hρ : ρ < n) (c : Nat) (hc : c < n)
    (hrows : ∀ ρ', ρ' < n → π ρ' = c → ρ' ≠ ρ → ∀ j, M ρ' j = W ρ' j)
    (hrow : ∀ j, M ρ j = idM K c j) (hne : ∀ ρ', ρ' < n → π ρ' = c → ρ' ≠ ρ) : det K n M = K.zero := by
  obtain ⟨ρ', hρ', e⟩ := hsurj c hc
  exact LibDetRowOp.det_eq_rows' K n M ρ' ρ (hne ρ' hρ' e) hρ' hρ (fun j => by
    rw [hrows ρ' hρ' e (hne ρ' hρ' e) j, hW ρ' j hρ', e, hrow j])

include hW hsurj in
/-- **det(W with row ρ := v) = v_{πρ}·det W.** -/
theorem perm1 (ρ : Nat) (hρ : ρ < n) (hπ : π ρ < n) (v : Nat → R) :
    det K n (setRow W ρ v) = K.mul (v (π ρ)) (det K n W) := by
  rw [row_expand K n W ρ hρ v]
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun c => K.mul (indK (toSemi K) (decide (c = π ρ))) (K.mul (v c) (det K n W))) _ (fun c hc => by
    have hc' := LibBinom.mem_rng hc
    cases Nat.decEq c (π ρ) with
    | isTrue e => rw [decide_eq_true e, e, restore K n W π hW ρ hρ]; show _ = K.mul K.one _; lib_ring
    | isFalse e =>
      rw [decide_eq_false e, dup K n W π hW hsurj (setRow W ρ (idM K c)) ρ hρ c hc'
        (fun ρ' _ _ hne j => sr_o _ _ _ _ _ hne) (fun j => sr_i _ _ _ _)
        (fun ρ' _ e' h' => e (by rw [← e', h']))]
      show _ = K.mul K.zero _; lib_ring)) ?_
  exact LibDetKernel.pick_rng K n (π ρ) hπ (fun c => K.mul (v c) (det K n W))

include hW hsurj in
/-- **det(W with rows ρ₁, ρ₂ := v, w) = (v_{π₁} w_{π₂} − v_{π₂} w_{π₁})·det W.** -/
theorem perm2 (hinj : ∀ a b, a < n → b < n → π a = π b → a = b) (r1 r2 : Nat) (h1 : r1 < n) (h2 : r2 < n) (h12 : r1 ≠ r2)
    (hp1 : π r1 < n) (hp2 : π r2 < n) (v w : Nat → R) :
    det K n (S2 W r1 r2 v w) = K.mul (K.add (K.mul (v (π r1)) (w (π r2))) (K.neg (K.mul (v (π r2)) (w (π r1))))) (det K n W) := by
  show det K n (setRow (setRow W r1 v) r2 w) = _
  rw [row_expand K n _ r2 h2 w]
  have hne : π r1 ≠ π r2 := fun e => h12 (hinj r1 r2 h1 h2 e)
  have hpt : ∀ c, c ∈ rng n → K.mul (w c) (det K n (setRow (setRow W r1 v) r2 (idM K c)))
      = K.add (K.mul (indK (toSemi K) (decide (c = π r2))) (K.mul (K.mul (v (π r1)) (det K n W)) (w c)))
          (K.mul (indK (toSemi K) (decide (c = π r1))) (K.mul (K.neg (K.mul (v (π r2)) (det K n W))) (w c))) := by
    intro c hc
    have hc' := LibBinom.mem_rng hc
    cases Nat.decEq c (π r2) with
    | isTrue e =>
      rw [decide_eq_true e, decide_eq_false (fun (e' : c = π r1) => hne (e'.symm.trans e)), e]
      have hr : det K n (setRow (setRow W r1 v) r2 (idM K (π r2))) = det K n (setRow W r1 v) :=
        det_ext K n _ _ (fun a j ha _ => by
          cases Nat.decEq a r2 with
          | isTrue ea => subst ea; rw [sr_i, sr_o _ _ _ _ _ (fun h => h12 h.symm)]; exact (hW a j ha).symm
          | isFalse ea => rw [sr_o _ _ _ _ _ ea])
      rw [hr, perm1 K n W π hW hsurj r1 h1 hp1 v]
      show _ = K.add (K.mul K.one _) (K.mul K.zero _); generalize det K n W = D; lib_ring
    | isFalse e =>
      rw [decide_eq_false e]
      cases Nat.decEq c (π r1) with
      | isTrue e1 =>
        rw [decide_eq_true e1, e1]
        have hsw := swap_rows K n W r1 r2 h1 h2 h12 v (idM K (π r1))
        have hr : det K n (S2 W r1 r2 (idM K (π r1)) v) = det K n (setRow W r2 v) :=
          det_ext K n _ _ (fun a j ha _ => by
            cases Nat.decEq a r2 with
            | isTrue ea => subst ea; rw [S2_r, sr_i]
            | isFalse ea =>
              cases Nat.decEq a r1 with
              | isTrue eb => subst eb; rw [S2_i _ _ _ _ _ h12, sr_o _ _ _ _ _ ea]; exact (hW a j ha).symm
              | isFalse eb => rw [S2_o _ _ _ _ _ _ _ eb ea, sr_o _ _ _ _ _ ea])
        show K.mul (w (π r1)) (det K n (S2 W r1 r2 v (idM K (π r1)))) = _
        rw [hsw, hr, perm1 K n W π hW hsurj r2 h2 hp2 v]
        show _ = K.add (K.mul K.zero _) (K.mul K.one _); generalize det K n W = D; lib_ring
      | isFalse e1 =>
        rw [decide_eq_false e1]
        rw [dup K n W π hW hsurj (setRow (setRow W r1 v) r2 (idM K c)) r2 h2 c hc'
          (fun ρ' _ hπ hne' j => by
            rw [sr_o _ _ _ _ _ hne']
            exact sr_o _ _ _ _ _ (fun h => e1 (by rw [← hπ, h])))
          (fun j => sr_i _ _ _ _)
          (fun ρ' _ e' h' => e (by rw [← e', h']))]
        show _ = K.add (K.mul K.zero _) (K.mul K.zero _); lib_ring
  rw [sum_ext_mem (toSemi K) _ _ _ hpt]
  refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
  rw [LibDetKernel.pick_rng K n (π r2) hp2 (fun c => K.mul (K.mul (v (π r1)) (det K n W)) (w c)),
    LibDetKernel.pick_rng K n (π r1) hp1 (fun c => K.mul (K.neg (K.mul (v (π r2)) (det K n W))) (w c))]
  show K.add _ _ = _
  generalize det K n W = D; lib_ring

/-- setRow entries by cases on the row index. -/
theorem srv (A : Nat → Nat → R) (k : Nat) (x : Nat → R) (a j : Nat) :
    setRow A k x a j = cond (Nat.beq a k) (x j) (A a j) := rfl

def d3 (u v w : Nat → R) (p1 p2 p3 : Nat) : R :=
  K.add (K.add (K.mul (u p1) (K.add (K.mul (v p2) (w p3)) (K.neg (K.mul (v p3) (w p2)))))
    (K.neg (K.mul (u p2) (K.add (K.mul (v p1) (w p3)) (K.neg (K.mul (v p3) (w p1)))))))
    (K.mul (u p3) (K.add (K.mul (v p1) (w p2)) (K.neg (K.mul (v p2) (w p1)))))

include hW hsurj in
/-- **Three rows: det = 3×3 minor · det W.** -/
theorem perm3 (hinj : ∀ a b, a < n → b < n → π a = π b → a = b) (r1 r2 r3 : Nat) (h1 : r1 < n) (h2 : r2 < n) (h3 : r3 < n)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) (hp1 : π r1 < n) (hp2 : π r2 < n) (hp3 : π r3 < n) (u v w : Nat → R) :
    det K n (setRow (setRow (setRow W r1 u) r2 v) r3 w) = K.mul (d3 K u v w (π r1) (π r2) (π r3)) (det K n W) := by
  rw [row_expand K n _ r3 h3 w]
  have n12 : π r1 ≠ π r2 := fun e => h12 (hinj r1 r2 h1 h2 e)
  have n13 : π r1 ≠ π r3 := fun e => h13 (hinj r1 r3 h1 h3 e)
  have n23 : π r2 ≠ π r3 := fun e => h23 (hinj r2 r3 h2 h3 e)
  -- the three column values
  have c3 : det K n (setRow (setRow (setRow W r1 u) r2 v) r3 (idM K (π r3)))
      = K.mul (K.add (K.mul (u (π r1)) (v (π r2))) (K.neg (K.mul (u (π r2)) (v (π r1))))) (det K n W) := by
    rw [← perm2 K n W π hW hsurj hinj r1 r2 h1 h2 h12 hp1 hp2 u v]
    exact det_ext K n _ _ (fun a j ha _ => by
      cases Nat.decEq a r3 with
      | isTrue e => subst e; rw [sr_i, S2_o _ _ _ _ _ _ _ (fun h => h13 h.symm) (fun h => h23 h.symm)]; exact (hW a j ha).symm
      | isFalse e => rw [sr_o _ _ _ _ _ e]; rfl)
  have c2 : det K n (setRow (setRow (setRow W r1 u) r2 v) r3 (idM K (π r2)))
      = K.neg (K.mul (K.add (K.mul (u (π r1)) (v (π r3))) (K.neg (K.mul (u (π r3)) (v (π r1))))) (det K n W)) := by
    have hsw := swap_rows K n (setRow W r1 u) r2 r3 h2 h3 h23 v (idM K (π r2))
    refine hsw.trans (congrArg K.neg ?_)
    rw [← perm2 K n W π hW hsurj hinj r1 r3 h1 h3 h13 hp1 hp3 u v]
    exact det_ext K n _ _ (fun a j ha _ => by
      show setRow (setRow (setRow W r1 u) r2 (idM K (π r2))) r3 v a j = setRow (setRow W r1 u) r3 v a j
      cases Nat.decEq a r3 with
      | isTrue e => subst e; rw [sr_i, sr_i]
      | isFalse e =>
        rw [sr_o _ _ _ _ _ e, sr_o _ _ _ _ _ e]
        cases Nat.decEq a r2 with
        | isTrue e' => subst e'; rw [sr_i, sr_o _ _ _ _ _ (fun h => h12 h.symm)]; exact (hW a j ha).symm
        | isFalse e' => rw [sr_o _ _ _ _ _ e'])
  have c1 : det K n (setRow (setRow (setRow W r1 u) r2 v) r3 (idM K (π r1)))
      = K.neg (K.mul (K.add (K.mul (v (π r2)) (u (π r3))) (K.neg (K.mul (v (π r3)) (u (π r2))))) (det K n W)) := by
    have hre : det K n (setRow (setRow (setRow W r1 u) r2 v) r3 (idM K (π r1))) = det K n (S2 (setRow W r2 v) r1 r3 u (idM K (π r1))) :=
      det_ext K n _ _ (fun a j _ _ => by
        show _ = setRow (setRow (setRow W r2 v) r1 u) r3 (idM K (π r1)) a j
        cases Nat.decEq a r3 with
        | isTrue e => subst e; rw [sr_i, sr_i]
        | isFalse e =>
          rw [sr_o _ _ _ _ _ e, sr_o _ _ _ _ _ e]
          cases Nat.decEq a r2 with
          | isTrue e' => subst e'; rw [sr_i, sr_o _ _ _ _ _ (fun h => h12 h.symm), sr_i]
          | isFalse e' =>
            rw [sr_o _ _ _ _ _ e']
            cases Nat.decEq a r1 with
            | isTrue e'' => subst e''; rw [sr_i, sr_i]
            | isFalse e'' => rw [sr_o _ _ _ _ _ e'', sr_o _ _ _ _ _ e'', sr_o _ _ _ _ _ e'])
    rw [hre, swap_rows K n (setRow W r2 v) r1 r3 h1 h3 h13 u (idM K (π r1))]
    refine congrArg K.neg ?_
    rw [← perm2 K n W π hW hsurj hinj r2 r3 h2 h3 h23 hp2 hp3 v u]
    exact det_ext K n _ _ (fun a j ha _ => by
      show setRow (setRow (setRow W r2 v) r1 (idM K (π r1))) r3 u a j = setRow (setRow W r2 v) r3 u a j
      cases Nat.decEq a r3 with
      | isTrue e => subst e; rw [sr_i, sr_i]
      | isFalse e =>
        rw [sr_o _ _ _ _ _ e, sr_o _ _ _ _ _ e]
        cases Nat.decEq a r1 with
        | isTrue e' => subst e'; rw [sr_i, sr_o _ _ _ _ _ h12]; exact (hW a j ha).symm
        | isFalse e' => rw [sr_o _ _ _ _ _ e'])
  have hpt : ∀ c, c ∈ rng n → K.mul (w c) (det K n (setRow (setRow (setRow W r1 u) r2 v) r3 (idM K c)))
      = K.add (K.add (K.mul (indK (toSemi K) (decide (c = π r3))) (K.mul (K.mul (K.add (K.mul (u (π r1)) (v (π r2))) (K.neg (K.mul (u (π r2)) (v (π r1))))) (det K n W)) (w c)))
          (K.mul (indK (toSemi K) (decide (c = π r2))) (K.mul (K.neg (K.mul (K.add (K.mul (u (π r1)) (v (π r3))) (K.neg (K.mul (u (π r3)) (v (π r1))))) (det K n W))) (w c))))
          (K.mul (indK (toSemi K) (decide (c = π r1))) (K.mul (K.neg (K.mul (K.add (K.mul (v (π r2)) (u (π r3))) (K.neg (K.mul (v (π r3)) (u (π r2))))) (det K n W))) (w c))) := by
    intro c hc
    have hc' := LibBinom.mem_rng hc
    cases Nat.decEq c (π r3) with
    | isTrue e =>
      rw [decide_eq_true e, decide_eq_false (fun (e' : c = π r2) => n23 (e'.symm.trans e)), decide_eq_false (fun (e' : c = π r1) => n13 (e'.symm.trans e)), e, c3]
      show _ = K.add (K.add (K.mul K.one _) (K.mul K.zero _)) (K.mul K.zero _); generalize det K n W = D; lib_ring
    | isFalse e =>
      rw [decide_eq_false e]
      cases Nat.decEq c (π r2) with
      | isTrue e2 =>
        rw [decide_eq_true e2, decide_eq_false (fun (e' : c = π r1) => n12 (e'.symm.trans e2)), e2, c2]
        show _ = K.add (K.add (K.mul K.zero _) (K.mul K.one _)) (K.mul K.zero _); generalize det K n W = D; lib_ring
      | isFalse e2 =>
        rw [decide_eq_false e2]
        cases Nat.decEq c (π r1) with
        | isTrue e1 =>
          rw [decide_eq_true e1, e1, c1]
          show _ = K.add (K.add (K.mul K.zero _) (K.mul K.zero _)) (K.mul K.one _); generalize det K n W = D; lib_ring
        | isFalse e1 =>
          rw [decide_eq_false e1, dup K n W π hW hsurj _ r3 h3 c hc'
            (fun ρ' _ hπ hne' j => by
              rw [sr_o _ _ _ _ _ hne', sr_o _ _ _ _ _ (fun h => e2 (by rw [← hπ, h])), sr_o _ _ _ _ _ (fun h => e1 (by rw [← hπ, h]))])
            (fun j => sr_i _ _ _ _)
            (fun ρ' _ e' h' => e (by rw [← e', h']))]
          show _ = K.add (K.add (K.mul K.zero _) (K.mul K.zero _)) (K.mul K.zero _); lib_ring
  rw [sum_ext_mem (toSemi K) _ _ _ hpt]
  refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
  refine (congr (congrArg K.add (LibSum.sum_add (toSemi K) _ _ _)) rfl).trans ?_
  rw [LibDetKernel.pick_rng K n (π r3) hp3, LibDetKernel.pick_rng K n (π r2) hp2, LibDetKernel.pick_rng K n (π r1) hp1]
  unfold d3
  generalize det K n W = D
  show K.add (K.add _ _) _ = _; lib_ring

end LibPermRows

#print axioms LibPermRows.perm1
#print axioms LibPermRows.perm2
#print axioms LibPermRows.perm3

#print axioms LibPermRows.restore
#print axioms LibPermRows.dup
#print axioms LibPermRows.srv
