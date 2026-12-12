/-
  lib/PermRows4.lean — T46 shared library, cycle 649 (G446): determinant of a permutation matrix with four rows replaced.

  Any commutative ring, W a permutation matrix (row ρ = e_{πρ}, π bijective), r1…r4 distinct:
    perm4   det(W with rows r1…r4 replaced by u, v, w, z) = d4 · det W
            d4 = z_{p4} d3(u,v,w; p1,p2,p3) − z_{p3} d3(u,v,w; p1,p2,p4) − z_{p2} d3(u,w,v; p1,p3,p4) − z_{p1} d3(v,w,u; p2,p3,p4)
  (Laplace expansion along the last row; in each column case, row swaps and reordering setRow reduce to PermRows.perm3.)
  Lean 4 core only, no axioms.
-/
import lib.KronC4

namespace LibPermRows4
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCharLin LibTwoRow LibTwoRowDet LibPermRows

variable {R : Type} (K : CRing R) (n : Nat) (W : Nat → Nat → R) (π : Nat → Nat)
  (hW : ∀ ρ c, ρ < n → W ρ c = idM K (π ρ) c)
  (hsurj : ∀ c, c < n → ∃ ρ, ρ < n ∧ π ρ = c)

def d4 (u v w z : Nat → R) (p1 p2 p3 p4 : Nat) : R :=
  K.add (K.add (K.add (K.mul (z p4) (d3 K u v w p1 p2 p3)) (K.neg (K.mul (z p3) (d3 K u v w p1 p2 p4))))
    (K.neg (K.mul (z p2) (d3 K u w v p1 p3 p4)))) (K.neg (K.mul (z p1) (d3 K v w u p2 p3 p4)))

include hW hsurj in
theorem perm4 (hinj : ∀ a b, a < n → b < n → π a = π b → a = b) (r1 r2 r3 r4 : Nat)
    (h1 : r1 < n) (h2 : r2 < n) (h3 : r3 < n) (h4 : r4 < n)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4)
    (hp1 : π r1 < n) (hp2 : π r2 < n) (hp3 : π r3 < n) (hp4 : π r4 < n) (u v w z : Nat → R) :
    det K n (setRow (setRow (setRow (setRow W r1 u) r2 v) r3 w) r4 z) = K.mul (d4 K u v w z (π r1) (π r2) (π r3) (π r4)) (det K n W) := by
  rw [row_expand K n _ r4 h4 z]
  have n12 : π r1 ≠ π r2 := fun e => h12 (hinj r1 r2 h1 h2 e)
  have n13 : π r1 ≠ π r3 := fun e => h13 (hinj r1 r3 h1 h3 e)
  have n14 : π r1 ≠ π r4 := fun e => h14 (hinj r1 r4 h1 h4 e)
  have n23 : π r2 ≠ π r3 := fun e => h23 (hinj r2 r3 h2 h3 e)
  have n24 : π r2 ≠ π r4 := fun e => h24 (hinj r2 r4 h2 h4 e)
  have n34 : π r3 ≠ π r4 := fun e => h34 (hinj r3 r4 h3 h4 e)
  have c4 : det K n (setRow (setRow (setRow (setRow W r1 u) r2 v) r3 w) r4 (idM K (π r4))) = K.mul (d3 K u v w (π r1) (π r2) (π r3)) (det K n W) := by
    rw [← perm3 K n W π hW hsurj hinj r1 r2 r3 h1 h2 h3 h12 h13 h23 hp1 hp2 hp3 u v w]
    exact det_ext K n _ _ (fun a j ha _ => by
          (try dsimp only [S2])
          cases Nat.decEq a r1 with
          | isTrue e =>
            subst e
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_o _ _ _ _ _ h12])
            (try rw [sr_i])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_o _ _ _ _ _ h12])
            (try rw [sr_i])
            all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
          | isFalse er1 =>
            cases Nat.decEq a r2 with
            | isTrue e =>
              subst e
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_i])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_i])
              all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
            | isFalse er2 =>
              cases Nat.decEq a r3 with
              | isTrue e =>
                subst e
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_i])
                (try rw [sr_i])
                all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
              | isFalse er3 =>
                cases Nat.decEq a r4 with
                | isTrue e =>
                  subst e
                  (try rw [sr_i])
                  (try rw [sr_o _ _ _ _ _ (fun h => h34 h.symm)])
                  (try rw [sr_o _ _ _ _ _ (fun h => h24 h.symm)])
                  (try rw [sr_o _ _ _ _ _ (fun h => h14 h.symm)])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
                | isFalse er4 =>
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er1])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er1])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm))
  have c3 : det K n (setRow (setRow (setRow (setRow W r1 u) r2 v) r3 w) r4 (idM K (π r3))) = K.neg (K.mul (d3 K u v w (π r1) (π r2) (π r4)) (det K n W)) := by
    refine (swap_rows K n (setRow (setRow W r1 u) r2 v) r3 r4 h3 h4 h34 w (idM K (π r3))).trans (congrArg K.neg ?_)
    rw [← perm3 K n W π hW hsurj hinj r1 r2 r4 h1 h2 h4 h12 h14 h24 hp1 hp2 hp4 u v w]
    exact det_ext K n _ _ (fun a j ha _ => by
          (try dsimp only [S2])
          cases Nat.decEq a r1 with
          | isTrue e =>
            subst e
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_o _ _ _ _ _ h12])
            (try rw [sr_i])
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h12])
            (try rw [sr_i])
            all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
          | isFalse er1 =>
            cases Nat.decEq a r2 with
            | isTrue e =>
              subst e
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_i])
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_i])
              all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
            | isFalse er2 =>
              cases Nat.decEq a r3 with
              | isTrue e =>
                subst e
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_i])
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_o _ _ _ _ _ (fun h => h23 h.symm)])
                (try rw [sr_o _ _ _ _ _ (fun h => h13 h.symm)])
                all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
              | isFalse er3 =>
                cases Nat.decEq a r4 with
                | isTrue e =>
                  subst e
                  (try rw [sr_i])
                  (try rw [sr_i])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
                | isFalse er4 =>
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er1])
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er1])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm))
  have c2 : det K n (setRow (setRow (setRow (setRow W r1 u) r2 v) r3 w) r4 (idM K (π r2))) = K.neg (K.mul (d3 K u w v (π r1) (π r3) (π r4)) (det K n W)) := by
    have hre : det K n (setRow (setRow (setRow (setRow W r1 u) r2 v) r3 w) r4 (idM K (π r2))) = det K n (setRow (setRow (setRow (setRow W r1 u) r3 w) r2 v) r4 (idM K (π r2))) := det_ext K n _ _ (fun a j ha _ => by
          (try dsimp only [S2])
          cases Nat.decEq a r1 with
          | isTrue e =>
            subst e
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_o _ _ _ _ _ h12])
            (try rw [sr_i])
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h12])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_i])
            all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
          | isFalse er1 =>
            cases Nat.decEq a r2 with
            | isTrue e =>
              subst e
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_i])
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_i])
              all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
            | isFalse er2 =>
              cases Nat.decEq a r3 with
              | isTrue e =>
                subst e
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_i])
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_o _ _ _ _ _ (fun h => h23 h.symm)])
                (try rw [sr_i])
                all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
              | isFalse er3 =>
                cases Nat.decEq a r4 with
                | isTrue e =>
                  subst e
                  (try rw [sr_i])
                  (try rw [sr_i])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
                | isFalse er4 =>
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er1])
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er1])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm))
    rw [hre]
    refine (swap_rows K n (setRow (setRow W r1 u) r3 w) r2 r4 h2 h4 h24 v (idM K (π r2))).trans (congrArg K.neg ?_)
    rw [← perm3 K n W π hW hsurj hinj r1 r3 r4 h1 h3 h4 h13 h14 h34 hp1 hp3 hp4 u w v]
    exact det_ext K n _ _ (fun a j ha _ => by
          (try dsimp only [S2])
          cases Nat.decEq a r1 with
          | isTrue e =>
            subst e
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h12])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_i])
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_i])
            all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
          | isFalse er1 =>
            cases Nat.decEq a r2 with
            | isTrue e =>
              subst e
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_i])
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_o _ _ _ _ _ (fun h => h12 h.symm)])
              all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
            | isFalse er2 =>
              cases Nat.decEq a r3 with
              | isTrue e =>
                subst e
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_o _ _ _ _ _ (fun h => h23 h.symm)])
                (try rw [sr_i])
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_i])
                all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
              | isFalse er3 =>
                cases Nat.decEq a r4 with
                | isTrue e =>
                  subst e
                  (try rw [sr_i])
                  (try rw [sr_i])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
                | isFalse er4 =>
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er1])
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er1])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm))
  have c1 : det K n (setRow (setRow (setRow (setRow W r1 u) r2 v) r3 w) r4 (idM K (π r1))) = K.neg (K.mul (d3 K v w u (π r2) (π r3) (π r4)) (det K n W)) := by
    have hre : det K n (setRow (setRow (setRow (setRow W r1 u) r2 v) r3 w) r4 (idM K (π r1))) = det K n (setRow (setRow (setRow (setRow W r2 v) r3 w) r1 u) r4 (idM K (π r1))) := det_ext K n _ _ (fun a j ha _ => by
          (try dsimp only [S2])
          cases Nat.decEq a r1 with
          | isTrue e =>
            subst e
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_o _ _ _ _ _ h12])
            (try rw [sr_i])
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_i])
            all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
          | isFalse er1 =>
            cases Nat.decEq a r2 with
            | isTrue e =>
              subst e
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_i])
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_o _ _ _ _ _ (fun h => h12 h.symm)])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_i])
              all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
            | isFalse er2 =>
              cases Nat.decEq a r3 with
              | isTrue e =>
                subst e
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_i])
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_o _ _ _ _ _ (fun h => h13 h.symm)])
                (try rw [sr_i])
                all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
              | isFalse er3 =>
                cases Nat.decEq a r4 with
                | isTrue e =>
                  subst e
                  (try rw [sr_i])
                  (try rw [sr_i])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
                | isFalse er4 =>
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er1])
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er1])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er2])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm))
    rw [hre]
    refine (swap_rows K n (setRow (setRow W r2 v) r3 w) r1 r4 h1 h4 h14 u (idM K (π r1))).trans (congrArg K.neg ?_)
    rw [← perm3 K n W π hW hsurj hinj r2 r3 r4 h2 h3 h4 h23 h24 h34 hp2 hp3 hp4 v w u]
    exact det_ext K n _ _ (fun a j ha _ => by
          (try dsimp only [S2])
          cases Nat.decEq a r1 with
          | isTrue e =>
            subst e
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_i])
            (try rw [sr_o _ _ _ _ _ h14])
            (try rw [sr_o _ _ _ _ _ h13])
            (try rw [sr_o _ _ _ _ _ h12])
            all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
          | isFalse er1 =>
            cases Nat.decEq a r2 with
            | isTrue e =>
              subst e
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_o _ _ _ _ _ (fun h => h12 h.symm)])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_i])
              (try rw [sr_o _ _ _ _ _ h24])
              (try rw [sr_o _ _ _ _ _ h23])
              (try rw [sr_i])
              all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
            | isFalse er2 =>
              cases Nat.decEq a r3 with
              | isTrue e =>
                subst e
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_o _ _ _ _ _ (fun h => h13 h.symm)])
                (try rw [sr_i])
                (try rw [sr_o _ _ _ _ _ h34])
                (try rw [sr_i])
                all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
              | isFalse er3 =>
                cases Nat.decEq a r4 with
                | isTrue e =>
                  subst e
                  (try rw [sr_i])
                  (try rw [sr_i])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm)
                | isFalse er4 =>
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er1])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er2])
                  (try rw [sr_o _ _ _ _ _ er4])
                  (try rw [sr_o _ _ _ _ _ er3])
                  (try rw [sr_o _ _ _ _ _ er2])
                  all_goals (first | rfl | exact (hW a j ha) | exact (hW a j ha).symm))
  have hpt : ∀ c, c ∈ rng n → K.mul (z c) (det K n (setRow (setRow (setRow (setRow W r1 u) r2 v) r3 w) r4 (idM K c)))
      = K.add (K.add (K.add (K.mul (indK (toSemi K) (decide (c = π r4))) (K.mul (K.mul (d3 K u v w (π r1) (π r2) (π r3)) (det K n W)) (z c)))
          (K.mul (indK (toSemi K) (decide (c = π r3))) (K.mul (K.neg (K.mul (d3 K u v w (π r1) (π r2) (π r4)) (det K n W))) (z c))))
          (K.mul (indK (toSemi K) (decide (c = π r2))) (K.mul (K.neg (K.mul (d3 K u w v (π r1) (π r3) (π r4)) (det K n W))) (z c))))
          (K.mul (indK (toSemi K) (decide (c = π r1))) (K.mul (K.neg (K.mul (d3 K v w u (π r2) (π r3) (π r4)) (det K n W))) (z c))) := by
    intro c hc
    have hc' := LibBinom.mem_rng hc
    cases Nat.decEq c (π r4) with
    | isTrue e =>
      rw [decide_eq_true e, decide_eq_false (fun (e' : c = π r3) => n34 (e'.symm.trans e)), decide_eq_false (fun (e' : c = π r2) => n24 (e'.symm.trans e)),
        decide_eq_false (fun (e' : c = π r1) => n14 (e'.symm.trans e)), e, c4]
      show _ = K.add (K.add (K.add (K.mul K.one _) (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.zero _); generalize det K n W = D; lib_ring
    | isFalse e4 =>
      rw [decide_eq_false e4]
      cases Nat.decEq c (π r3) with
      | isTrue e =>
        rw [decide_eq_true e, decide_eq_false (fun (e' : c = π r2) => n23 (e'.symm.trans e)), decide_eq_false (fun (e' : c = π r1) => n13 (e'.symm.trans e)), e, c3]
        show _ = K.add (K.add (K.add (K.mul K.zero _) (K.mul K.one _)) (K.mul K.zero _)) (K.mul K.zero _); generalize det K n W = D; lib_ring
      | isFalse e3 =>
        rw [decide_eq_false e3]
        cases Nat.decEq c (π r2) with
        | isTrue e =>
          rw [decide_eq_true e, decide_eq_false (fun (e' : c = π r1) => n12 (e'.symm.trans e)), e, c2]
          show _ = K.add (K.add (K.add (K.mul K.zero _) (K.mul K.zero _)) (K.mul K.one _)) (K.mul K.zero _); generalize det K n W = D; lib_ring
        | isFalse e2 =>
          rw [decide_eq_false e2]
          cases Nat.decEq c (π r1) with
          | isTrue e =>
            rw [decide_eq_true e, e, c1]
            show _ = K.add (K.add (K.add (K.mul K.zero _) (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.one _); generalize det K n W = D; lib_ring
          | isFalse e1 =>
            rw [decide_eq_false e1, dup K n W π hW hsurj _ r4 h4 c hc'
              (fun ρ' _ hπ hne' j => by
                rw [sr_o _ _ _ _ _ hne', sr_o _ _ _ _ _ (fun h => e3 (by rw [← hπ, h])), sr_o _ _ _ _ _ (fun h => e2 (by rw [← hπ, h])),
                  sr_o _ _ _ _ _ (fun h => e1 (by rw [← hπ, h]))])
              (fun j => sr_i _ _ _ _)
              (fun ρ' _ e' h' => e4 (by rw [← e', h']))]
            show _ = K.add (K.add (K.add (K.mul K.zero _) (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.zero _); lib_ring
  rw [sum_ext_mem (toSemi K) _ _ _ hpt]
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  refine (congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add (LibSum.sum_add (toSemi K) _ _ _)) rfl))) rfl).trans ?_
  rw [LibDetKernel.pick_rng K n (π r4) hp4, LibDetKernel.pick_rng K n (π r3) hp3, LibDetKernel.pick_rng K n (π r2) hp2, LibDetKernel.pick_rng K n (π r1) hp1]
  unfold d4
  show K.add (K.add (K.add _ _) _) _ = _
  generalize det K n W = D
  generalize d3 K u v w (π r1) (π r2) (π r3) = A; generalize d3 K u v w (π r1) (π r2) (π r4) = B
  generalize d3 K u w v (π r1) (π r3) (π r4) = C; generalize d3 K v w u (π r2) (π r3) (π r4) = E
  lib_ring

end LibPermRows4

#print axioms LibPermRows4.perm4
