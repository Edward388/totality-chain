/-
  lib/G61R3Main.lean — T46 shared library (G1421 (i), port of G61R2Main): G61 r = 3 from the symmetrized grid identities.

  A ≥ 0 log-concave (Inner form), X_k = (k+1)(k+2) A_k (= 2 C(k+2,2) A_k), S = X ⋆ X. For a certificate C, relation
  weights Rh and scale G = G'+1 such that the symmetrized grid coefficients symQ′, symU′ vanish at n (hypotheses hQ0, hU0):
    key       8·G·D′ = 8·16·rhs,   D′ = (n+1)(n+7) S_(n+1)² − (n+2)(n+6) S_n S_(n+2)
    g61_r3_of (n+2)(n+6) S_n S_(n+2) ≤ (n+1)(n+7) S_(n+1)²
  The hypotheses are supplied for even n by G61R3AllE (certE, rhoE, GE) and for odd n by G61R3AllO.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R3Pt
import lib.G61R2Pt
import lib.GridSym8
import lib.GridSym
import lib.NewtonK2

namespace LibG61R3Main
open DetChain LibRing LibSum LibSemi YMChain LibPascalLC LibGridSym LibGridSym8 LibG61R3 LibG61R3Rhs LibG61R3Pt
open LibG61R2Pt (ne_of_add_r ne_of_add_l)

variable {R : Type} (K : CRing R)

theorem gs_smul (c : R) (e : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) :
    K.mul c (gs K e F G M M') = gs K (fun i j => K.mul c (e i j)) F G M M' := by
  unfold gs
  refine Eq.trans (mul_sum (toSemi K) c _ _) ?_
  exact sum_ext (toSemi K) _ _ (fun i => by
    refine Eq.trans (mul_sum (toSemi K) c _ _) ?_
    exact sum_ext (toSemi K) _ _ (fun j => by show K.mul c (K.mul (e i j) _) = K.mul (K.mul c (e i j)) _; lib_ring) _) _

theorem gs_neg (e : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) :
    gs K (fun i j => K.neg (e i j)) F G M M' = K.neg (gs K e F G M M') := by
  rw [show K.neg (gs K e F G M M') = K.mul (K.neg K.one) (gs K e F G M M') by lib_ring, gs_smul]
  unfold gs
  exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => by
    show K.mul (K.neg (e i j)) _ = K.mul (K.mul (K.neg K.one) (e i j)) _; lib_ring) _) _

theorem gs_sub (e f : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) :
    gs K (fun i j => sub K (e i j) (f i j)) F G M M' = sub K (gs K e F G M M') (gs K f F G M M') := by
  show gs K (fun i j => K.add (e i j) (K.neg (f i j))) F G M M' = K.add _ (K.neg _)
  rw [gs_add, gs_neg]

/-- picking the term j = i+1 out of a sum over j ≤ M′. -/
theorem pick_out (i : Nat) (g : Nat → R) : ∀ M', M' ≤ i →
    sum (toSemi K) (fun j => K.mul (ind K (decide (j = i + 1))) (g j)) (rng (M' + 1)) = K.zero
  | 0, _ => by
    show K.add (K.mul (ind K (decide (0 = i + 1))) (g 0)) K.zero = K.zero
    rw [decide_eq_false (ne_of_add_r _ _ i (by lib_nat))]; show K.add (K.mul K.zero _) K.zero = K.zero; lib_ring
  | M' + 1, h => by
    rw [sum_rng_succ (toSemi K), pick_out i g M' (Nat.le_trans (Nat.le_succ M') h)]
    obtain ⟨c, hc⟩ := LibMacMahon.exists_add h
    rw [decide_eq_false (ne_of_add_r _ _ c (by rw [hc]; lib_nat))]
    show K.add K.zero (K.mul K.zero _) = K.zero; lib_ring

theorem pick_in (i : Nat) (g : Nat → R) : ∀ k,
    sum (toSemi K) (fun j => K.mul (ind K (decide (j = i + 1))) (g j)) (rng (i + 1 + k + 1)) = g (i + 1)
  | 0 => by
    rw [show i + 1 + 0 + 1 = i + 1 + 1 from rfl, sum_rng_succ (toSemi K), pick_out K i g i (Nat.le_refl i)]
    rw [decide_eq_true (rfl : i + 1 = i + 1)]
    show K.add K.zero (K.mul K.one (g (i + 1))) = g (i + 1); lib_ring
  | k + 1 => by
    rw [sum_rng_succ (toSemi K), show i + 1 + (k + 1) = i + 1 + k + 1 from rfl, pick_in i g k]
    rw [decide_eq_false (ne_of_add_l _ _ k (by lib_nat))]
    show K.add _ (K.mul K.zero _) = _; lib_ring

theorem pair_rel (A : Nat → R) (n i : Nat) :
    K.mul (LibG61R2Lhs.Pr K A (n + 1) i) (LibG61R2Lhs.Pr K A (n + 1) (i + 1)) = K.mul (LibG61R2Lhs.Pr K A n i) (LibG61R2Lhs.Pr K A (n + 2) (i + 1)) := by
  unfold LibG61R2Lhs.Pr
  rw [show n + 1 - (i + 1) = n - i from Nat.succ_sub_succ n i, show n + 2 - (i + 1) = n + 1 - i from Nat.succ_sub_succ (n + 1) i]
  lib_ring

theorem rel_side (r0 : Nat → R) (F G : Nat → R) (M M' : Nat) (hM : M + 1 ≤ M') :
    sum (toSemi K) (fun i => sum (toSemi K) (fun j => K.mul (K.mul (ind K (decide (j = i + 1))) (r0 i)) (K.mul (F i) (G j))) (rng (M' + 1))) (rng (M + 1))
      = sum (toSemi K) (fun i => K.mul (r0 i) (K.mul (F i) (G (i + 1)))) (rng (M + 1)) := by
  apply sum_ext_mem (toSemi K) _ _ _ (fun i hi => ?_)
  have hiM : i + 1 ≤ M' := Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt_succ (LibBinom.mem_rng hi))) hM
  obtain ⟨k, hk⟩ := LibMacMahon.exists_add hiM
  rw [hk, show i + 1 + k + 1 = i + 1 + k + 1 from rfl]
  refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.mul (ind K (decide (j = i + 1))) (K.mul (r0 i) (K.mul (F i) (G j)))) (fun j => by
    show K.mul (K.mul _ (r0 i)) _ = _; lib_ring) _) ?_
  exact pick_in K i _ k

theorem gs_congr (e f : Nat → Nat → R) (F H : Nat → R) (M M' : Nat) (h : ∀ i j, e i j = f i j) :
    gs K e F H M M' = gs K f F H M M' := by
  unfold gs
  exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => by rw [h i j]) _) _

theorem rel_zero (Rh : Rho) (A : Nat → R) (n : Nat) :
    gs K (fun i j => K.mul (ind K (decide (j = i + 1))) (r K Rh n i)) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)
      = gs K (fun x y => K.mul (ind K (decide (y = x + 1))) (r K Rh n x)) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2) := by
  unfold gs
  rw [sum_rng_succ (toSemi K) _ (n + 1)]
  have last : sum (toSemi K) (fun j => K.mul (K.mul (ind K (decide (j = n + 1 + 1))) (r K Rh n (n + 1))) (K.mul (LibG61R2Lhs.Pr K A (n + 1) (n + 1)) (LibG61R2Lhs.Pr K A (n + 1) j))) (rng (n + 1 + 1)) = K.zero := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.mul (ind K (decide (j = n + 1 + 1))) (K.mul (r K Rh n (n + 1)) (K.mul (LibG61R2Lhs.Pr K A (n + 1) (n + 1)) (LibG61R2Lhs.Pr K A (n + 1) j)))) (fun j => by
      show K.mul (K.mul _ _) _ = _; lib_ring) _) ?_
    exact pick_out K (n + 1) _ (n + 1) (Nat.le_refl _)
  show K.add _ (sum (toSemi K) (fun j => K.mul (K.mul (ind K (decide (j = n + 1 + 1))) (r K Rh n (n + 1))) (K.mul (LibG61R2Lhs.Pr K A (n + 1) (n + 1)) (LibG61R2Lhs.Pr K A (n + 1) j))) (rng (n + 1 + 1))) = _
  rw [last, show ∀ t : R, K.add t K.zero = t from fun t => by lib_ring]
  rw [rel_side K (r K Rh n) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) n (n + 1) (Nat.le_refl _),
    rel_side K (r K Rh n) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2) (Nat.le_succ _)]
  exact sum_ext (toSemi K) _ _ (fun i => by rw [pair_rel]) _

/-- S = X ⋆ X with X_k = (k+1)(k+2) A_k. -/
def S (A : Nat → R) (m : Nat) : R := LibNewton.cv K (LibG61R3Lhs.Xw K A) (LibG61R3Lhs.Xw K A) m

/-- the reduced defect D′ = (n+1)(n+7) S_(n+1)² − (n+2)(n+6) S_n S_(n+2). -/
def Dp (A : Nat → R) (n : Nat) : R :=
  sub K (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (S K A (n + 1)) (S K A (n + 1))))
    (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (S K A n) (S K A (n + 2))))

theorem key (C : Cert) (Rh : Rho) (G : Nat) (A : Nat → R) (n : Nat)
    (hQ0 : ∀ i j, i ≤ n + 1 → j ≤ n + 1 → symQ' K C Rh G n i j (n + 1 - i) (n + 1 - j) = K.zero)
    (hU0 : ∀ x y, x ≤ n → y ≤ n + 2 → symU' K C Rh G n x y (n - x) (n + 2 - y) = K.zero) :
    K.mul (castN K 8) (K.mul (castN K G) (Dp K A n)) = K.mul (castN K 8) (K.mul (castN K 16) (rhs K C A (n + 1))) := by
  have hQs : ∀ i, i ≤ n + 1 → LibG61R2Lhs.Pr K A (n + 1) (n + 1 - i) = LibG61R2Lhs.Pr K A (n + 1) i := fun i h => LibG61R2Lhs.pr_sym K A (n + 1) i h
  have hUs : ∀ i, i ≤ n → LibG61R2Lhs.Pr K A n (n - i) = LibG61R2Lhs.Pr K A n i := fun i h => LibG61R2Lhs.pr_sym K A n i h
  have hVs : ∀ i, i ≤ n + 2 → LibG61R2Lhs.Pr K A (n + 2) (n + 2 - i) = LibG61R2Lhs.Pr K A (n + 2) i := fun i h => LibG61R2Lhs.pr_sym K A (n + 2) i h
  have z8 := gs_sym8_zero K (fun i j => eQ K C Rh G n i j) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) hQs (fun i j hi hj => hQ0 i j hi hj)
  have z4 := gs_sym4_zero K (fun x y => eU K C Rh G n x y) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2) hUs hVs (fun x y hx hy => hU0 x y hx hy)
  have hQ : gs K (fun i j => eQ K C Rh G n i j) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)
      = sub K (sub K (sub K (gs K (fun i j => K.mul (K.mul (castN K G) (K.mul (castN K (n + 1)) (castN K (n + 7)))) (K.mul (LibG61R3Lhs.W K i (n + 1)) (LibG61R3Lhs.W K j (n + 1)))) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1))
          (gs K (fun i j => K.mul (castN K 16) (K.add (alphaP K C n i j) (betaP K C n i j))) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)))
          (gs K (fun i j => K.mul (ind K (decide (1 ≤ j))) (K.mul (castN K 16) (betaR K C n (i + 1) (j - 1)))) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)))
        (gs K (fun i j => K.mul (ind K (decide (j = i + 1))) (r K Rh n i)) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)) := by
    rw [← gs_sub, ← gs_sub, ← gs_sub]; rfl
  have hU : gs K (fun x y => eU K C Rh G n x y) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)
      = K.add (K.add (K.add (K.neg (gs K (fun x y => K.mul (K.mul (castN K G) (K.mul (castN K (n + 2)) (castN K (n + 6)))) (K.mul (LibG61R3Lhs.W K x n) (LibG61R3Lhs.W K y (n + 2)))) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)))
          (gs K (fun x y => K.mul (ind K (decide (1 ≤ y))) (K.mul (castN K 16) (K.add (alphaR K C n (x + 1) (y - 1)) (betaR K C n (x + 1) (y - 1))))) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)))
          (gs K (fun x y => K.mul (castN K 16) (betaP K C n y x)) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)))
        (gs K (fun x y => K.mul (ind K (decide (y = x + 1))) (r K Rh n x)) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)) := by
    rw [← gs_neg, ← gs_add, ← gs_add, ← gs_add]; rfl
  -- pull the scalars out of the grid sums
  have sa : gs K (fun i j => K.mul (K.mul (castN K G) (K.mul (castN K (n + 1)) (castN K (n + 7)))) (K.mul (LibG61R3Lhs.W K i (n + 1)) (LibG61R3Lhs.W K j (n + 1)))) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)
      = K.mul (castN K G) (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (S K A (n + 1)) (S K A (n + 1)))) := by
    unfold S; rw [LibG61R3Lhs.prod_gs, gs_smul, gs_smul]
    exact gs_congr K _ _ _ _ _ _ (fun i j => by lib_ring)
  have sb : gs K (fun x y => K.mul (K.mul (castN K G) (K.mul (castN K (n + 2)) (castN K (n + 6)))) (K.mul (LibG61R3Lhs.W K x n) (LibG61R3Lhs.W K y (n + 2)))) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)
      = K.mul (castN K G) (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (S K A n) (S K A (n + 2)))) := by
    unfold S; rw [LibG61R3Lhs.prod_gs, gs_smul, gs_smul]
    exact gs_congr K _ _ _ _ _ _ (fun i j => by lib_ring)
  have s1 := (gs_smul K (castN K 16) (fun i j => K.add (alphaP K C n i j) (betaP K C n i j)) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)).symm
  have s4 : gs K (fun i j => K.mul (ind K (decide (1 ≤ j))) (K.mul (castN K 16) (betaR K C n (i + 1) (j - 1)))) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)
      = K.mul (castN K 16) (gs K (fun i j => K.mul (ind K (decide (1 ≤ j))) (betaR K C n (i + 1) (j - 1))) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1)) := by
    rw [gs_smul]; exact gs_congr K _ _ _ _ _ _ (fun i j => by lib_ring)
  have s2 : gs K (fun x y => K.mul (ind K (decide (1 ≤ y))) (K.mul (castN K 16) (K.add (alphaR K C n (x + 1) (y - 1)) (betaR K C n (x + 1) (y - 1))))) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)
      = K.mul (castN K 16) (gs K (fun x y => K.mul (ind K (decide (1 ≤ y))) (K.add (alphaR K C n (x + 1) (y - 1)) (betaR K C n (x + 1) (y - 1)))) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)) := by
    rw [gs_smul]; exact gs_congr K _ _ _ _ _ _ (fun i j => by lib_ring)
  have s3 := (gs_smul K (castN K 16) (fun x y => betaP K C n y x) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2)).symm
  have hR := rhs_split K C A n
  rw [part1, part2, part3, part4] at hR
  have hrel := rel_zero K Rh A n
  rw [hQ, sa, s1, s4] at z8
  rw [hU, sb, s2, s3] at z4
  rw [hR]
  unfold Dp
  generalize K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (S K A (n + 1)) (S K A (n + 1))) = a at *
  generalize K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (S K A n) (S K A (n + 2))) = b at *
  generalize gs K (fun i j => K.add (alphaP K C n i j) (betaP K C n i j)) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1) = q1 at *
  generalize gs K (fun i j => K.mul (ind K (decide (1 ≤ j))) (betaR K C n (i + 1) (j - 1))) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1) = q4 at *
  generalize gs K (fun x y => K.mul (ind K (decide (1 ≤ y))) (K.add (alphaR K C n (x + 1) (y - 1)) (betaR K C n (x + 1) (y - 1)))) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2) = u2 at *
  generalize gs K (fun x y => betaP K C n y x) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2) = u3 at *
  generalize gs K (fun i j => K.mul (ind K (decide (j = i + 1))) (r K Rh n i)) (LibG61R2Lhs.Pr K A (n + 1)) (LibG61R2Lhs.Pr K A (n + 1)) (n + 1) (n + 1) = rq at *
  generalize gs K (fun x y => K.mul (ind K (decide (y = x + 1))) (r K Rh n x)) (LibG61R2Lhs.Pr K A n) (LibG61R2Lhs.Pr K A (n + 2)) n (n + 2) = ru at *
  subst hrel
  generalize castN K G = g at *
  generalize castN K 16 = c at *
  have e : K.mul (castN K 8) (K.mul g (sub K a b))
      = K.add (K.mul (castN K 8) (K.mul c (K.add (sub K (sub K q1 u2) u3) q4)))
        (K.add (K.mul (castN K 8) (sub K (sub K (sub K (K.mul g a) (K.mul c q1)) (K.mul c q4)) rq))
          (K.add (K.mul (castN K 4) (K.add (K.add (K.add (K.neg (K.mul g b)) (K.mul c u2)) (K.mul c u3)) rq))
            (K.mul (castN K 4) (K.add (K.add (K.add (K.neg (K.mul g b)) (K.mul c u2)) (K.mul c u3)) rq)))) := by
    have h84 : castN K 8 = K.add (castN K 4) (castN K 4) := LibRingZ.castN_add' K 4 4
    rw [h84]; unfold sub; lib_ring
  rw [e, z8, z4]
  unfold sub; lib_ring

/-- G61, r = 3, at one n, given the symmetrized grid identities there. -/
theorem g61_r3_of (O : ORing K) (h10 : K.one ≠ K.zero) (C : Cert) (Rh : Rho) (G' : Nat) (A : Nat → R)
    (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (n : Nat)
    (hQ0 : ∀ i j, i ≤ n + 1 → j ≤ n + 1 → symQ' K C Rh (G' + 1) n i j (n + 1 - i) (n + 1 - j) = K.zero)
    (hU0 : ∀ x y, x ≤ n → y ≤ n + 2 → symU' K C Rh (G' + 1) n x y (n - x) (n + 2 - y) = K.zero) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (S K A n) (S K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (S K A (n + 1)) (S K A (n + 1)))) := by
  have r0 := rhs_nn K O C A h0 hi (n + 1)
  have c8 : O.le K.zero (castN K 8) := LibLCHeat.castN_nonneg K O 8
  have c16 : O.le K.zero (castN K 16) := LibLCHeat.castN_nonneg K O 16
  have m := O.mul_nonneg _ _ c8 (O.mul_nonneg _ _ c16 r0)
  rw [← key K C Rh (G' + 1) A n hQ0 hU0] at m
  have h8 : castN K 8 ≠ K.zero := LibNewtonK2.castN_succ_ne_zero K O h10 7
  have hg : castN K (G' + 1) ≠ K.zero := LibNewtonK2.castN_succ_ne_zero K O h10 G'
  have cg : O.le K.zero (castN K (G' + 1)) := LibLCHeat.castN_nonneg K O (G' + 1)
  have d1 : O.le K.zero (K.mul (castN K (G' + 1)) (Dp K A n)) :=
    O.pos_cancel _ _ _ c8 h8 (congr_le K O (by lib_ring) (by lib_ring) m)
  have d : O.le K.zero (Dp K A n) :=
    O.pos_cancel _ _ _ cg hg (congr_le K O (by lib_ring) (by lib_ring) d1)
  unfold Dp at d
  exact congr_le K O (by lib_ring) (by unfold sub; lib_ring) (O.add_le_add _ _ _ _ d (O.le_refl (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (S K A n) (S K A (n + 2))))))

end LibG61R3Main

#print axioms LibG61R3Main.gs_smul
#print axioms LibG61R3Main.gs_neg
#print axioms LibG61R3Main.gs_sub
#print axioms LibG61R3Main.pick_out
#print axioms LibG61R3Main.pick_in
#print axioms LibG61R3Main.pair_rel
#print axioms LibG61R3Main.rel_side
#print axioms LibG61R3Main.gs_congr
#print axioms LibG61R3Main.rel_zero
#print axioms LibG61R3Main.key
#print axioms LibG61R3Main.g61_r3_of
