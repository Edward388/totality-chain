/-
  lib/acc/AccB2PairCap.lean — T46 shared library, P vs NP cell 5' (round 829). **Pair cap for circuits computing the
  second count bit (W65').** Let y -> xor over gates g < r of h_g((sum_e a_g e y_e) mod 6) compute b2(count of y below n),
  with all weights in {0, 1, 2, 4, 5}. For two distinct positions i, j below n, mark the gates with nonzero weight on
  both (cp) and let U be the positions below n with nonzero weight in every marked gate (inU). Then for every list l of
  positions in U such that i, j followed by l has no repeated position, and every column map col for which equal
  columns have equal weights in every gate, the equal-column triple split of l has at most one block: |l| <= 3 + |Q|
  with at most two positions of each column in Q (b2_pair_cap). Built from AccMixPairCap3.pair_cap3,
  AccMixCircCoef.circ_coef and AccB2Coef. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNatListCnt
namespace LibAccB2PairCap
set_option autoImplicit false
open LibMod (md dv md_unique beq_self)
open LibAccMod2Affine (sw)
open LibAccFacetList (memB nd subXL subXL_congr subXL_xs)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccMixDiff (Per6)
open LibAccMixWin (Nof)
open LibAccMixWindow (kap pow_false sum_le_nof)
open LibAccMixCluVanish (C4 xk kq nq)
open LibAccZsList (len lsum app)
open LibAccMixCluSplit (wt ptL)
open LibAccTripSplit (ic)
open LibAccMixDLKap (per6_md)
open LibAccMixCircCoef (circ_coef)
open LibAccB2Coef (b2_big b2_pair)
open LibAccMixPairCap3 (pair_cap3)
open LibAccNatListCnt (cnt nd_of_cnt mem_of_memB len_length allG allG_get)

def tw : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ + 3 => 5

/-- Marked gates: nonzero weight on both positions of the pair. -/
def cp (a : Nat → Nat → Nat) (i j : Nat) (g : Nat) : Bool := !(Nat.beq (a g i) 0) && !(Nat.beq (a g j) 0)

/-- Positions below n with nonzero weight in every marked gate. -/
def inU (a : Nat → Nat → Nat) (i j n r : Nat) (e : Nat) : Bool :=
  Nat.blt e n && allG r (fun g => !cp a i j g || !Nat.beq (a g e) 0)

def vC (c : Nat → Bool) (a : Nat → Nat → Nat) (e g t : Nat) : Nat :=
  cond (c g) (cond (Nat.beq (a g e) (tw t)) 1 0) (cond (Nat.beq t 0) 1 0)

def vR (a : Nat → Nat → Nat) (e g t : Nat) : Nat := cond (Nat.beq (a g e) (tw t)) 1 0

def valC (c : Nat → Bool) (a : Nat → Nat → Nat) : Nat → Nat → Nat := fun e m => vC c a e (dv 4 m) (md 4 m)
def valR (a : Nat → Nat → Nat) : Nat → Nat → Nat := fun e m => vR a e (dv 4 m) (md 4 m)

theorem dm (g t : Nat) (ht : t < 4) : md 4 (4 * g + t) = t ∧ dv 4 (4 * g + t) = g := md_unique ht rfl

theorem valC_at (c : Nat → Bool) (a : Nat → Nat → Nat) (e g t : Nat) (ht : t < 4) :
    valC c a e (4 * g + t) = vC c a e g t := by
  show vC c a e (dv 4 (4 * g + t)) (md 4 (4 * g + t)) = _
  rw [(dm g t ht).1, (dm g t ht).2]

theorem valR_at (a : Nat → Nat → Nat) (e g t : Nat) (ht : t < 4) : valR a e (4 * g + t) = vR a e g t := by
  show vR a e (dv 4 (4 * g + t)) (md 4 (4 * g + t)) = _
  rw [(dm g t ht).1, (dm g t ht).2]

theorem h0 : 0 < 4 := Nat.succ_pos 3
theorem h1 : 1 < 4 := Nat.succ_lt_succ (Nat.succ_pos 2)
theorem h2 : 2 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1))
theorem h3 : 3 < 4 := Nat.lt_succ_self 3

theorem lsum_congr (w w' : Nat → Nat → Nat) (m m' : Nat) (h : ∀ e, w e m = w' e m') :
    ∀ L : List Nat, lsum w m L = lsum w' m' L
  | [] => rfl
  | e :: L => by
    show w e m + lsum w m L = w' e m' + lsum w' m' L
    rw [h e, lsum_congr w w' m m' h L]

theorem xk_congr2 (G : Nat → Nat → Bool) (x y : Nat → C4) :
    ∀ k, (∀ i, i < k → kq (G i) (x i) = kq (G i) (y i)) → xk G k x = xk G k y
  | 0, _ => rfl
  | k + 1, h => by
    show xor (kq (G k) (x k)) (xk G k x) = xor (kq (G k) (y k)) (xk G k y)
    rw [h k (Nat.lt_succ_self k), xk_congr2 G x y k (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem allG_of (P : Nat → Bool) : ∀ r, (∀ g, g < r → P g = true) → allG r P = true
  | 0, _ => rfl
  | r + 1, h => by
    show (allG r P && P r) = true
    rw [allG_of P r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]; rfl

theorem ne0 {x : Nat} (h : Nat.beq x 0 = false) (hx : x = 0) : False := by
  rw [hx] at h; exact Bool.noConfusion h

theorem nz_mem (a : Nat → Nat → Nat) (i j n r e : Nat) (hu : inU a i j n r e = true) (g : Nat) (hg : g < r)
    (hc : cp a i j g = true) : Nat.beq (a g e) 0 = false := by
  have hu' : (Nat.blt e n && allG r (fun g => !cp a i j g || !Nat.beq (a g e) 0)) = true := hu
  cases ha : allG r (fun g => !cp a i j g || !Nat.beq (a g e) 0)
  · rw [ha] at hu'; revert hu'; cases Nat.blt e n <;> intro hu' <;> exact Bool.noConfusion hu'
  · have q := allG_get _ r ha g hg
    revert q; show (!cp a i j g || !Nat.beq (a g e) 0) = true → _
    rw [hc]
    cases Nat.beq (a g e) 0
    · intro _; rfl
    · intro q; exact Bool.noConfusion q

theorem lt_of_inU (a : Nat → Nat → Nat) (i j n r e : Nat) (hu : inU a i j n r e = true) : e < n := by
  have hu' : (Nat.blt e n && allG r (fun g => !cp a i j g || !Nat.beq (a g e) 0)) = true := hu
  cases hb : Nat.blt e n
  · rw [hb] at hu'; exact Bool.noConfusion hu'
  · exact Nat.le_of_ble_eq_true hb

theorem pair_inU (a : Nat → Nat → Nat) (i j n r : Nat) (hi : i < n) (hj : j < n) :
    inU a i j n r i = true ∧ inU a i j n r j = true := by
  refine ⟨?_, ?_⟩
  · show (Nat.blt i n && allG r _) = true
    have hb : Nat.blt i n = true := Nat.ble_eq_true_of_le hi
    rw [hb, allG_of _ r (fun g _ => by
      show (!(!(Nat.beq (a g i) 0) && !(Nat.beq (a g j) 0)) || !Nat.beq (a g i) 0) = true
      cases Nat.beq (a g i) 0 <;> cases Nat.beq (a g j) 0 <;> rfl)]; rfl
  · show (Nat.blt j n && allG r _) = true
    have hb : Nat.blt j n = true := Nat.ble_eq_true_of_le hj
    rw [hb, allG_of _ r (fun g _ => by
      show (!(!(Nat.beq (a g i) 0) && !(Nat.beq (a g j) 0)) || !Nat.beq (a g j) 0) = true
      cases Nat.beq (a g i) 0 <;> cases Nat.beq (a g j) 0 <;> rfl)]; rfl

theorem s_pos (a : Nat → Nat → Nat) (c : Nat → Bool) (e g : Nat)
    (hw : a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (hnz : c g = true → Nat.beq (a g e) 0 = false) :
    1 ≤ vC c a e g 0 + vC c a e g 1 + vC c a e g 2 + vC c a e g 3 := by
  unfold vC
  cases hc : c g
  · exact Nat.le_of_ble_eq_true rfl
  · have hz := hnz hc
    rcases hw with q | q | q | q | q <;> rw [q] <;> rw [q] at hz
    · exact Bool.noConfusion hz
    all_goals exact Nat.le_of_ble_eq_true rfl

theorem nz_pair_i (a : Nat → Nat → Nat) (i j g : Nat) (hc : cp a i j g = true) : Nat.beq (a g i) 0 = false := by
  revert hc
  show (!(Nat.beq (a g i) 0) && !(Nat.beq (a g j) 0)) = true → _
  cases Nat.beq (a g i) 0 <;> cases Nat.beq (a g j) 0 <;> intro hc <;> first | rfl | exact Bool.noConfusion hc

theorem nz_pair_j (a : Nat → Nat → Nat) (i j g : Nat) (hc : cp a i j g = true) : Nat.beq (a g j) 0 = false := by
  revert hc
  show (!(Nat.beq (a g i) 0) && !(Nat.beq (a g j) 0)) = true → _
  cases Nat.beq (a g i) 0 <;> cases Nat.beq (a g j) 0 <;> intro hc <;> first | rfl | exact Bool.noConfusion hc

/-- The pair point has Nof at least 2 in every gate. -/
theorem nq_pair (a : Nat → Nat → Nat) (i j : Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (g : Nat) :
    2 ≤ nq (ptL (valC (cp a i j) a) [i, j] g) := by
  have si := s_pos a (cp a i j) i g (hw g i) (nz_pair_i a i j g)
  have sj := s_pos a (cp a i j) j g (hw g j) (nz_pair_j a i j g)
  let c := cp a i j
  have e0 : ∀ e, valC c a e (4 * g) = vC c a e g 0 := fun e => valC_at c a e g 0 h0
  have e1 : ∀ e, valC c a e (4 * g + 1) = vC c a e g 1 := fun e => valC_at c a e g 1 h1
  have e2 : ∀ e, valC c a e (4 * g + 2) = vC c a e g 2 := fun e => valC_at c a e g 2 h2
  have e3 : ∀ e, valC c a e (4 * g + 3) = vC c a e g 3 := fun e => valC_at c a e g 3 h3
  have hs : (valC c a i (4 * g) + (valC c a j (4 * g) + 0)) + (valC c a i (4 * g + 1) + (valC c a j (4 * g + 1) + 0)) +
      (valC c a i (4 * g + 2) + (valC c a j (4 * g + 2) + 0)) + (valC c a i (4 * g + 3) + (valC c a j (4 * g + 3) + 0)) =
      (vC c a i g 0 + vC c a i g 1 + vC c a i g 2 + vC c a i g 3) + (vC c a j g 0 + vC c a j g 1 + vC c a j g 2 + vC c a j g 3) := by
    rw [e0, e0, e1, e1, e2, e2, e3, e3]
    generalize vC c a i g 0 = x0; generalize vC c a i g 1 = x1; generalize vC c a i g 2 = x2
    generalize vC c a i g 3 = x3; generalize vC c a j g 0 = y0; generalize vC c a j g 1 = y1
    generalize vC c a j g 2 = y2; generalize vC c a j g 3 = y3
    lib_nat
  have hle := sum_le_nof (valC c a i (4 * g) + (valC c a j (4 * g) + 0)) (valC c a i (4 * g + 1) + (valC c a j (4 * g + 1) + 0))
    (valC c a i (4 * g + 2) + (valC c a j (4 * g + 2) + 0)) (valC c a i (4 * g + 3) + (valC c a j (4 * g + 3) + 0))
  rw [hs] at hle
  exact Nat.le_trans (Nat.add_le_add si sj) hle

theorem pt_eq (a : Nat → Nat → Nat) (c : Nat → Bool) (e g t : Nat) (ht : t < 4) (hc : c g = true) :
    valR a e (4 * g + t) = valC c a e (4 * g + t) := by
  rw [valR_at a e g t ht, valC_at c a e g t ht]
  unfold vC; rw [hc]; rfl

/-- **Pair cap for circuits computing the second count bit (W65').** -/
theorem b2_pair_cap (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n)
    (col : Nat → Nat) (hcolA : ∀ e e', col e = col e' → ∀ g, a g e = a g e')
    (l : List Nat) (hlU : ∀ e, e ∈ l → inU a i j n r e = true) (hpl : ∀ q, cnt q (app [i, j] l) ≤ 1) :
    ∃ (bs : List (List Nat)) (Q : List Nat), (∀ cc, lsum (ic col cc) 0 Q ≤ 2) ∧ len l = 3 * len bs + len Q ∧
      len bs ≤ 1 := by
  let c := cp a i j
  let G : Nat → Nat → Bool := fun g => cond (c g) (fun v => h g (md 6 v)) (fun _ => false)
  have hG : ∀ g, Per6 (G g) := fun g => by
    show Per6 (cond (c g) (fun v => h g (md 6 v)) (fun _ => false))
    cases c g
    · exact fun _ => rfl
    · exact per6_md (h g)
  have hcol : ∀ e e', col e = col e' → ∀ g, wt (valC c a) e g = wt (valC c a) e' g := fun e e' hce g => by
    have pm : ∀ m, valC c a e m = valC c a e' m := fun m => by
      show vC c a e (dv 4 m) (md 4 m) = vC c a e' (dv 4 m) (md 4 m)
      unfold vC; rw [hcolA e e' hce (dv 4 m)]
    show 2 * valC c a e (4 * g) + 4 * valC c a e (4 * g + 1) + 8 * valC c a e (4 * g + 2) + 7 * valC c a e (4 * g + 3) =
      2 * valC c a e' (4 * g) + 4 * valC c a e' (4 * g + 1) + 8 * valC c a e' (4 * g + 2) + 7 * valC c a e' (4 * g + 3)
    rw [pm (4 * g), pm (4 * g + 1), pm (4 * g + 2), pm (4 * g + 3)]
  have hvR : ∀ g e, valR a e (4 * g) = cond (Nat.beq (a g e) 1) 1 0 ∧ valR a e (4 * g + 1) = cond (Nat.beq (a g e) 2) 1 0 ∧
      valR a e (4 * g + 2) = cond (Nat.beq (a g e) 4) 1 0 ∧ valR a e (4 * g + 3) = cond (Nat.beq (a g e) 5) 1 0 :=
    fun g e => ⟨valR_at a e g 0 h0, valR_at a e g 1 h1, valR_at a e g 2 h2, valR_at a e g 3 h3⟩
  have hcoef : ∀ M : List Nat, (∀ e, e ∈ app [i, j] M → inU a i j n r e = true) →
      (∀ q, lsum (ic (fun e => e) q) 0 (app [i, j] M) ≤ 1) →
      nd (app [i, j] M) = true ∧ (∀ x, memB (app [i, j] M) x = true → x < n) ∧
      subXL (app [i, j] M) (fun y => b2f (cntB y n)) (fun _ => false) = xk G r (fun g => ptL (valC c a) (app [i, j] M) g) :=
    fun M hU hcnt => by
      have hnd : nd (app [i, j] M) = true := nd_of_cnt _ hcnt
      have hlt : ∀ x, memB (app [i, j] M) x = true → x < n :=
        fun x hx => lt_of_inU a i j n r x (hU x (mem_of_memB x _ hx))
      refine ⟨hnd, hlt, ?_⟩
      refine Eq.trans (subXL_congr _ _ (LibAccSubXorTop.xsF (fun g y => h g (md 6 (sw (a g) y n))) r) _
        (fun y _ => (hC y).symm)) ?_
      refine Eq.trans (subXL_xs _ _ _ r) ?_
      refine Eq.trans (circ_coef h a n _ hnd hlt c (valR a) hvR r ?_ ?_) ?_
      · intro g hg hc x hx
        have hz := nz_mem a i j n r x (hU x hx) g hg hc
        rcases hw g x with q | q | q | q | q
        · exact absurd q (fun e => ne0 hz e)
        · exact Or.inl q
        · exact Or.inr (Or.inl q)
        · exact Or.inr (Or.inr (Or.inl q))
        · exact Or.inr (Or.inr (Or.inr q))
      · intro g _ hc
        revert hc
        show (!(Nat.beq (a g i) 0) && !(Nat.beq (a g j) 0)) = false → _
        cases hbi : Nat.beq (a g i) 0
        · cases hbj : Nat.beq (a g j) 0
          · intro hc; exact Bool.noConfusion hc
          · intro _; exact ⟨j, List.Mem.tail _ (List.Mem.head _), LibMod.beq_true hbj⟩
        · intro _; exact ⟨i, List.Mem.head _, LibMod.beq_true hbi⟩
      · refine xk_congr2 G _ _ r (fun g _ => ?_)
        show kq (cond (c g) (fun v => h g (md 6 v)) (fun _ => false)) (ptL (valR a) (app [i, j] M) g) =
          kq (cond (c g) (fun v => h g (md 6 v)) (fun _ => false)) (ptL (valC c a) (app [i, j] M) g)
        cases hc : c g
        · show kap (fun _ => false) _ _ _ _ = kap (fun _ => false) _ _ _ _
          exact (pow_false (fun _ => false) (fun _ => rfl) _ _).trans (pow_false (fun _ => false) (fun _ => rfl) _ _).symm
        · have ept : ptL (valR a) (app [i, j] M) g = ptL (valC c a) (app [i, j] M) g := by
            show C4.mk (lsum (valR a) (4 * g) (app [i, j] M)) (lsum (valR a) (4 * g + 1) (app [i, j] M))
                (lsum (valR a) (4 * g + 2) (app [i, j] M)) (lsum (valR a) (4 * g + 3) (app [i, j] M)) =
              C4.mk (lsum (valC c a) (4 * g) (app [i, j] M)) (lsum (valC c a) (4 * g + 1) (app [i, j] M))
                (lsum (valC c a) (4 * g + 2) (app [i, j] M)) (lsum (valC c a) (4 * g + 3) (app [i, j] M))
            rw [lsum_congr (valR a) (valC c a) (4 * g) (4 * g) (fun e => pt_eq a c e g 0 h0 hc),
              lsum_congr (valR a) (valC c a) (4 * g + 1) (4 * g + 1) (fun e => pt_eq a c e g 1 h1 hc),
              lsum_congr (valR a) (valC c a) (4 * g + 2) (4 * g + 2) (fun e => pt_eq a c e g 2 h2 hc),
              lsum_congr (valR a) (valC c a) (4 * g + 3) (4 * g + 3) (fun e => pt_eq a c e g 3 h3 hc)]
          rw [ept]
  exact pair_cap3 G hG r (valC c a) col hcol (inU a i j n r) (fun L => subXL L (fun y => b2f (cntB y n)) (fun _ => false))
    (fun e => e) [i, j]
    (fun M hU hcnt => (hcoef M hU hcnt).2.2)
    (fun M hU hcnt h3' => by
      obtain ⟨hnd, hlt, _⟩ := hcoef M hU hcnt
      exact b2_big n _ hnd (by rw [← len_length]; exact h3') hlt _)
    (fun e he => by
      cases he with
      | head => exact (pair_inU a i j n r hi hj).1
      | tail _ he' =>
        cases he' with
        | head => exact (pair_inU a i j n r hi hj).2
        | tail _ he'' => cases he'')
    (b2_pair n i j hij hi hj) (fun g _ => nq_pair a i j hw g) l hlU hpl

end LibAccB2PairCap

#print axioms LibAccB2PairCap.tw
#print axioms LibAccB2PairCap.cp
#print axioms LibAccB2PairCap.inU
#print axioms LibAccB2PairCap.vC
#print axioms LibAccB2PairCap.vR
#print axioms LibAccB2PairCap.valC
#print axioms LibAccB2PairCap.valR
#print axioms LibAccB2PairCap.dm
#print axioms LibAccB2PairCap.valC_at
#print axioms LibAccB2PairCap.valR_at
#print axioms LibAccB2PairCap.lsum_congr
#print axioms LibAccB2PairCap.xk_congr2
#print axioms LibAccB2PairCap.allG_of
#print axioms LibAccB2PairCap.ne0
#print axioms LibAccB2PairCap.nz_mem
#print axioms LibAccB2PairCap.lt_of_inU
#print axioms LibAccB2PairCap.pair_inU
#print axioms LibAccB2PairCap.s_pos
#print axioms LibAccB2PairCap.nz_pair_i
#print axioms LibAccB2PairCap.nz_pair_j
#print axioms LibAccB2PairCap.nq_pair
#print axioms LibAccB2PairCap.pt_eq
#print axioms LibAccB2PairCap.b2_pair_cap

#print axioms LibAccB2PairCap.h0
#print axioms LibAccB2PairCap.h1
#print axioms LibAccB2PairCap.h2
#print axioms LibAccB2PairCap.h3
