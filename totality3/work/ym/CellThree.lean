/-
  ym/CellThree — T45, CL1-b3 (Band0, region of BandP, step 47m-15bz): the comparison of ym/CellFit when the doubled box has three variables less than two boxes.
  With three numbers for each link off one tree a box of V sites has 9 V + 3 variables, so that the doubled box has 2 · (9 V + 3) − 3.  ym/CellFit is for two less.
    wi_cg    the weight sees the pivots and shifts below n
    pad      one more variable, the outer one, with the pivot q₁ and the shift 0, multiplies the grid sum by at most N
    cell     **the comparison for b' + 3 = 2 b and q₁ ≥ 1: m P² ≤ (2 N² q₁) (L q₁) N R**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellFit
import ym.SumWei

namespace CellThree

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open BoxPiv (pick pick_t pick_f)
open PivAdd (PD pd ok zc)
open CellDbl (pvs)
open PivOne (Sq gq gq_nn)
open PivGau (Vn JJ jj_mo jj_sc)
open PivGrid (J1 Wi wi_nn mo sc)
open CellFit (gq_1 sq_N)

section
variable (i : Q) (i0 : ratO.le ratR.zero i) (M : Nat) (h c : Q)

theorem wi_cg (p p' : Nat → Q) (a a' : (n : Nat) → Vn Nat n → Q) : ∀ n, (∀ k, k < n → p k = p' k) → (∀ k, k < n → ∀ r, a k r = a' k r) → ∀ z, Wi i M h c p a n z = Wi i M h c p' a' n z
  | 0, _, _, _ => rfl
  | n + 1, H, H', z => by
    show ratR.mul (Wi i M h c p a n z.2) (gq i M (p n) (ratR.add (ratR.add (a n z.2) c) (ratR.mul (cN ratR z.1) h))) = ratR.mul (Wi i M h c p' a' n z.2) (gq i M (p' n) (ratR.add (ratR.add (a' n z.2) c) (ratR.mul (cN ratR z.1) h)))
    rw [wi_cg p p' a a' n (fun k hk => H k (Nat.lt_succ_of_lt hk)) (fun k hk => H' k (Nat.lt_succ_of_lt hk)) z.2, H n (Nat.lt_succ_self n), H' n (Nat.lt_succ_self n)]

/-- the shift with one variable more -/
def ap (b : Nat) (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (r : Vn Nat n) : Q := pick ratR.zero (a n r) (Nat.decEq n b)

theorem ap_t (b : Nat) (a : (n : Nat) → Vn Nat n → Q) (r : Vn Nat b) : ap b a b r = ratR.zero := pick_t _ _ rfl _
theorem ap_f (b : Nat) (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (hn : n < b) (r : Vn Nat n) : ap b a n r = a n r := pick_f _ _ (fun g : n = b => absurd hn (g ▸ Nat.lt_irrefl n)) _

/-- the pivot data with one variable more -/
def dp (b : Nat) (D : PD b) (q : Q) : PD (b + 1) := ((q, zc b), D)

theorem dp_t (b : Nat) (D : PD b) (q : Q) : pvs (b + 1) (dp b D q) b = q := pick_t _ _ rfl _
theorem dp_f (b : Nat) (D : PD b) (q : Q) (k : Nat) (hk : k < b) : pvs (b + 1) (dp b D q) k = pvs b D k := pick_f _ _ (fun g : k = b => absurd hk (g ▸ Nat.lt_irrefl k)) _

theorem wi_dp (b : Nat) (D : PD b) (q : Q) (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (hn : n ≤ b) (z : Vn Nat n) : Wi i M h c (pvs (b + 1) (dp b D q)) (ap b a) n z = Wi i M h c (pvs b D) a n z :=
  wi_cg i M h c _ _ _ _ n (fun k hk => dp_f b D q k (Nat.lt_of_lt_of_le hk hn)) (fun k hk r => ap_f b a k (Nat.lt_of_lt_of_le hk hn) r) z

include i0 in
/-- **one more variable** -/
theorem pad (b N : Nat) (D : PD b) (q : Q) (q0 : ratO.le ratR.zero q) (a : (n : Nat) → Vn Nat n → Q) :
    ratO.le (JJ (J1 N) (b + 1) (Wi i M h c (pvs (b + 1) (dp b D q)) (ap b a) (b + 1))) (ratR.mul (cN ratR N) (JJ (J1 N) b (Wi i M h c (pvs b D) a b))) := by
  rw [← jj_sc (J1 N) (mo N) (sc N)]
  refine jj_mo (J1 N) (mo N) b _ _ (fun r => ?_)
  have e : ∀ x : Nat, Wi i M h c (pvs (b + 1) (dp b D q)) (ap b a) (b + 1) (x, r) = ratR.mul (Wi i M h c (pvs b D) a b r) (gq i M q (ratR.add (ratR.add ratR.zero c) (ratR.mul (cN ratR x) h))) := fun x => by
    show ratR.mul (Wi i M h c (pvs (b + 1) (dp b D q)) (ap b a) b r) (gq i M (pvs (b + 1) (dp b D q) b) (ratR.add (ratR.add (ap b a b r) c) (ratR.mul (cN ratR x) h))) = _
    rw [wi_dp i M h c b D q a b (Nat.le_refl b) r, dp_t, ap_t]
  have w := wi_nn i M h c (pvs b D) a b r
  have t1 : ratO.le (J1 N (fun x => Wi i M h c (pvs (b + 1) (dp b D q)) (ap b a) (b + 1) (x, r))) (J1 N (fun x => ratR.mul (Wi i M h c (pvs b D) a b r) (gq i M q (ratR.add (ratR.add ratR.zero c) (ratR.mul (cN ratR x) h))))) :=
    mo N _ _ (fun x => R2aAbs.leq ratR ratO _ _ (e x))
  rw [sc] at t1
  have t2 : ratO.le (J1 N (fun x => gq i M q (ratR.add (ratR.add ratR.zero c) (ratR.mul (cN ratR x) h)))) (cN ratR N) := sq_N i i0 M h q (ratR.add ratR.zero c) q0 N
  exact ratO.le_trans _ _ _ t1 (ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ w t2) (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)))
end

section
variable (R : Q) (Rp : Pos ratR ratO R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

include Rp i0 hi in
/-- **the two boxes, three variables less** -/
theorem cell (b b2 : Nat) (e : b2 + 3 = b + b) (D : PD b) (D2 : PD b2) (hD : ok b D) (hD2 : ok b2 D2) (q0 q1 : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le q0 q1) (r1 : ratO.le ratR.one q1)
    (B1 : ∀ k, k < b → ratO.le q0 (pvs b D k) ∧ ratO.le (pvs b D k) q1) (B2 : ∀ k, k < b2 → ratO.le q0 (pvs b2 D2 k) ∧ ratO.le (pvs b2 D2 k) q1)
    (m L : Q) (L0 : ratO.le ratR.zero L) (h4 : ratO.le (ratR.mul (ratR.mul m m) (pd b2 D2)) (ratR.mul (ratR.mul L L) (ratR.mul (pd b D) (pd b D)))) (h1 : Q) (ph : Pos ratR ratO h1) :
    ∃ h X, Pos ratR ratO h ∧ ratO.le h h1 ∧ ratO.le ratR.zero X ∧ ∀ (c : Q) (N : Nat), ratO.le c (ratR.neg X) → ratO.le X (ratR.add c (ratR.mul (cN ratR N) h)) →
      ∀ (a a2 : (n : Nat) → Vn Nat n → Q),
        (∀ k, k < b2 → ∀ r : Vn Nat k, Wi i M h c (pvs b2 D2) a2 k r = ratR.zero ∨ (ratO.le (ratR.add (a2 k r) c) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (a2 k r) c) (ratR.mul (cN ratR N) h)))) →
        ratO.le (ratR.mul m (ratR.mul (JJ (J1 N) b (Wi i M h c (pvs b D) a b)) (JJ (J1 N) b (Wi i M h c (pvs b D) a b))))
          (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) q1)) (ratR.mul L q1)) (ratR.mul (cN ratR N) (JJ (J1 N) b2 (Wi i M h c (pvs b2 D2) a2 b2)))) := by
  have q10 : ratO.le ratR.zero q1 := ratO.le_trans _ _ _ PivFit.o1 r1
  have pq : Pos ratR ratO q1 := HomPos.pos_ge _ r1
  have p2 := (GaugeLow.pd_pos b2 D2 hD2).1
  have h4' : ratO.le (ratR.mul (ratR.mul m m) (pd (b2 + 1) (dp b2 D2 q1))) (ratR.mul (ratR.mul (ratR.mul L q1) (ratR.mul L q1)) (ratR.mul (pd b D) (pd b D))) := by
    show ratO.le (ratR.mul (ratR.mul m m) (ratR.mul q1 (pd b2 D2))) _
    generalize pd b2 D2 = u at h4 p2 ⊢
    generalize pd b D = w at h4 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ q10 (to_sub ratR ratO _ _ h4)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ q10 (to_sub ratR ratO _ _ r1)) (TwistGap.sq0 ratR ratO (ratR.mul L w)))) ?_
    lib_ring
  obtain ⟨h, X, a1, a2', a3, K⟩ := CellFit.cell R Rp i i0 hi M b (b2 + 1) e D (dp b2 D2 q1) hD ⟨pq, hD2⟩ q0 q1 p0 p1 B1 (fun k hk => by
    cases Nat.lt_or_ge k b2 with
    | inl l =>
      rw [dp_f b2 D2 q1 k l]
      exact B2 k l
    | inr l =>
      have ek : k = b2 := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      rw [ek, dp_t]
      exact ⟨p1, ratO.le_refl _⟩) m (ratR.mul L q1) (ratO.mul_nonneg _ _ L0 q10) h4' h1 ph
  refine ⟨h, X, a1, a2', a3, fun c N c1 c2 a a2 C => ?_⟩
  have t := K c N c1 c2 a (ap b2 a2) (fun k hk r => by
    cases Nat.lt_or_ge k b2 with
    | inl l =>
      rw [wi_dp i M h c b2 D2 q1 a2 k (Nat.le_of_lt l) r, ap_f b2 a2 k l r]
      exact C k l r
    | inr l =>
      have ek : k = b2 := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      subst ek
      rw [ap_t, ratR.zero_add]
      exact Or.inr ⟨c1, c2⟩)
  refine ratO.le_trans _ _ _ t (ExpProdTail.mul_le_l ratR ratO _ ?_ (pad i i0 M h c b2 N D2 q1 q10 a2))
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ PivFit.o1 PivFit.o1) (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO _) q10)) (ratO.mul_nonneg _ _ L0 q10)
end

end CellThree
#print axioms CellThree.wi_cg
#print axioms CellThree.ap_t
#print axioms CellThree.ap_f
#print axioms CellThree.dp_t
#print axioms CellThree.dp_f
#print axioms CellThree.wi_dp
#print axioms CellThree.pad
#print axioms CellThree.cell
