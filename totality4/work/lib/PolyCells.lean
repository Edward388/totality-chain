/-
  lib/PolyCells.lean — T46 shared library: positivity certificates for polynomials on cells, by splitting the
  coefficients into a nonnegative part and a nonpositive part (both monotone on x ≥ 0).
    pw_mono       0 ≤ x ≤ y  ⇒  x^i ≤ y^i
    pval, pval_mono   p(x) = Σ_(i<N) c_i x^i;  c_i ≥ 0, 0 ≤ x ≤ y  ⇒  p(x) ≤ p(y)
    split_lo      0 ≤ l ≤ x ≤ h  ⇒  P⁺(x) − P⁻(x) ≥ P⁺(l) − P⁻(h)
    cells_nn      0 ≤ b_i and P⁺(b_i) − P⁻(b_(i+1)) ≥ 0 for all i ≤ n  ⇒  P⁺ − P⁻ ≥ 0 on [b_0, b_(n+1)]
    chk, chk_sound    over Q: a Boolean check of the cell inequalities (nnQ) implies P⁺ − P⁻ ≥ 0 on [b_0, b_(n+1)]
    ex_quad       1 − x + x^2 ≥ 0 on [0, 2] (breakpoints 0, 1/2, 1, 3/2, 2; checked by rfl)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingCells
import lib.ORingShrink

namespace LibPolyCells
open DetChain YMChain LibORingBnd LibORingGeo LibRing

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_mono {x y : R} (h0 : O.le K.zero x) (hxy : O.le x y) (h01 : O.le K.zero K.one) :
    ∀ i, O.le (LibRing.pw K x i) (LibRing.pw K y i)
  | 0 => O.le_refl _
  | i + 1 => LibORingShrink.mul_mono K O (pow_nn K O x h0 h01 i) h0 (pw_mono h0 hxy h01 i) hxy

/-- p(x) = Σ_(i<N) c_i x^i. -/
def pval (c : Nat → R) (x : R) (N : Nat) : R := sN K (fun i => K.mul (c i) (LibRing.pw K x i)) N

theorem pval_mono (c : Nat → R) (hc : ∀ i, O.le K.zero (c i)) {x y : R} (h0 : O.le K.zero x) (hxy : O.le x y)
    (h01 : O.le K.zero K.one) : ∀ N, O.le (pval K c x N) (pval K c y N)
  | 0 => O.le_refl _
  | N + 1 => by
    show O.le (K.add (pval K c x N) (K.mul (c N) (LibRing.pw K x N))) (K.add (pval K c y N) (K.mul (c N) (LibRing.pw K y N)))
    exact O.add_le_add _ _ _ _ (pval_mono c hc h0 hxy h01 N)
      (le_congr K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ (pw_mono K O h0 hxy h01 N) (hc N)))

/-- **Lower bound on a cell.** -/
theorem split_lo (pc nc : Nat → R) (hp : ∀ i, O.le K.zero (pc i)) (hn : ∀ i, O.le K.zero (nc i)) (N : Nat)
    {l x h : R} (hl : O.le K.zero l) (hlx : O.le l x) (hxh : O.le x h) (h01 : O.le K.zero K.one) :
    O.le (K.add (pval K pc l N) (K.neg (pval K nc h N))) (K.add (pval K pc x N) (K.neg (pval K nc x N))) :=
  O.add_le_add _ _ _ _ (pval_mono K O pc hp hl hlx h01 N)
    (le_neg K O (pval_mono K O nc hn (O.le_trans _ _ _ hl hlx) hxh h01 N))

/-- **Cell certificate.** -/
theorem cells_nn (pc nc : Nat → R) (hp : ∀ i, O.le K.zero (pc i)) (hn : ∀ i, O.le K.zero (nc i)) (N : Nat)
    (b : Nat → R) (n : Nat) (hb : ∀ i, i ≤ n → O.le K.zero (b i))
    (hc : ∀ i, i ≤ n → O.le K.zero (K.add (pval K pc (b i) N) (K.neg (pval K nc (b (i + 1)) N)))) (h01 : O.le K.zero K.one) :
    ∀ x, O.le (b 0) x → O.le x (b (n + 1)) → O.le K.zero (K.add (pval K pc x N) (K.neg (pval K nc x N))) :=
  LibORingCells.cover_cells K O b n _ (fun i hi _ h0 h1 =>
    O.le_trans _ _ _ (hc i hi) (split_lo K O pc nc hp hn N (hb i hi) h0 h1 h01))
end

open LibRat LibRatORing LibLDLCheck

theorem andl : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem andr : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

/-- one cell check: 0 ≤ b_i and P⁺(b_i) − P⁻(b_(i+1)) ≥ 0. -/
def cellc (pc nc : Nat → Q) (N : Nat) (b : Nat → Q) (i : Nat) : Bool :=
  nnQ (b i) && nnQ (ratR.add (pval ratR pc (b i) N) (ratR.neg (pval ratR nc (b (i + 1)) N)))

/-- all cells i ≤ n. -/
def chk (pc nc : Nat → Q) (N : Nat) (b : Nat → Q) : Nat → Bool
  | 0 => cellc pc nc N b 0
  | n + 1 => chk pc nc N b n && cellc pc nc N b (n + 1)

theorem chk_all (pc nc : Nat → Q) (N : Nat) (b : Nat → Q) : ∀ n, chk pc nc N b n = true → ∀ i, i ≤ n → cellc pc nc N b i = true
  | 0, h, i, hi => by
    match i, hi with
    | 0, _ => exact h
    | _ + 1, hi => exact absurd hi (Nat.not_succ_le_zero _)
  | n + 1, h, i, hi => by
    match Nat.le.dest hi with
    | ⟨0, e⟩ =>
      have : i = n + 1 := e
      rw [this]; exact andr _ _ h
    | ⟨k + 1, e⟩ =>
      have hi' : i ≤ n := Nat.le.intro (Nat.succ.inj (show (i + k) + 1 = n + 1 from e))
      exact chk_all pc nc N b n (andl _ _ h) i hi'

/-- **Computational positivity certificate over Q.** -/
theorem chk_sound (pc nc : Nat → Q) (hp : ∀ i, ratO.le ratR.zero (pc i)) (hn : ∀ i, ratO.le ratR.zero (nc i)) (N : Nat)
    (b : Nat → Q) (n : Nat) (h : chk pc nc N b n = true) :
    ∀ x, ratO.le (b 0) x → ratO.le x (b (n + 1)) → ratO.le ratR.zero (ratR.add (pval ratR pc x N) (ratR.neg (pval ratR nc x N))) :=
  cells_nn ratR ratO pc nc hp hn N b n
    (fun i hi => nnQ_sound _ (andl _ _ (chk_all pc nc N b n h i hi)))
    (fun i hi => nnQ_sound _ (andr _ _ (chk_all pc nc N b n h i hi))) LibQBnd.q01

/-- coefficients of 1 + x^2 and of x. -/
def qp : Nat → Q
  | 0 => ratR.one
  | 2 => ratR.one
  | _ => ratR.zero
def qn : Nat → Q
  | 1 => ratR.one
  | _ => ratR.zero
def qb : Nat → Q
  | 0 => ratR.zero
  | 1 => mkQ 1 1
  | 2 => ratR.one
  | 3 => mkQ 3 1
  | _ => mkQ 2 0

theorem qp_nn : ∀ i, ratO.le ratR.zero (qp i)
  | 0 => LibQBnd.q01
  | 1 => ratO.le_refl _
  | 2 => LibQBnd.q01
  | _ + 3 => ratO.le_refl _

theorem qn_nn : ∀ i, ratO.le ratR.zero (qn i)
  | 0 => ratO.le_refl _
  | 1 => LibQBnd.q01
  | _ + 2 => ratO.le_refl _

/-- **Example: 1 − x + x^2 ≥ 0 on [0, 2].** -/
theorem ex_quad : ∀ x, ratO.le ratR.zero x → ratO.le x (mkQ 2 0) →
    ratO.le ratR.zero (ratR.add (pval ratR qp x 3) (ratR.neg (pval ratR qn x 3))) :=
  chk_sound qp qn qp_nn qn_nn 3 qb 3 rfl

end LibPolyCells

#print axioms LibPolyCells.pw_mono
#print axioms LibPolyCells.pval_mono
#print axioms LibPolyCells.split_lo
#print axioms LibPolyCells.cells_nn
#print axioms LibPolyCells.chk_all
#print axioms LibPolyCells.chk_sound
#print axioms LibPolyCells.ex_quad

#print axioms LibPolyCells.andl
#print axioms LibPolyCells.andr
#print axioms LibPolyCells.qp_nn
#print axioms LibPolyCells.qn_nn
