/-
  lib/PolyCells2.lean — T46 shared library: positivity certificates for polynomials in two variables on rectangle
  cells, by splitting the coefficients into nonnegative and nonpositive parts (monotone in both variables on x, y ≥ 0).
    pval2, pval2_mono   p(x, y) = Σ_(i<N) Σ_(j<M) c_ij x^i y^j;  c_ij ≥ 0, 0 ≤ x ≤ x', 0 ≤ y ≤ y'  ⇒  p(x, y) ≤ p(x', y')
    split_lo2     on [l1, h1] × [l2, h2] with l1, l2 ≥ 0:  P⁺(x, y) − P⁻(x, y) ≥ P⁺(l1, l2) − P⁻(h1, h2)
    cells_nn2     cell inequalities on a grid  ⇒  P⁺ − P⁻ ≥ 0 on [b_0, b_(n+1)] × [c_0, c_(m+1)]
    chk2, chk2_sound   Boolean check over Q (nnQ)
    ex_quad2      1 + x^2 + y^2 − x y ≥ 0 on [0, 1]^2 (grid 0, 1/2, 1; checked by rfl)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyCells

namespace LibPolyCells2
open DetChain YMChain LibORingBnd LibORingGeo LibRing LibPolyCells

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- p(x, y) = Σ_(i<N) Σ_(j<M) c_ij x^i y^j. -/
def pval2 (c : Nat → Nat → R) (x y : R) (N M : Nat) : R :=
  sN K (fun i => K.mul (pval K (c i) y M) (LibRing.pw K x i)) N

theorem pval_nn (c : Nat → R) (hc : ∀ i, O.le K.zero (c i)) {y : R} (hy : O.le K.zero y) (h01 : O.le K.zero K.one) :
    ∀ M, O.le K.zero (pval K c y M)
  | 0 => O.le_refl _
  | M + 1 => by
    show O.le K.zero (K.add (pval K c y M) (K.mul (c M) (LibRing.pw K y M)))
    exact le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (pval_nn c hc hy h01 M) (O.mul_nonneg _ _ (hc M) (pow_nn K O y hy h01 M)))

theorem pval2_mono (c : Nat → Nat → R) (hc : ∀ i j, O.le K.zero (c i j)) {x x' y y' : R} (hx : O.le K.zero x) (hxx : O.le x x')
    (hy : O.le K.zero y) (hyy : O.le y y') (h01 : O.le K.zero K.one) (M : Nat) :
    ∀ N, O.le (pval2 K c x y N M) (pval2 K c x' y' N M)
  | 0 => O.le_refl _
  | N + 1 => by
    show O.le (K.add (pval2 K c x y N M) (K.mul (pval K (c N) y M) (LibRing.pw K x N)))
      (K.add (pval2 K c x' y' N M) (K.mul (pval K (c N) y' M) (LibRing.pw K x' N)))
    exact O.add_le_add _ _ _ _ (pval2_mono c hc hx hxx hy hyy h01 M N)
      (LibORingShrink.mul_mono K O (pval_nn K O (c N) (hc N) hy h01 M) (pow_nn K O x hx h01 N)
        (pval_mono K O (c N) (hc N) hy hyy h01 M) (pw_mono K O hx hxx h01 N))

/-- **Lower bound on a rectangle cell.** -/
theorem split_lo2 (pc nc : Nat → Nat → R) (hp : ∀ i j, O.le K.zero (pc i j)) (hn : ∀ i j, O.le K.zero (nc i j)) (N M : Nat)
    {l1 h1 l2 h2 x y : R} (hl1 : O.le K.zero l1) (hl2 : O.le K.zero l2) (hx0 : O.le l1 x) (hx1 : O.le x h1)
    (hy0 : O.le l2 y) (hy1 : O.le y h2) (h01 : O.le K.zero K.one) :
    O.le (K.add (pval2 K pc l1 l2 N M) (K.neg (pval2 K nc h1 h2 N M))) (K.add (pval2 K pc x y N M) (K.neg (pval2 K nc x y N M))) :=
  O.add_le_add _ _ _ _ (pval2_mono K O pc hp hl1 hx0 hl2 hy0 h01 M N)
    (le_neg K O (pval2_mono K O nc hn (O.le_trans _ _ _ hl1 hx0) hx1 (O.le_trans _ _ _ hl2 hy0) hy1 h01 M N))

/-- **Grid certificate.** -/
theorem cells_nn2 (pc nc : Nat → Nat → R) (hp : ∀ i j, O.le K.zero (pc i j)) (hn : ∀ i j, O.le K.zero (nc i j)) (N M : Nat)
    (b c : Nat → R) (n m : Nat) (hb : ∀ i, i ≤ n → O.le K.zero (b i)) (hc0 : ∀ j, j ≤ m → O.le K.zero (c j))
    (hc : ∀ i j, i ≤ n → j ≤ m → O.le K.zero (K.add (pval2 K pc (b i) (c j) N M) (K.neg (pval2 K nc (b (i + 1)) (c (j + 1)) N M))))
    (h01 : O.le K.zero K.one) :
    ∀ x y, O.le (b 0) x → O.le x (b (n + 1)) → O.le (c 0) y → O.le y (c (m + 1)) →
      O.le K.zero (K.add (pval2 K pc x y N M) (K.neg (pval2 K nc x y N M))) :=
  LibORingCells.cover_rect K O b c n m _ (fun i j hi hj _ _ hx0 hx1 hy0 hy1 =>
    O.le_trans _ _ _ (hc i j hi hj) (split_lo2 K O pc nc hp hn N M (hb i hi) (hc0 j hj) hx0 hx1 hy0 hy1 h01))
end

open LibRat LibRatORing LibLDLCheck

/-- one rectangle cell check. -/
def cellc2 (pc nc : Nat → Nat → Q) (N M : Nat) (b c : Nat → Q) (i j : Nat) : Bool :=
  nnQ (b i) && nnQ (c j) && nnQ (ratR.add (pval2 ratR pc (b i) (c j) N M) (ratR.neg (pval2 ratR nc (b (i + 1)) (c (j + 1)) N M)))

/-- the row i: cells (i, j) for j ≤ m. -/
def rowc (pc nc : Nat → Nat → Q) (N M : Nat) (b c : Nat → Q) (i : Nat) : Nat → Bool
  | 0 => cellc2 pc nc N M b c i 0
  | m + 1 => rowc pc nc N M b c i m && cellc2 pc nc N M b c i (m + 1)

/-- all rows i ≤ n. -/
def chk2 (pc nc : Nat → Nat → Q) (N M : Nat) (b c : Nat → Q) (m : Nat) : Nat → Bool
  | 0 => rowc pc nc N M b c 0 m
  | n + 1 => chk2 pc nc N M b c m n && rowc pc nc N M b c (n + 1) m

theorem all_of (f : Nat → Bool) (g : Nat → Bool) (hg0 : g 0 = f 0) (hgs : ∀ n, g (n + 1) = (g n && f (n + 1))) :
    ∀ n, g n = true → ∀ i, i ≤ n → f i = true
  | 0, h, i, hi => by
    match i, hi with
    | 0, _ => rw [← hg0]; exact h
    | _ + 1, hi => exact absurd hi (Nat.not_succ_le_zero _)
  | n + 1, h, i, hi => by
    rw [hgs] at h
    match Nat.le.dest hi with
    | ⟨0, e⟩ =>
      have : i = n + 1 := e
      rw [this]; exact andr _ _ h
    | ⟨k + 1, e⟩ =>
      have hi' : i ≤ n := Nat.le.intro (Nat.succ.inj (show (i + k) + 1 = n + 1 from e))
      exact all_of f g hg0 hgs n (andl _ _ h) i hi'

/-- **Computational certificate in two variables over Q.** -/
theorem chk2_sound (pc nc : Nat → Nat → Q) (hp : ∀ i j, ratO.le ratR.zero (pc i j)) (hn : ∀ i j, ratO.le ratR.zero (nc i j))
    (N M : Nat) (b c : Nat → Q) (n m : Nat) (h : chk2 pc nc N M b c m n = true) :
    ∀ x y, ratO.le (b 0) x → ratO.le x (b (n + 1)) → ratO.le (c 0) y → ratO.le y (c (m + 1)) →
      ratO.le ratR.zero (ratR.add (pval2 ratR pc x y N M) (ratR.neg (pval2 ratR nc x y N M))) := by
  have hrow : ∀ i, i ≤ n → rowc pc nc N M b c i m = true :=
    all_of (fun i => rowc pc nc N M b c i m) (chk2 pc nc N M b c m) rfl (fun _ => rfl) n h
  have hcell : ∀ i j, i ≤ n → j ≤ m → cellc2 pc nc N M b c i j = true := fun i j hi hj =>
    all_of (fun j => cellc2 pc nc N M b c i j) (rowc pc nc N M b c i) rfl (fun _ => rfl) m (hrow i hi) j hj
  have hb : ∀ i, i ≤ n → ratO.le ratR.zero (b i) := fun i hi => by
    cases m with
    | zero => exact nnQ_sound _ (andl _ _ (andl _ _ (hcell i 0 hi (Nat.le_refl 0))))
    | succ m => exact nnQ_sound _ (andl _ _ (andl _ _ (hcell i 0 hi (Nat.zero_le _))))
  have hc0 : ∀ j, j ≤ m → ratO.le ratR.zero (c j) := fun j hj =>
    nnQ_sound _ (andr _ _ (andl _ _ (hcell 0 j (Nat.zero_le _) hj)))
  exact cells_nn2 ratR ratO pc nc hp hn N M b c n m hb hc0
    (fun i j hi hj => nnQ_sound _ (andr _ _ (hcell i j hi hj))) LibQBnd.q01

/-- 1 + x^2 + y^2 (as c_ij) and x y. -/
def ep : Nat → Nat → Q
  | 0, 0 => ratR.one
  | 2, 0 => ratR.one
  | 0, 2 => ratR.one
  | _, _ => ratR.zero
def en : Nat → Nat → Q
  | 1, 1 => ratR.one
  | _, _ => ratR.zero
def eg : Nat → Q
  | 0 => ratR.zero
  | 1 => mkQ 1 1
  | _ => ratR.one

theorem ep_nn (i j : Nat) : ratO.le ratR.zero (ep i j) :=
  match i, j with
  | 0, 0 => LibQBnd.q01
  | 2, 0 => LibQBnd.q01
  | 0, 2 => LibQBnd.q01
  | 0, 1 => ratO.le_refl _
  | 0, _ + 3 => ratO.le_refl _
  | 1, _ => ratO.le_refl _
  | 2, _ + 1 => ratO.le_refl _
  | _ + 3, _ => ratO.le_refl _

theorem en_nn (i j : Nat) : ratO.le ratR.zero (en i j) :=
  match i, j with
  | 1, 1 => LibQBnd.q01
  | 0, _ => ratO.le_refl _
  | 1, 0 => ratO.le_refl _
  | 1, _ + 2 => ratO.le_refl _
  | _ + 2, _ => ratO.le_refl _

/-- **Example: 1 + x^2 + y^2 − x y ≥ 0 on [0, 1]^2.** -/
theorem ex_quad2 : ∀ x y, ratO.le ratR.zero x → ratO.le x ratR.one → ratO.le ratR.zero y → ratO.le y ratR.one →
    ratO.le ratR.zero (ratR.add (pval2 ratR ep x y 3 3) (ratR.neg (pval2 ratR en x y 3 3))) :=
  chk2_sound ep en ep_nn en_nn 3 3 eg eg 1 1 rfl

end LibPolyCells2

#print axioms LibPolyCells2.pval_nn
#print axioms LibPolyCells2.pval2_mono
#print axioms LibPolyCells2.split_lo2
#print axioms LibPolyCells2.cells_nn2
#print axioms LibPolyCells2.all_of
#print axioms LibPolyCells2.chk2_sound
#print axioms LibPolyCells2.ex_quad2

#print axioms LibPolyCells2.ep_nn
#print axioms LibPolyCells2.en_nn
