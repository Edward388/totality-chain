/-
  lang/DetMulN — **multiplicativity of the determinant, every size n**, on the column-list determinant of DetNChain
  (tool for Trager norms, LGL P2d-0 T4). For columns A = (a_0, …, a_(n−1)) and B = (b_0, …, b_(n−1)), the product
  column (AB)_k = Σ_j b_k(j) a_j (mulC A b_k) and
      det n (AB) = det n A · det n B.                                                          (det_mul)
  Proof: the 2n × 2n matrix [[A, 0], [−I, B]] has determinant det A · det B (DetBlock.det_block); adding
  Σ_j b_k(j) · (column j) to column n + k (DetNChain.det_comb, equal columns vanish) gives [[A, AB], [−I, 0]];
  moving the last n columns in front costs the sign (−1)^(n·n) (det_swap), and [[AB, A], [0, −I]] has determinant
  det(AB) · (−1)^n (DetUpper.det_upper); the signs cancel since n·n + n is even.
    cons0, stk          stk n a b: the first n rows of a, then b
    stk_lo, stk_hi, stk_ge_zero, stk_mid, stk_top, stk_zz, lin_stk    rows of stacked columns
    uv, ngE, ngL        unit vectors, the columns of −I
    vals, mulC          the coefficient list of a column, the product column
    comb_xs, bot0, bot1, bot_neg, col_eq     the column operation, row by row
    sum_mid, colstep, colAll                 the column operations keep the determinant
    sgn_neg, sgn_comm, sgn_twice, sgnI, …, sq_cancel    signs: sgnI n n (sgn n x) = x
    move1, block_swap   moving a column, and a block of columns, past others
    det_neg             det n (−I) = (−1)^n
    det_mul             the theorem
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.DetUpper

namespace DetMulN

open DetChain DetN DetTri DetBlock DetUpper

variable {R : Type} (K : CRing R)

/-! ## Stacked columns -/

/-- the zero column. -/
def zc : Nat → R := fun _ => K.zero

/-- the column (x, c(0), c(1), …). -/
def cons0 (x : R) (c : Nat → R) : Nat → R
  | 0 => x
  | r + 1 => c r

/-- the first n rows of a, then b. -/
def stk : Nat → (Nat → R) → (Nat → R) → Nat → R
  | 0, _, b => b
  | n + 1, a, b => cons0 (a 0) (stk n (shc a) b)

theorem stk_lo : ∀ (n : Nat) (a b : Nat → R) (r : Nat), r < n → stk n a b r = a r
  | 0, _, _, r, h => absurd h (Nat.not_lt_zero r)
  | _ + 1, _, _, 0, _ => rfl
  | n + 1, a, b, r + 1, h => stk_lo n (shc a) b r (Nat.lt_of_succ_lt_succ h)

theorem stk_hi : ∀ (n : Nat) (a b : Nat → R) (r : Nat), stk n a b (r + n) = b r
  | 0, _, _, _ => rfl
  | n + 1, a, b, r => stk_hi n (shc a) b r

theorem stk_ge_zero : ∀ (n : Nat) (a : Nat → R) (i : Nat), n ≤ i → stk n a (zc K) i = K.zero
  | 0, _, _, _ => rfl
  | n + 1, _, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, a, i + 1, h => stk_ge_zero n (shc a) i (Nat.le_of_succ_le_succ h)

theorem stk_mid : ∀ (n : Nat) (a b b' : Nat → R) (m r : Nat), (∀ i, i < m → b i = b' i) → r < m + n →
    stk n a b r = stk n a b' r
  | 0, _, _, _, _, r, h, hr => h r hr
  | _ + 1, _, _, _, _, 0, _, _ => rfl
  | n + 1, a, b, b', m, r + 1, h, hr => stk_mid n (shc a) b b' m r h (Nat.lt_of_succ_lt_succ hr)

theorem stk_top : ∀ (n : Nat) (a a' b : Nat → R) (r : Nat), (∀ i, a i = a' i) → stk n a b r = stk n a' b r
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, 0, h => h 0
  | n + 1, a, a', b, r + 1, h => stk_top n (shc a) (shc a') b r (fun i => h (i + 1))

theorem stk_zz : ∀ (n r : Nat), stk n (fun _ => K.zero) (fun _ => K.zero) r = K.zero
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, r + 1 => stk_zz n r

theorem lin_stk : ∀ (n : Nat) (a b c d : Nat → R) (x y : R) (r : Nat),
    clin K x (stk n a b) y (stk n c d) r = stk n (clin K x a y c) (clin K x b y d) r
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, 0 => rfl
  | n + 1, a, b, c, d, x, y, r + 1 => lin_stk n (shc a) b (shc c) d x y r

/-! ## The columns of −I and the product column -/

/-- the unit vectors: uv j i = 1 if i = j, else 0. -/
def uv : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.zero
  | j + 1, i + 1 => uv j i

/-- the column j of −I. -/
def ngE (j : Nat) : Nat → R := fun i => K.neg (uv K j i)

/-- the columns j, j + 1, …, j + t − 1 of −I. -/
def ngL : Nat → Nat → List (Nat → R)
  | _, 0 => []
  | j, t + 1 => ngE K j :: ngL (j + 1) t

/-- the first t entries of a column. -/
def vals : Nat → (Nat → R) → List R
  | 0, _ => []
  | t + 1, b => b 0 :: vals t (shc b)

/-- the product column Σ_j b(j) a_j. -/
def mulC (A : List (Nat → R)) (b : Nat → R) : Nat → R := comb K (zipL (vals A.length b) A)

/-- the columns (a_j over the column j of −I), j = j0, j0 + 1, …. -/
def xsL (n : Nat) : Nat → List (Nat → R) → List (Nat → R)
  | _, [] => []
  | j, a :: A => stk n a (ngE K j) :: xsL n (j + 1) A

/-- the columns (0 over b_k). -/
def ysL (n : Nat) (Bs : List (Nat → R)) : List (Nat → R) := Bs.map (fun b => stk n (zc K) b)

/-- the columns ((AB)_k over 0). -/
def ypL (n : Nat) (A Bs : List (Nat → R)) : List (Nat → R) := Bs.map (fun b => stk n (mulC K A b) (zc K))

theorem len_xs (n : Nat) : ∀ (A : List (Nat → R)) (j : Nat), (xsL K n j A).length = A.length
  | [], _ => rfl
  | _ :: A, j => congrArg (· + 1) (len_xs n A (j + 1))

/-! ## The column operation, row by row -/

theorem comb_xs (n r : Nat) : ∀ (A : List (Nat → R)) (vs : List R) (j : Nat),
    comb K (zipL vs (xsL K n j A)) r = stk n (comb K (zipL vs A)) (comb K (zipL vs (ngL K j A.length))) r
  | [], [], _ => (stk_zz K n r).symm
  | [], _ :: _, _ => (stk_zz K n r).symm
  | _ :: _, [], _ => (stk_zz K n r).symm
  | a :: A, v :: vs, j => by
    show K.add (K.mul v (stk n a (ngE K j) r)) (K.mul K.one (comb K (zipL vs (xsL K n (j + 1) A)) r))
      = stk n (clin K v a K.one (comb K (zipL vs A))) (clin K v (ngE K j) K.one (comb K (zipL vs (ngL K (j + 1) A.length)))) r
    rw [comb_xs n r A vs (j + 1)]
    exact lin_stk K n a (ngE K j) (comb K (zipL vs A)) (comb K (zipL vs (ngL K (j + 1) A.length))) v K.one r

theorem bot0 : ∀ (t j : Nat) (b : Nat → R), comb K (zipL (vals t b) (ngL K (j + 1) t)) 0 = K.zero
  | 0, _, _ => rfl
  | t + 1, j, b => by
    show K.add (K.mul (b 0) (K.neg (uv K (j + 1) 0))) (K.mul K.one (comb K (zipL (vals t (shc b)) (ngL K (j + 1 + 1) t)) 0))
      = K.zero
    rw [bot0 t (j + 1) (shc b)]
    show K.add (K.mul (b 0) (K.neg K.zero)) (K.mul K.one K.zero) = K.zero
    rw [neg_zero' K]
    lib_ring

theorem bot1 : ∀ (t j : Nat) (b : Nat → R) (i : Nat),
    comb K (zipL (vals t b) (ngL K (j + 1) t)) (i + 1) = comb K (zipL (vals t b) (ngL K j t)) i
  | 0, _, _, _ => rfl
  | t + 1, j, b, i => by
    have ih := bot1 t (j + 1) (shc b) i
    show K.add (K.mul (b 0) (K.neg (uv K (j + 1) (i + 1))))
        (K.mul K.one (comb K (zipL (vals t (shc b)) (ngL K (j + 1 + 1) t)) (i + 1)))
      = K.add (K.mul (b 0) (K.neg (uv K j i))) (K.mul K.one (comb K (zipL (vals t (shc b)) (ngL K (j + 1) t)) i))
    exact congrArg (K.add (K.mul (b 0) (K.neg (uv K j i)))) (congrArg (K.mul K.one) ih)

theorem bot_neg : ∀ (t : Nat) (b : Nat → R) (i : Nat), i < t →
    comb K (zipL (vals t b) (ngL K 0 t)) i = K.neg (b i)
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | t + 1, b, 0, _ => by
    show K.add (K.mul (b 0) (K.neg (uv K 0 0))) (K.mul K.one (comb K (zipL (vals t (shc b)) (ngL K (0 + 1) t)) 0))
      = K.neg (b 0)
    rw [bot0 K t 0 (shc b)]
    show K.add (K.mul (b 0) (K.neg K.one)) (K.mul K.one K.zero) = K.neg (b 0)
    lib_ring
  | t + 1, b, i + 1, h => by
    show K.add (K.mul (b 0) (K.neg (uv K 0 (i + 1))))
        (K.mul K.one (comb K (zipL (vals t (shc b)) (ngL K (0 + 1) t)) (i + 1))) = K.neg (b (i + 1))
    rw [bot1 K t 0 (shc b) i, bot_neg t (shc b) i (Nat.lt_of_succ_lt_succ h)]
    show K.add (K.mul (b 0) (K.neg K.zero)) (K.mul K.one (K.neg (b (i + 1)))) = K.neg (b (i + 1))
    rw [neg_zero' K]
    lib_ring

/-- adding Σ_j b(j) · (column j) to the column (0 over b) gives ((AB)_k over 0), on the rows < n + n. -/
theorem col_eq (n : Nat) (A : List (Nat → R)) (b : Nat → R) (hA : A.length = n) (r : Nat) (hr : r < n + n) :
    comb K ((K.one, stk n (zc K) b) :: zipL (vals n b) (xsL K n 0 A)) r = stk n (mulC K A b) (zc K) r := by
  have e1 : comb K ((K.one, stk n (zc K) b) :: zipL (vals n b) (xsL K n 0 A)) r
      = clin K K.one (stk n (zc K) b) K.one
          (stk n (comb K (zipL (vals n b) A)) (comb K (zipL (vals n b) (ngL K 0 A.length)))) r := by
    show K.add (K.mul K.one (stk n (zc K) b r)) (K.mul K.one (comb K (zipL (vals n b) (xsL K n 0 A)) r)) = _
    exact congrArg (K.add (K.mul K.one (stk n (zc K) b r))) (congrArg (K.mul K.one) (comb_xs K n r A (vals n b) 0))
  have hm : mulC K A b = comb K (zipL (vals n b) A) := by
    show comb K (zipL (vals A.length b) A) = comb K (zipL (vals n b) A)
    rw [hA]
  rw [e1, lin_stk K n (zc K) b, hm]
  have hb : ∀ i, i < n → clin K K.one b K.one (comb K (zipL (vals n b) (ngL K 0 A.length))) i = zc K i := by
    intro i hi
    show K.add (K.mul K.one (b i)) (K.mul K.one (comb K (zipL (vals n b) (ngL K 0 A.length)) i)) = K.zero
    rw [hA, bot_neg K n b i hi]
    lib_ring
  rw [stk_mid n _ _ (zc K) n r hb hr]
  apply stk_top n _ _ (zc K) r
  intro i
  show K.add (K.mul K.one K.zero) (K.mul K.one (comb K (zipL (vals n b) A) i)) = comb K (zipL (vals n b) A) i
  lib_ring

/-! ## The column operations keep the determinant -/

/-- terms whose column stands earlier in the matrix contribute 0. -/
theorem sum_mid (N : Nat) (D Q : List (Nat → R)) (c0 : Nat → R) :
    ∀ (L2 L1 : List (Nat → R)) (xs : List R), (((L1 ++ L2) ++ D) ++ c0 :: Q).length = N →
      sumC K N ((L1 ++ L2) ++ D) Q (zipL xs L2) = K.zero
  | [], _, [], _ => rfl
  | [], _, _ :: _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | c :: L2, L1, x :: xs, hl => by
    have e : (L1 ++ c :: L2) ++ D = L1 ++ c :: (L2 ++ D) := app_assoc' L1 (c :: L2) D
    have e2 : (L1 ++ [c]) ++ L2 = L1 ++ c :: L2 := app_assoc' L1 [c] L2
    have hl3 : (((L1 ++ c :: L2) ++ D) ++ c :: Q).length = N := (len_col _ Q c c0).trans hl
    have hz : det K N (((L1 ++ c :: L2) ++ D) ++ c :: Q) = K.zero := by
      rw [e, app_assoc'] at hl3 ⊢
      exact det_eq_cols K N Q c (L2 ++ D) L1 hl3
    have hl' : ((((L1 ++ [c]) ++ L2) ++ D) ++ c0 :: Q).length = N := by
      rw [e2]
      exact hl
    show K.add (K.mul x (det K N (((L1 ++ c :: L2) ++ D) ++ c :: Q))) (sumC K N ((L1 ++ c :: L2) ++ D) Q (zipL xs L2))
      = K.zero
    rw [hz, mul_zero, ← e2, sum_mid N D Q c0 L2 (L1 ++ [c]) xs hl', K.zero_add]

theorem colstep (n : Nat) (A : List (Nat → R)) (hA : A.length = n) (b : Nat → R) (Done Q : List (Nat → R))
    (hl : ((xsL K n 0 A ++ Done) ++ stk n (zc K) b :: Q).length = n + n) :
    det K (n + n) ((xsL K n 0 A ++ Done) ++ stk n (zc K) b :: Q)
      = det K (n + n) ((xsL K n 0 A ++ Done) ++ stk n (mulC K A b) (zc K) :: Q) := by
  have hc : det K (n + n) ((xsL K n 0 A ++ Done) ++ stk n (mulC K A b) (zc K) :: Q)
      = det K (n + n) ((xsL K n 0 A ++ Done) ++
          comb K ((K.one, stk n (zc K) b) :: zipL (vals n b) (xsL K n 0 A)) :: Q) :=
    det_congr K (n + n) _ _ (peq_app (n + n) (xsL K n 0 A ++ Done) (xsL K n 0 A ++ Done) _ _
      (peq_refl (n + n) _) ⟨fun r hr => (col_eq K n A b hA r hr).symm, peq_refl (n + n) Q⟩)
  have hs : sumC K (n + n) (xsL K n 0 A ++ Done) Q (zipL (vals n b) (xsL K n 0 A)) = K.zero :=
    sum_mid K (n + n) Done Q (stk n (zc K) b) (xsL K n 0 A) [] (vals n b) hl
  rw [hc, det_comb K (n + n) (xsL K n 0 A ++ Done) Q (stk n (zc K) b) hl]
  show det K (n + n) ((xsL K n 0 A ++ Done) ++ stk n (zc K) b :: Q)
    = K.add (K.mul K.one (det K (n + n) ((xsL K n 0 A ++ Done) ++ stk n (zc K) b :: Q)))
        (sumC K (n + n) (xsL K n 0 A ++ Done) Q (zipL (vals n b) (xsL K n 0 A)))
  rw [hs, K.one_mul, add_zero' K]

theorem colAll (n : Nat) (A : List (Nat → R)) (hA : A.length = n) : ∀ (Bs Done : List (Nat → R)),
    (xsL K n 0 A ++ (Done ++ ysL K n Bs)).length = n + n →
    det K (n + n) (xsL K n 0 A ++ (Done ++ ysL K n Bs)) = det K (n + n) (xsL K n 0 A ++ (Done ++ ypL K n A Bs))
  | [], _, _ => rfl
  | b :: Bs, Done, hl => by
    have e1 : xsL K n 0 A ++ (Done ++ ysL K n (b :: Bs)) = (xsL K n 0 A ++ Done) ++ stk n (zc K) b :: ysL K n Bs :=
      (app_assoc' _ _ _).symm
    have e2 : (xsL K n 0 A ++ Done) ++ stk n (mulC K A b) (zc K) :: ysL K n Bs
        = xsL K n 0 A ++ ((Done ++ [stk n (mulC K A b) (zc K)]) ++ ysL K n Bs) :=
      (app_assoc' _ _ _).trans
        (congrArg (fun L => xsL K n 0 A ++ L) (app_assoc' Done [stk n (mulC K A b) (zc K)] (ysL K n Bs)).symm)
    have hl1 : ((xsL K n 0 A ++ Done) ++ stk n (zc K) b :: ysL K n Bs).length = n + n := by
      rw [← e1]
      exact hl
    have hl2 : (xsL K n 0 A ++ ((Done ++ [stk n (mulC K A b) (zc K)]) ++ ysL K n Bs)).length = n + n := by
      rw [← e2]
      exact (len_col _ _ _ _).trans hl1
    rw [e1, colstep K n A hA b Done (ysL K n Bs) hl1, e2, colAll n A hA Bs (Done ++ [stk n (mulC K A b) (zc K)]) hl2]
    exact congrArg (fun L => det K (n + n) (xsL K n 0 A ++ L))
      (app_assoc' Done [stk n (mulC K A b) (zc K)] (ypL K n A Bs))

/-! ## Signs -/

theorem sgn_neg : ∀ (s : Nat) (y : R), sgn K s (K.neg y) = K.neg (sgn K s y)
  | 0, _ => rfl
  | s + 1, y => by
    show K.neg (sgn K s (K.neg y)) = K.neg (K.neg (sgn K s y))
    rw [sgn_neg s y]

theorem sgn_comm : ∀ (a b : Nat) (y : R), sgn K a (sgn K b y) = sgn K b (sgn K a y)
  | 0, _, _ => rfl
  | a + 1, b, y => by
    show K.neg (sgn K a (sgn K b y)) = sgn K b (K.neg (sgn K a y))
    rw [sgn_neg, sgn_comm a b y]

theorem sgn_twice : ∀ (s : Nat) (y : R), sgn K s (sgn K s y) = y
  | 0, _ => rfl
  | s + 1, y => by
    show K.neg (sgn K s (K.neg (sgn K s y))) = y
    rw [sgn_neg, sgn_twice s y, neg_neg']

/-- sgn s applied t times. -/
def sgnI : Nat → Nat → R → R
  | 0, _, x => x
  | t + 1, s, x => sgn K s (sgnI t s x)

theorem sgnI_neg : ∀ (t s : Nat) (y : R), sgnI K t s (K.neg y) = K.neg (sgnI K t s y)
  | 0, _, _ => rfl
  | t + 1, s, y => by
    show sgn K s (sgnI K t s (K.neg y)) = K.neg (sgn K s (sgnI K t s y))
    rw [sgnI_neg t s y, sgn_neg]

theorem sgnI_sgn : ∀ (t s a : Nat) (y : R), sgnI K t s (sgn K a y) = sgn K a (sgnI K t s y)
  | 0, _, _, _ => rfl
  | t + 1, s, a, y => by
    show sgn K s (sgnI K t s (sgn K a y)) = sgn K a (sgn K s (sgnI K t s y))
    rw [sgnI_sgn t s a y, sgn_comm]

theorem sgnI_succ_s : ∀ (t s : Nat) (y : R), sgnI K t (s + 1) y = sgn K t (sgnI K t s y)
  | 0, _, _ => rfl
  | t + 1, s, y => by
    show K.neg (sgn K s (sgnI K t (s + 1) y)) = K.neg (sgn K t (sgn K s (sgnI K t s y)))
    rw [sgnI_succ_s t s y, sgn_comm K s t]

theorem sgnI_twice : ∀ (t s : Nat) (y : R), sgnI K t s (sgnI K t s y) = y
  | 0, _, _ => rfl
  | t + 1, s, y => by
    show sgn K s (sgnI K t s (sgn K s (sgnI K t s y))) = y
    rw [sgnI_sgn K t s s, sgn_twice, sgnI_twice t s y]

/-- **n · n + n is even**: sgnI n n (sgn n y) = y. -/
theorem sq_cancel : ∀ (n : Nat) (y : R), sgnI K n n (sgn K n y) = y
  | 0, _ => rfl
  | n + 1, y => by
    rw [sgnI_succ_s K (n + 1) n]
    show sgn K (n + 1) (sgn K n (sgnI K n n (K.neg (sgn K n y)))) = y
    rw [sgnI_neg, sq_cancel n y, sgn_neg]
    exact sgn_twice K (n + 1) y

/-! ## Moving columns -/

theorem len_sw (P Q : List (Nat → R)) (a b : Nat → R) : (P ++ a :: b :: Q).length = (P ++ b :: a :: Q).length :=
  (len_app' P (a :: b :: Q)).trans (len_app' P (b :: a :: Q)).symm

theorem move1 (N : Nat) (c : Nat → R) (Q : List (Nat → R)) : ∀ (Z P : List (Nat → R)),
    (P ++ c :: (Z ++ Q)).length = N → det K N (P ++ c :: (Z ++ Q)) = sgn K Z.length (det K N (P ++ (Z ++ c :: Q)))
  | [], _, _ => rfl
  | z :: Z, P, hl => by
    have e : (P ++ [z]) ++ c :: (Z ++ Q) = P ++ z :: c :: (Z ++ Q) := app_assoc' P [z] _
    have hl' : ((P ++ [z]) ++ c :: (Z ++ Q)).length = N := by
      rw [e, ← len_sw P (Z ++ Q) c z]
      exact hl
    have ih := move1 N c Q Z (P ++ [z]) hl'
    rw [e] at ih
    show det K N (P ++ c :: z :: (Z ++ Q)) = K.neg (sgn K Z.length (det K N (P ++ z :: (Z ++ c :: Q))))
    rw [det_swap K N P (Z ++ Q) c z hl, ih]
    exact congrArg (fun L => K.neg (sgn K Z.length (det K N L))) (app_assoc' P [z] (Z ++ c :: Q))

theorem block_swap (N : Nat) (X : List (Nat → R)) : ∀ (Y P : List (Nat → R)),
    (P ++ (Y ++ X)).length = N → det K N (P ++ (Y ++ X)) = sgnI K Y.length X.length (det K N (P ++ (X ++ Y)))
  | [], P, _ => by
    show det K N (P ++ X) = det K N (P ++ (X ++ []))
    rw [app_nil']
  | y :: Y, P, hl => by
    have e : (P ++ [y]) ++ (Y ++ X) = P ++ y :: (Y ++ X) := app_assoc' P [y] _
    have ih := block_swap N X Y (P ++ [y]) (by rw [e]; exact hl)
    rw [e, app_assoc' P [y] (X ++ Y)] at ih
    have hc : (y :: (X ++ Y)).length = (y :: (Y ++ X)).length := by
      show (X ++ Y).length + 1 = (Y ++ X).length + 1
      rw [len_app', len_app', Nat.add_comm X.length]
    have hl2 : (P ++ y :: (X ++ Y)).length = N := by
      rw [len_app', hc, ← len_app']
      exact hl
    have hm := move1 K N y Y X P hl2
    show det K N (P ++ y :: (Y ++ X)) = sgn K X.length (sgnI K Y.length X.length (det K N (P ++ (X ++ y :: Y))))
    rw [ih]
    show sgnI K Y.length X.length (det K N (P ++ y :: (X ++ Y))) = _
    rw [hm, sgnI_sgn]

/-! ## −I -/

theorem z0_ng : ∀ (t j : Nat), Z0 K (ngL K (j + 1) t)
  | 0, _ => trivial
  | t + 1, j => ⟨neg_zero' K, z0_ng t (j + 1)⟩

theorem peq_ng (m : Nat) : ∀ (t j : Nat), PeqB m ((ngL K (j + 1) t).map shc) (ngL K j t)
  | 0, _ => trivial
  | t + 1, j => ⟨fun _ _ => rfl, peq_ng m t (j + 1)⟩

/-- det n (−I) = (−1)^n. -/
theorem det_neg : ∀ n : Nat, det K n (ngL K 0 n) = sgn K n K.one
  | 0 => rfl
  | n + 1 => by
    show det K (n + 1) (ngE K 0 :: ngL K (0 + 1) n) = K.neg (sgn K n K.one)
    rw [det_first K n (ngE K 0) (ngL K (0 + 1) n) (z0_ng K n 0), det_congr K n _ _ (peq_ng K n n 0), det_neg n]
    show K.mul (K.neg K.one) (sgn K n K.one) = K.neg (sgn K n K.one)
    rw [neg_mul_left, K.one_mul]

/-! ## The blocks -/

/-- the columns of L, read from row k on, agree with those of L' on the rows < n. -/
def RelS (n k : Nat) : List (Nat → R) → List (Nat → R) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | c :: cs, c' :: cs' => (∀ r, r < n → c (r + k) = c' r) ∧ RelS n k cs cs'

theorem relS_shift (n k : Nat) : ∀ L L' : List (Nat → R), RelS n (k + 1) L L' → RelS n k (L.map shc) L'
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: L, _ :: L', ⟨h, hL⟩ => ⟨h, relS_shift n k L L' hL⟩

theorem relS_peq (n : Nat) : ∀ L L' : List (Nat → R), RelS n 0 L L' → PeqB n L L'
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: L, _ :: L', ⟨h, hL⟩ => ⟨h, relS_peq n L L' hL⟩

theorem shN_peq (n : Nat) : ∀ (k : Nat) (L L' : List (Nat → R)), RelS n k L L' → PeqB n (shN k L) L'
  | 0, L, L', h => relS_peq n L L' h
  | k + 1, L, L', h => shN_peq n k (L.map shc) L' (relS_shift n k L L' h)

/-- every column of the list vanishes on the rows < k. -/
def TopZ (k : Nat) : List (Nat → R) → Prop
  | [] => True
  | c :: cs => (∀ r, r < k → c r = K.zero) ∧ TopZ k cs

theorem topz_z0 (k : Nat) : ∀ L : List (Nat → R), TopZ K (k + 1) L → Z0 K L
  | [], _ => trivial
  | _ :: L, ⟨h, hL⟩ => ⟨h 0 (Nat.zero_lt_succ k), topz_z0 k L hL⟩

theorem topz_shift (k : Nat) : ∀ L : List (Nat → R), TopZ K (k + 1) L → TopZ K k (L.map shc)
  | [], _ => trivial
  | _ :: L, ⟨h, hL⟩ => ⟨fun r hr => h (r + 1) (Nat.succ_lt_succ hr), topz_shift k L hL⟩

theorem zr_of : ∀ (k : Nat) (L : List (Nat → R)), TopZ K k L → ZR K k L
  | 0, _, _ => trivial
  | k + 1, L, h => ⟨topz_z0 K k L h, zr_of k (L.map shc) (topz_shift K k L h)⟩

theorem peq_xs (n : Nat) : ∀ (A : List (Nat → R)) (j : Nat), PeqB n (xsL K n j A) A
  | [], _ => trivial
  | a :: A, j => ⟨fun r hr => stk_lo n a (ngE K j) r hr, peq_xs n A (j + 1)⟩

theorem relS_xs (n : Nat) : ∀ (A : List (Nat → R)) (j : Nat), RelS n n (xsL K n j A) (ngL K j A.length)
  | [], _ => trivial
  | a :: A, j => ⟨fun r _ => stk_hi n a (ngE K j) r, relS_xs n A (j + 1)⟩

theorem relS_ys (n : Nat) : ∀ Bs : List (Nat → R), RelS n n (ysL K n Bs) Bs
  | [] => trivial
  | b :: Bs => ⟨fun r _ => stk_hi n (zc K) b r, relS_ys n Bs⟩

theorem topz_ys (n : Nat) : ∀ Bs : List (Nat → R), TopZ K n (ysL K n Bs)
  | [] => trivial
  | b :: Bs => ⟨fun r hr => stk_lo n (zc K) b r hr, topz_ys n Bs⟩

theorem peq_yp (n : Nat) (A : List (Nat → R)) : ∀ Bs : List (Nat → R), PeqB n (ypL K n A Bs) (Bs.map (mulC K A))
  | [] => trivial
  | b :: Bs => ⟨fun r hr => stk_lo n (mulC K A b) (zc K) r hr, peq_yp n A Bs⟩

theorem zb_yp (n : Nat) (A : List (Nat → R)) : ∀ Bs : List (Nat → R), ZBl K n (ypL K n A Bs)
  | [] => trivial
  | b :: Bs => ⟨fun i hi => stk_ge_zero K n (mulC K A b) i hi, zb_yp n A Bs⟩

/-- **det n (AB) = det n A · det n B**, every size n. -/
theorem det_mul (n : Nat) (A Bs : List (Nat → R)) (hA : A.length = n) (hB : Bs.length = n) :
    det K n (Bs.map (mulC K A)) = K.mul (det K n A) (det K n Bs) := by
  have hX : (xsL K n 0 A).length = n := (len_xs K n A 0).trans hA
  have hY : (ysL K n Bs).length = n := (len_map' _ Bs).trans hB
  have hYp : (ypL K n A Bs).length = n := (len_map' _ Bs).trans hB
  have E1 : det K (n + n) (xsL K n 0 A ++ ysL K n Bs) = K.mul (det K n A) (det K n Bs) := by
    rw [det_block K n n _ _ hX hY (zr_of K n _ (topz_ys K n Bs)), det_congr K n _ _ (peq_xs K n A 0),
      det_congr K n _ _ (shN_peq n n _ _ (relS_ys K n Bs))]
  have E2 : det K (n + n) (xsL K n 0 A ++ ysL K n Bs) = det K (n + n) (xsL K n 0 A ++ ypL K n A Bs) :=
    colAll K n A hA Bs [] (by
      show (xsL K n 0 A ++ ysL K n Bs).length = n + n
      rw [len_app', hX, hY])
  have E3 : det K (n + n) (ypL K n A Bs ++ xsL K n 0 A)
      = sgnI K n n (det K (n + n) (xsL K n 0 A ++ ypL K n A Bs)) := by
    have h := block_swap K (n + n) (xsL K n 0 A) (ypL K n A Bs) [] (by
      show (ypL K n A Bs ++ xsL K n 0 A).length = n + n
      rw [len_app', hYp, hX])
    rw [hYp, hX] at h
    exact h
  have hr := relS_xs K n A 0
  rw [hA] at hr
  have E4 : det K (n + n) (ypL K n A Bs ++ xsL K n 0 A) = K.mul (det K n (Bs.map (mulC K A))) (sgn K n K.one) := by
    rw [det_upper K n n _ _ hYp hX (zb_yp K n A Bs), det_congr K n _ _ (peq_yp K n A Bs),
      det_congr K n _ _ (shN_peq n n _ _ hr), det_neg K n]
  have e5 : K.mul (det K n (Bs.map (mulC K A))) (sgn K n K.one) = sgn K n (det K n (Bs.map (mulC K A))) := by
    rw [← sgn_mul, K.mul_comm, K.one_mul]
  have key : sgn K n (det K n (Bs.map (mulC K A))) = sgnI K n n (K.mul (det K n A) (det K n Bs)) := by
    rw [← E1, E2, ← E3, E4, e5]
  calc det K n (Bs.map (mulC K A)) = sgnI K n n (sgn K n (det K n (Bs.map (mulC K A)))) :=
        (sq_cancel K n _).symm
    _ = sgnI K n n (sgnI K n n (K.mul (det K n A) (det K n Bs))) := by rw [key]
    _ = K.mul (det K n A) (det K n Bs) := sgnI_twice K n n _

end DetMulN

#print axioms DetMulN.stk_lo
#print axioms DetMulN.stk_hi
#print axioms DetMulN.stk_ge_zero
#print axioms DetMulN.stk_mid
#print axioms DetMulN.stk_top
#print axioms DetMulN.stk_zz
#print axioms DetMulN.lin_stk
#print axioms DetMulN.len_xs
#print axioms DetMulN.comb_xs
#print axioms DetMulN.bot0
#print axioms DetMulN.bot1
#print axioms DetMulN.bot_neg
#print axioms DetMulN.col_eq
#print axioms DetMulN.sum_mid
#print axioms DetMulN.colstep
#print axioms DetMulN.colAll
#print axioms DetMulN.sgn_neg
#print axioms DetMulN.sgn_comm
#print axioms DetMulN.sgn_twice
#print axioms DetMulN.sgnI_neg
#print axioms DetMulN.sgnI_sgn
#print axioms DetMulN.sgnI_succ_s
#print axioms DetMulN.sgnI_twice
#print axioms DetMulN.sq_cancel
#print axioms DetMulN.len_sw
#print axioms DetMulN.move1
#print axioms DetMulN.block_swap
#print axioms DetMulN.z0_ng
#print axioms DetMulN.peq_ng
#print axioms DetMulN.det_neg
#print axioms DetMulN.relS_shift
#print axioms DetMulN.relS_peq
#print axioms DetMulN.shN_peq
#print axioms DetMulN.topz_z0
#print axioms DetMulN.topz_shift
#print axioms DetMulN.zr_of
#print axioms DetMulN.peq_xs
#print axioms DetMulN.relS_xs
#print axioms DetMulN.relS_ys
#print axioms DetMulN.topz_ys
#print axioms DetMulN.peq_yp
#print axioms DetMulN.zb_yp
#print axioms DetMulN.det_mul
