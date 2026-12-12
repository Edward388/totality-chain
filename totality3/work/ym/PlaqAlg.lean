/-
  ym/PlaqAlg — T45C-g1 step 27 (plaquette weights, part 2): rational complex matrices and the polynomial matrices of
  stmt/clay/GaugeGrp at a point.  A complex matrix is a function Nat → Nat → Q × Q (real part, imaginary part).
    sQ, evP_sumR     Σ_{k<n} and the value of sumR
    qMul, qStar      product and conjugate transpose of rational complex matrices
    ev_cmMul         the value of cmMul is the product of the values (also cmStar)
    rtr, fro         real part of the trace, squared Frobenius norm
    trace_gap        2N − 2 Re tr(X Y*) = Σ_ij |X_ij − Y_ij|² + (N − ‖X‖²) + (N − ‖Y‖²)
  Lean 4 core only, no axioms.
-/
import stmt.clay.GaugeGrpLem
import lib.Sum

namespace PlaqAlg

open LibRat LibSum LibSemi Open.YangMills Open.YangMillsC Open.YangMillsC.Lem

/-- the commutative semiring of the rationals -/
abbrev SQ : CSemi Q := toSemi ratR

/-- Σ_{k<n} f k -/
def sQ (n : Nat) (f : Nat → Q) : Q := sum SQ f (rng n)

theorem sQ_succ (n : Nat) (f : Nat → Q) : sQ (n + 1) f = ratR.add (sQ n f) (f n) := sum_rng_succ SQ f n

theorem sQ_ext (n : Nat) (f g : Nat → Q) (e : ∀ k, f k = g k) : sQ n f = sQ n g := sum_ext SQ f g e (rng n)

theorem sQ_add (n : Nat) (f g : Nat → Q) : sQ n (fun k => ratR.add (f k) (g k)) = ratR.add (sQ n f) (sQ n g) :=
  sum_add SQ f g (rng n)

theorem sQ_neg (n : Nat) (f : Nat → Q) : sQ n (fun k => ratR.neg (f k)) = ratR.neg (sQ n f) :=
  sum_neg ratR f (rng n)

theorem sQ_mul (n : Nat) (c : Q) (f : Nat → Q) : sQ n (fun k => ratR.mul c (f k)) = ratR.mul c (sQ n f) :=
  (mul_sum SQ c f (rng n)).symm

theorem evP_sumR (ρ : Nat → Q) (f : Nat → MP) : ∀ n : Nat, evP ρ (sumR f n) = sQ n (fun k => evP ρ (f k))
  | 0 => rfl
  | n + 1 => by
    show evP ρ (mpAdd (sumR f n) (f n)) = _
    rw [evP_add, evP_sumR ρ f n, sQ_succ]
    rfl

/-- rational complex matrices -/
abbrev CQ := Nat → Nat → Q × Q

def qMul (N : Nat) (A B : CQ) : CQ := fun i j =>
  (sQ N (fun k => ratR.add (ratR.mul (A i k).1 (B k j).1) (ratR.neg (ratR.mul (A i k).2 (B k j).2))),
   sQ N (fun k => ratR.add (ratR.mul (A i k).1 (B k j).2) (ratR.mul (A i k).2 (B k j).1)))

def qStar (A : CQ) : CQ := fun i j => ((A j i).1, ratR.neg (A j i).2)

/-- the value of a polynomial matrix -/
def evCM (ρ : Nat → Q) (A : CM) : CQ := fun i j => (evP ρ (A i j).1, evP ρ (A i j).2)

theorem ev_cmMul (ρ : Nat → Q) (N : Nat) (A B : CM) (i j : Nat) :
    evCM ρ (cmMul N A B) i j = qMul N (evCM ρ A) (evCM ρ B) i j := by
  show (evP ρ (sumR _ N), evP ρ (sumR _ N)) = (sQ N _, sQ N _)
  rw [evP_sumR, evP_sumR,
    sQ_ext N _ (fun k => ratR.add (ratR.mul (evP ρ (A i k).1) (evP ρ (B k j).1))
      (ratR.neg (ratR.mul (evP ρ (A i k).2) (evP ρ (B k j).2)))) (fun k => by
        show evP ρ (mpSub _ _) = _
        rw [evP_sub, evP_mul, evP_mul]; rfl),
    sQ_ext N (fun k => evP ρ (mpAdd _ _)) (fun k => ratR.add (ratR.mul (evP ρ (A i k).1) (evP ρ (B k j).2))
      (ratR.mul (evP ρ (A i k).2) (evP ρ (B k j).1))) (fun k => by
        rw [evP_add, evP_mul, evP_mul]; rfl)]
  rfl

theorem ev_cmStar (ρ : Nat → Q) (A : CM) (i j : Nat) : evCM ρ (cmStar A) i j = qStar (evCM ρ A) i j := by
  show (evP ρ (A j i).1, evP ρ (mpNeg (A j i).2)) = ((evP ρ (A j i).1), ratR.neg (evP ρ (A j i).2))
  rw [evP_neg]; rfl

/-- real part of the trace -/
def rtr (N : Nat) (A : CQ) : Q := sQ N (fun i => (A i i).1)

/-- |z|² -/
def nsq (z : Q × Q) : Q := ratR.add (ratR.mul z.1 z.1) (ratR.mul z.2 z.2)

/-- squared Frobenius norm -/
def fro (N : Nat) (A : CQ) : Q := sQ N (fun i => sQ N (fun j => nsq (A i j)))

/-- the difference matrix -/
def qSub (A B : CQ) : CQ := fun i j => (ratR.add (A i j).1 (ratR.neg (B i j).1), ratR.add (A i j).2 (ratR.neg (B i j).2))

/-- Re(X_ij conj(Y_ij)) -/
def pXY (X Y : CQ) (i j : Nat) : Q := ratR.add (ratR.mul (X i j).1 (Y i j).1) (ratR.mul (X i j).2 (Y i j).2)

/-- Re tr (X Y*) = Σ_ij Re(X_ij conj(Y_ij)) -/
theorem rtr_XYs (N : Nat) (X Y : CQ) :
    rtr N (qMul N X (qStar Y)) = sQ N (fun i => sQ N (fun j => pXY X Y i j)) := by
  unfold rtr
  refine sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun j => ?_))
  show ratR.add (ratR.mul (X i j).1 (Y i j).1) (ratR.neg (ratR.mul (X i j).2 (ratR.neg (Y i j).2))) =
    ratR.add (ratR.mul (X i j).1 (Y i j).1) (ratR.mul (X i j).2 (Y i j).2)
  generalize (X i j).1 = a; generalize (X i j).2 = b; generalize (Y i j).1 = c; generalize (Y i j).2 = d
  lib_ring

theorem sQ_comb (n : Nat) (a b c : Nat → Q) :
    sQ n (fun k => ratR.add (ratR.add (a k) (b k)) (ratR.neg (ratR.add (c k) (c k)))) =
      ratR.add (ratR.add (sQ n a) (sQ n b)) (ratR.neg (ratR.add (sQ n c) (sQ n c))) := by
  rw [sQ_add, sQ_add, sQ_neg, sQ_add]

theorem fro_sub (N : Nat) (X Y : CQ) :
    fro N (qSub X Y) = ratR.add (ratR.add (fro N X) (fro N Y))
      (ratR.neg (ratR.add (sQ N (fun i => sQ N (fun j => pXY X Y i j))) (sQ N (fun i => sQ N (fun j => pXY X Y i j))))) :=
  (sQ_ext N _ (fun i => ratR.add (ratR.add (sQ N (fun j => nsq (X i j))) (sQ N (fun j => nsq (Y i j))))
      (ratR.neg (ratR.add (sQ N (fun j => pXY X Y i j)) (sQ N (fun j => pXY X Y i j))))) (fun i =>
    (sQ_ext N _ (fun j => ratR.add (ratR.add (nsq (X i j)) (nsq (Y i j))) (ratR.neg (ratR.add (pXY X Y i j) (pXY X Y i j))))
      (fun j => by
        show ratR.add (ratR.mul (ratR.add (X i j).1 (ratR.neg (Y i j).1)) (ratR.add (X i j).1 (ratR.neg (Y i j).1)))
            (ratR.mul (ratR.add (X i j).2 (ratR.neg (Y i j).2)) (ratR.add (X i j).2 (ratR.neg (Y i j).2))) =
          ratR.add (ratR.add (ratR.add (ratR.mul (X i j).1 (X i j).1) (ratR.mul (X i j).2 (X i j).2))
            (ratR.add (ratR.mul (Y i j).1 (Y i j).1) (ratR.mul (Y i j).2 (Y i j).2)))
            (ratR.neg (ratR.add (ratR.add (ratR.mul (X i j).1 (Y i j).1) (ratR.mul (X i j).2 (Y i j).2))
              (ratR.add (ratR.mul (X i j).1 (Y i j).1) (ratR.mul (X i j).2 (Y i j).2))))
        generalize (X i j).1 = a; generalize (X i j).2 = b; generalize (Y i j).1 = c; generalize (Y i j).2 = d
        lib_ring)).trans (sQ_comb N _ _ _))).trans
    (sQ_comb N (fun i => sQ N (fun j => nsq (X i j))) (fun i => sQ N (fun j => nsq (Y i j)))
      (fun i => sQ N (fun j => pXY X Y i j)))

/-- **2N − 2 Re tr(X Y*) = ‖X − Y‖² + (N − ‖X‖²) + (N − ‖Y‖²)** -/
theorem trace_gap (N : Nat) (X Y : CQ) (n : Q) :
    ratR.add n n = ratR.add (ratR.add (ratR.add (rtr N (qMul N X (qStar Y))) (rtr N (qMul N X (qStar Y))))
      (fro N (qSub X Y))) (ratR.add (ratR.add n (ratR.neg (fro N X))) (ratR.add n (ratR.neg (fro N Y)))) := by
  rw [fro_sub, rtr_XYs]
  generalize sQ N (fun i => sQ N (fun j => pXY X Y i j)) = t; generalize fro N X = x; generalize fro N Y = y
  lib_ring

/-! ## the Frobenius norm of a product -/

theorem sQ_swap (n m : Nat) (g : Nat → Nat → Q) :
    sQ n (fun a => sQ m (fun b => g a b)) = sQ m (fun b => sQ n (fun a => g a b)) := sum_swap SQ g (rng m) (rng n)

theorem sQ_mulsum (n m : Nat) (f g : Nat → Q) :
    ratR.mul (sQ n f) (sQ m g) = sQ n (fun a => sQ m (fun b => ratR.mul (f a) (g b))) := sum_mul_sum SQ f g (rng n) (rng m)

theorem sQ_add2 (n m : Nat) (f g : Nat → Nat → Q) :
    sQ n (fun a => sQ m (fun b => ratR.add (f a b) (g a b))) =
      ratR.add (sQ n (fun a => sQ m (fun b => f a b))) (sQ n (fun a => sQ m (fun b => g a b))) :=
  (sQ_ext n _ _ (fun a => sQ_add m (f a) (g a))).trans (sQ_add n _ _)

theorem sQ_neg2 (n m : Nat) (f : Nat → Nat → Q) :
    sQ n (fun a => sQ m (fun b => ratR.neg (f a b))) = ratR.neg (sQ n (fun a => sQ m (fun b => f a b))) :=
  (sQ_ext n _ _ (fun a => sQ_neg m (f a))).trans (sQ_neg n _)

theorem sQ_swap4 (N : Nat) (T : Nat → Nat → Nat → Nat → Q) :
    sQ N (fun i => sQ N (fun j => sQ N (fun k => sQ N (fun l => T i j k l)))) =
      sQ N (fun k => sQ N (fun l => sQ N (fun i => sQ N (fun j => T i j k l)))) :=
  calc _ = sQ N (fun i => sQ N (fun k => sQ N (fun j => sQ N (fun l => T i j k l)))) :=
        sQ_ext N _ _ (fun i => sQ_swap N N (fun j k => sQ N (fun l => T i j k l)))
    _ = sQ N (fun i => sQ N (fun k => sQ N (fun l => sQ N (fun j => T i j k l)))) :=
        sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun k => sQ_swap N N (fun j l => T i j k l)))
    _ = sQ N (fun k => sQ N (fun i => sQ N (fun l => sQ N (fun j => T i j k l)))) :=
        sQ_swap N N (fun i k => sQ N (fun l => sQ N (fun j => T i j k l)))
    _ = _ := sQ_ext N _ _ (fun k => sQ_swap N N (fun i l => sQ N (fun j => T i j k l)))

/-- Re(z w) -/
def reProd (z w : Q × Q) : Q := ratR.add (ratR.mul z.1 w.1) (ratR.neg (ratR.mul z.2 w.2))

/-- the real part of (AB)_ij, term k -/
def uT (A B : CQ) (i j k : Nat) : Q := ratR.add (ratR.mul (A i k).1 (B k j).1) (ratR.neg (ratR.mul (A i k).2 (B k j).2))
/-- the imaginary part of (AB)_ij, term k -/
def wT (A B : CQ) (i j k : Nat) : Q := ratR.add (ratR.mul (A i k).1 (B k j).2) (ratR.mul (A i k).2 (B k j).1)

def T4 (A B : CQ) (i j k l : Nat) : Q :=
  ratR.add (ratR.mul (uT A B i j k) (uT A B i j l)) (ratR.mul (wT A B i j k) (wT A B i j l))

theorem nsq_mul (N : Nat) (A B : CQ) (i j : Nat) :
    nsq (qMul N A B i j) = sQ N (fun k => sQ N (fun l => T4 A B i j k l)) := by
  show ratR.add (ratR.mul (sQ N (fun k => uT A B i j k)) (sQ N (fun k => uT A B i j k)))
    (ratR.mul (sQ N (fun k => wT A B i j k)) (sQ N (fun k => wT A B i j k))) = _
  rw [sQ_mulsum, sQ_mulsum]
  exact (sQ_add2 N N _ _).symm

/-- the real part of (A*A)_kl, term i -/
def rA (A : CQ) (k l i : Nat) : Q := ratR.add (ratR.mul (A i k).1 (A i l).1) (ratR.mul (A i k).2 (A i l).2)
/-- the imaginary part of (A*A)_kl, term i -/
def mA (A : CQ) (k l i : Nat) : Q := ratR.add (ratR.mul (A i k).1 (A i l).2) (ratR.neg (ratR.mul (A i k).2 (A i l).1))
/-- the real part of (BB*)_lk, term j -/
def rB (B : CQ) (l k j : Nat) : Q := ratR.add (ratR.mul (B l j).1 (B k j).1) (ratR.mul (B l j).2 (B k j).2)
/-- the imaginary part of (BB*)_lk, term j -/
def mB (B : CQ) (l k j : Nat) : Q := ratR.add (ratR.mul (B l j).2 (B k j).1) (ratR.neg (ratR.mul (B l j).1 (B k j).2))

theorem AsA_eq (N : Nat) (A : CQ) (k l : Nat) :
    qMul N (qStar A) A k l = (sQ N (fun i => rA A k l i), sQ N (fun i => mA A k l i)) := by
  show (sQ N _, sQ N _) = (sQ N _, sQ N _)
  rw [sQ_ext N _ (fun i => rA A k l i) (fun i => by
      show ratR.add (ratR.mul (A i k).1 (A i l).1) (ratR.neg (ratR.mul (ratR.neg (A i k).2) (A i l).2)) =
        ratR.add (ratR.mul (A i k).1 (A i l).1) (ratR.mul (A i k).2 (A i l).2)
      generalize (A i k).1 = a; generalize (A i k).2 = b; generalize (A i l).1 = c; generalize (A i l).2 = d
      lib_ring),
    sQ_ext N (fun i => ratR.add (ratR.mul (qStar A k i).1 (A i l).2) (ratR.mul (qStar A k i).2 (A i l).1))
      (fun i => mA A k l i) (fun i => by
      show ratR.add (ratR.mul (A i k).1 (A i l).2) (ratR.mul (ratR.neg (A i k).2) (A i l).1) =
        ratR.add (ratR.mul (A i k).1 (A i l).2) (ratR.neg (ratR.mul (A i k).2 (A i l).1))
      generalize (A i k).1 = a; generalize (A i k).2 = b; generalize (A i l).1 = c; generalize (A i l).2 = d
      lib_ring)]

theorem BBs_eq (N : Nat) (B : CQ) (l k : Nat) :
    qMul N B (qStar B) l k = (sQ N (fun j => rB B l k j), sQ N (fun j => mB B l k j)) := by
  show (sQ N _, sQ N _) = (sQ N _, sQ N _)
  rw [sQ_ext N _ (fun j => rB B l k j) (fun j => by
      show ratR.add (ratR.mul (B l j).1 (B k j).1) (ratR.neg (ratR.mul (B l j).2 (ratR.neg (B k j).2))) =
        ratR.add (ratR.mul (B l j).1 (B k j).1) (ratR.mul (B l j).2 (B k j).2)
      generalize (B l j).1 = a; generalize (B l j).2 = b; generalize (B k j).1 = c; generalize (B k j).2 = d
      lib_ring),
    sQ_ext N (fun j => ratR.add (ratR.mul (B l j).1 (qStar B j k).2) (ratR.mul (B l j).2 (qStar B j k).1))
      (fun j => mB B l k j) (fun j => by
      show ratR.add (ratR.mul (B l j).1 (ratR.neg (B k j).2)) (ratR.mul (B l j).2 (B k j).1) =
        ratR.add (ratR.mul (B l j).2 (B k j).1) (ratR.neg (ratR.mul (B l j).1 (B k j).2))
      generalize (B l j).1 = a; generalize (B l j).2 = b; generalize (B k j).1 = c; generalize (B k j).2 = d
      lib_ring)]

theorem reProd_sum (N : Nat) (A B : CQ) (k l : Nat) :
    reProd (qMul N (qStar A) A k l) (qMul N B (qStar B) l k) = sQ N (fun i => sQ N (fun j => T4 A B i j k l)) := by
  rw [AsA_eq, BBs_eq]
  show ratR.add (ratR.mul (sQ N (fun i => rA A k l i)) (sQ N (fun j => rB B l k j)))
    (ratR.neg (ratR.mul (sQ N (fun i => mA A k l i)) (sQ N (fun j => mB B l k j)))) = _
  rw [sQ_mulsum, sQ_mulsum, ← sQ_neg2, ← sQ_add2]
  refine sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun j => ?_))
  show ratR.add (ratR.mul (rA A k l i) (rB B l k j)) (ratR.neg (ratR.mul (mA A k l i) (mB B l k j))) = T4 A B i j k l
  unfold rA rB mA mB T4 uT wT
  generalize (A i k).1 = a1; generalize (A i k).2 = a2; generalize (A i l).1 = a3; generalize (A i l).2 = a4
  generalize (B k j).1 = b1; generalize (B k j).2 = b2; generalize (B l j).1 = b3; generalize (B l j).2 = b4
  lib_ring

/-- **‖AB‖² = Σ_kl Re((A*A)_kl (BB*)_lk)** -/
theorem fro_mul (N : Nat) (A B : CQ) :
    fro N (qMul N A B) = sQ N (fun k => sQ N (fun l => reProd (qMul N (qStar A) A k l) (qMul N B (qStar B) l k))) := by
  unfold fro
  exact (sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun j => nsq_mul N A B i j))).trans ((sQ_swap4 N (T4 A B)).trans
    (sQ_ext N _ _ (fun k => sQ_ext N _ _ (fun l => (reProd_sum N A B k l).symm))))

/-! ## the gap ‖AB‖² − ‖B‖² as a combination of the unitarity defects of A -/

theorem sQ_ext_lt : ∀ (n : Nat) (f g : Nat → Q), (∀ k, k < n → f k = g k) → sQ n f = sQ n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, e => by
    rw [sQ_succ, sQ_succ, sQ_ext_lt n f g (fun k hk => e k (Nat.lt_succ_of_lt hk)), e n (Nat.lt_succ_self n)]

theorem sQ_zero_lt (n : Nat) (f : Nat → Q) (h : ∀ k, k < n → f k = ratR.zero) : sQ n f = ratR.zero :=
  (sQ_ext_lt n f (fun _ => ratR.zero) h).trans (sum_zero SQ (rng n))

/-- Kronecker δ -/
def dl (k l : Nat) : Q := cond (Nat.beq k l) ratR.one ratR.zero

theorem beq_refl' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl' n

theorem dl_self (k : Nat) : dl k k = ratR.one := by
  unfold dl; rw [beq_refl']; rfl

theorem dl_ne (k l : Nat) (h : k ≠ l) : dl k l = ratR.zero := by
  unfold dl
  cases e : Nat.beq k l with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem sQ_delta (f : Nat → Q) : ∀ (n k : Nat), k < n → sQ n (fun l => ratR.mul (dl k l) (f l)) = f k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    rw [sQ_succ]
    cases Nat.lt_or_ge k n with
    | inl hl =>
      rw [sQ_delta f n k hl, dl_ne k n (Nat.ne_of_lt hl)]
      generalize f k = x; generalize f n = y
      lib_ring
    | inr hg =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
      subst e
      rw [sQ_zero_lt k _ (fun l hl => by
        show ratR.mul (dl k l) (f l) = ratR.zero
        rw [dl_ne k l (fun e => Nat.lt_irrefl l (by rw [e] at hl; exact hl))]
        generalize f l = x
        lib_ring), dl_self]
      generalize f k = x
      lib_ring

theorem sQ_diag (n : Nat) (g : Nat → Nat → Q) :
    sQ n (fun k => sQ n (fun l => ratR.mul (dl k l) (g k l))) = sQ n (fun k => g k k) :=
  sQ_ext_lt n _ _ (fun k hk => sQ_delta (g k) n k hk)

/-- the defect term: (Re P_kl − δ_kl) Re M_lk − Im P_kl Im M_lk -/
def eT (P M : CQ) (k l : Nat) : Q :=
  ratR.add (ratR.mul (ratR.add (P k l).1 (ratR.neg (dl k l))) (M l k).1) (ratR.neg (ratR.mul (P k l).2 (M l k).2))

/-- **‖AB‖² = Σ_kl [(Re(A*A)_kl − δ_kl) Re(BB*)_lk − Im(A*A)_kl Im(BB*)_lk] + ‖B‖²** -/
theorem fro_mul_gap (N : Nat) (A B : CQ) :
    fro N (qMul N A B) =
      ratR.add (sQ N (fun k => sQ N (fun l => eT (qMul N (qStar A) A) (qMul N B (qStar B)) k l))) (fro N B) := by
  rw [fro_mul]
  have e1 : ∀ k l, reProd (qMul N (qStar A) A k l) (qMul N B (qStar B) l k) =
      ratR.add (eT (qMul N (qStar A) A) (qMul N B (qStar B)) k l)
        (ratR.mul (dl k l) (qMul N B (qStar B) l k).1) := fun k l => by
    unfold reProd eT
    generalize (qMul N (qStar A) A k l).1 = a; generalize (qMul N (qStar A) A k l).2 = b
    generalize (qMul N B (qStar B) l k).1 = c; generalize (qMul N B (qStar B) l k).2 = d
    generalize dl k l = x
    lib_ring
  have e2 : sQ N (fun k => (qMul N B (qStar B) k k).1) = fro N B := sQ_ext N _ _ (fun k => by
    rw [BBs_eq]
    exact sQ_ext N _ _ (fun j => rfl))
  rw [sQ_ext N _ _ (fun k => sQ_ext N _ _ (fun l => e1 k l)), sQ_add2,
    sQ_diag N (fun k l => (qMul N B (qStar B) l k).1), e2]

/-! ## the plaquette trace -/

theorem sQ_mulc (n : Nat) (f : Nat → Q) (c : Q) : ratR.mul (sQ n f) c = sQ n (fun k => ratR.mul (f k) c) :=
  sum_mul SQ c f (rng n)

/-- the term X_ik C_lk D_il of Re tr(X C* D*) -/
def t3 (X C D : CQ) (i l k : Nat) : Q :=
  ratR.add (ratR.add (ratR.mul (ratR.mul (X i k).1 (C l k).1) (D i l).1) (ratR.mul (ratR.mul (X i k).2 (C l k).2) (D i l).1))
    (ratR.add (ratR.neg (ratR.mul (ratR.mul (X i k).1 (C l k).2) (D i l).2))
      (ratR.mul (ratR.mul (X i k).2 (C l k).1) (D i l).2))

theorem tr_left (N : Nat) (X C D : CQ) :
    rtr N (qMul N (qMul N X (qStar C)) (qStar D)) = sQ N (fun i => sQ N (fun l => sQ N (fun k => t3 X C D i l k))) := by
  unfold rtr
  refine sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun l => ?_))
  show ratR.add (ratR.mul (sQ N (fun k => ratR.add (ratR.mul (X i k).1 (C l k).1) (ratR.neg (ratR.mul (X i k).2 (ratR.neg (C l k).2)))))
      (D i l).1) (ratR.neg (ratR.mul (sQ N (fun k => ratR.add (ratR.mul (X i k).1 (ratR.neg (C l k).2)) (ratR.mul (X i k).2 (C l k).1)))
      (ratR.neg (D i l).2))) = _
  rw [sQ_mulc, sQ_mulc, ← sQ_neg, ← sQ_add]
  refine sQ_ext N _ _ (fun k => ?_)
  show _ = t3 X C D i l k
  unfold t3
  generalize (X i k).1 = a; generalize (X i k).2 = b; generalize (C l k).1 = c; generalize (C l k).2 = d
  generalize (D i l).1 = e; generalize (D i l).2 = f
  lib_ring

theorem tr_right (N : Nat) (X C D : CQ) :
    rtr N (qMul N X (qStar (qMul N D C))) = sQ N (fun i => sQ N (fun k => sQ N (fun l => t3 X C D i l k))) := by
  rw [rtr_XYs]
  refine sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun k => ?_))
  show ratR.add (ratR.mul (X i k).1 (sQ N (fun l => ratR.add (ratR.mul (D i l).1 (C l k).1) (ratR.neg (ratR.mul (D i l).2 (C l k).2)))))
    (ratR.mul (X i k).2 (sQ N (fun l => ratR.add (ratR.mul (D i l).1 (C l k).2) (ratR.mul (D i l).2 (C l k).1)))) = _
  rw [← sQ_mul, ← sQ_mul, ← sQ_add]
  refine sQ_ext N _ _ (fun l => ?_)
  show _ = t3 X C D i l k
  unfold t3
  generalize (X i k).1 = a; generalize (X i k).2 = b; generalize (C l k).1 = c; generalize (C l k).2 = d
  generalize (D i l).1 = e; generalize (D i l).2 = f
  lib_ring

/-- **Re tr((X C*) D*) = Re tr(X (D C)*)** -/
theorem tr_plaq (N : Nat) (X C D : CQ) :
    rtr N (qMul N (qMul N X (qStar C)) (qStar D)) = rtr N (qMul N X (qStar (qMul N D C))) := by
  rw [tr_left, tr_right]
  exact sQ_ext N _ _ (fun i => sQ_swap N N (fun l k => t3 X C D i l k))

/-! ## the plaquette gap as a sum of squares plus unitarity defects -/

/-- Σ_{k<N} 1 -/
def nQ (N : Nat) : Q := sQ N (fun _ => ratR.one)

/-- the unitarity defect of B on the diagonal: Re(B*B)_kk − 1 -/
def dgB (N : Nat) (B : CQ) (k : Nat) : Q := ratR.add (qMul N (qStar B) B k k).1 (ratR.neg ratR.one)

/-- ‖B‖² = Σ_k Re(B*B)_kk -/
theorem fro_diag (N : Nat) (B : CQ) : fro N B = sQ N (fun k => (qMul N (qStar B) B k k).1) := by
  refine ((sQ_swap N N (fun i j => nsq (B i j))).trans (sQ_ext N _ _ (fun j => ?_)))
  rw [AsA_eq]
  exact sQ_ext N _ _ (fun i => rfl)

/-- ‖B‖² = Σ_k (Re(B*B)_kk − 1) + N -/
theorem fro_dg (N : Nat) (B : CQ) : fro N B = ratR.add (sQ N (fun k => dgB N B k)) (nQ N) := by
  rw [fro_diag]
  unfold dgB nQ
  rw [sQ_add, sQ_neg]
  generalize sQ N (fun k => (qMul N (qStar B) B k k).1) = x; generalize sQ N (fun _ => ratR.one) = n
  lib_ring

/-- the defect of the product AB: ‖AB‖² − N = defP A B -/
def defP (N : Nat) (A B : CQ) : Q :=
  ratR.add (sQ N (fun k => sQ N (fun l => eT (qMul N (qStar A) A) (qMul N B (qStar B)) k l))) (sQ N (fun k => dgB N B k))

theorem fro_AB (N : Nat) (A B : CQ) : fro N (qMul N A B) = ratR.add (defP N A B) (nQ N) := by
  rw [fro_mul_gap, fro_dg]
  unfold defP
  generalize sQ N (fun k => sQ N (fun l => eT (qMul N (qStar A) A) (qMul N B (qStar B)) k l)) = x
  generalize sQ N (fun k => dgB N B k) = y; generalize nQ N = n
  lib_ring

/-- **2N − 2 Re tr(A B C* D*) = ‖AB − DC‖² − defP A B − defP D C** -/
theorem plaq_gap (N : Nat) (A B C D : CQ) :
    ratR.add (nQ N) (nQ N) =
      ratR.add (ratR.add (rtr N (qMul N (qMul N (qMul N A B) (qStar C)) (qStar D)))
        (rtr N (qMul N (qMul N (qMul N A B) (qStar C)) (qStar D))))
        (ratR.add (fro N (qSub (qMul N A B) (qMul N D C))) (ratR.neg (ratR.add (defP N A B) (defP N D C)))) := by
  rw [tr_plaq, trace_gap N (qMul N A B) (qMul N D C) (nQ N), fro_AB, fro_AB]
  generalize rtr N (qMul N (qMul N A B) (qStar (qMul N D C))) = t
  generalize fro N (qSub (qMul N A B) (qMul N D C)) = f
  generalize defP N A B = x; generalize defP N D C = y; generalize nQ N = n
  lib_ring

end PlaqAlg

#print axioms PlaqAlg.evP_sumR
#print axioms PlaqAlg.ev_cmMul
#print axioms PlaqAlg.ev_cmStar
#print axioms PlaqAlg.rtr_XYs
#print axioms PlaqAlg.fro_sub
#print axioms PlaqAlg.trace_gap
#print axioms PlaqAlg.sQ_swap4
#print axioms PlaqAlg.reProd_sum
#print axioms PlaqAlg.fro_mul
#print axioms PlaqAlg.sQ_delta
#print axioms PlaqAlg.fro_mul_gap
#print axioms PlaqAlg.tr_plaq
#print axioms PlaqAlg.fro_dg
#print axioms PlaqAlg.fro_AB
#print axioms PlaqAlg.plaq_gap
