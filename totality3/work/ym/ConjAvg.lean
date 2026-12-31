/-
  ym/ConjAvg — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 34a): the average of a monomial over the conjugations
  x ↦ h̄ x h of the quaternions is a polynomial in the real part and the square of the length of the imaginary part.
    tv, T       the coordinates of h̄ x h, and as polynomials in h
    M           the average of the monomial m of the coordinates
    cA          **M(q̄ x q) = |q|^(2 deg) M(x) for every q, not only for unit q** (the scaled rotation formula of HaarScale)
    red         so M(x) = M(x₀, r, 0, 0) when the imaginary part has the rational length r: no square root of a rational is needed
    evn         M(x₀, r, 0, 0) = M(x₀, -r, 0, 0)
    eo, ax      so M(x₀, r, 0, 0) is a polynomial G in x₀ and r²
    avg         **M(x) = G(x₀, x₁² + x₂² + x₃²) for every rational x**: on a line there are infinitely many points with r rational
  The averages are written as sums over the points of ym/CubSph.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CubSph
import ym.RpTwist
import ym.IdThmR
import lib.Poly
import lib.RatField

namespace ConjAvg

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.HaarScale Open.YangMillsC.GaussRotS SphPos LeftInv SphStrict
open HomPos (pt4)
open UVRec GaussSum CellLoss CubLink
open GaussQuat (qL nrm)

def dbl (x : Q) : Q := ratR.add x x

/-- the coordinates of h̄ x h -/
def tv0 (h x : Nat → Q) : Q := ratR.add (ratR.mul (x 0) (ratR.mul (h 0) (h 0))) (ratR.add (ratR.mul (x 0) (ratR.mul (h 1) (h 1))) (ratR.add (ratR.mul (x 0) (ratR.mul (h 2) (h 2))) (ratR.mul (x 0) (ratR.mul (h 3) (h 3)))))
def tv1 (h x : Nat → Q) : Q :=
  ratR.add (ratR.mul (x 1) (ratR.mul (h 0) (h 0))) (ratR.add (ratR.mul (x 1) (ratR.mul (h 1) (h 1))) (ratR.add (ratR.mul (ratR.neg (x 1)) (ratR.mul (h 2) (h 2))) (ratR.add (ratR.mul (ratR.neg (x 1)) (ratR.mul (h 3) (h 3)))
    (ratR.add (ratR.mul (dbl (x 2)) (ratR.mul (h 1) (h 2))) (ratR.add (ratR.mul (dbl (x 2)) (ratR.mul (h 0) (h 3))) (ratR.add (ratR.mul (dbl (x 3)) (ratR.mul (h 1) (h 3))) (ratR.mul (ratR.neg (dbl (x 3))) (ratR.mul (h 0) (h 2)))))))))
def tv2 (h x : Nat → Q) : Q :=
  ratR.add (ratR.mul (x 2) (ratR.mul (h 0) (h 0))) (ratR.add (ratR.mul (ratR.neg (x 2)) (ratR.mul (h 1) (h 1))) (ratR.add (ratR.mul (x 2) (ratR.mul (h 2) (h 2))) (ratR.add (ratR.mul (ratR.neg (x 2)) (ratR.mul (h 3) (h 3)))
    (ratR.add (ratR.mul (dbl (x 1)) (ratR.mul (h 1) (h 2))) (ratR.add (ratR.mul (ratR.neg (dbl (x 1))) (ratR.mul (h 0) (h 3))) (ratR.add (ratR.mul (dbl (x 3)) (ratR.mul (h 2) (h 3))) (ratR.mul (dbl (x 3)) (ratR.mul (h 0) (h 1)))))))))
def tv3 (h x : Nat → Q) : Q :=
  ratR.add (ratR.mul (x 3) (ratR.mul (h 0) (h 0))) (ratR.add (ratR.mul (ratR.neg (x 3)) (ratR.mul (h 1) (h 1))) (ratR.add (ratR.mul (ratR.neg (x 3)) (ratR.mul (h 2) (h 2))) (ratR.add (ratR.mul (x 3) (ratR.mul (h 3) (h 3)))
    (ratR.add (ratR.mul (dbl (x 1)) (ratR.mul (h 1) (h 3))) (ratR.add (ratR.mul (dbl (x 1)) (ratR.mul (h 0) (h 2))) (ratR.add (ratR.mul (dbl (x 2)) (ratR.mul (h 2) (h 3))) (ratR.mul (ratR.neg (dbl (x 2))) (ratR.mul (h 0) (h 1)))))))))
def tv (h x : Nat → Q) : Nat → Q := pt4 (tv0 h x) (tv1 h x) (tv2 h x) (tv3 h x)

/-- the same as polynomials in h -/
def T (x : Nat → Q) : Nat → MP
  | 0 => [(x 0, [0, 0]), (x 0, [1, 1]), (x 0, [2, 2]), (x 0, [3, 3])]
  | 1 => [(x 1, [0, 0]), (x 1, [1, 1]), (ratR.neg (x 1), [2, 2]), (ratR.neg (x 1), [3, 3]), (dbl (x 2), [1, 2]), (dbl (x 2), [0, 3]), (dbl (x 3), [1, 3]), (ratR.neg (dbl (x 3)), [0, 2])]
  | 2 => [(x 2, [0, 0]), (ratR.neg (x 2), [1, 1]), (x 2, [2, 2]), (ratR.neg (x 2), [3, 3]), (dbl (x 1), [1, 2]), (ratR.neg (dbl (x 1)), [0, 3]), (dbl (x 3), [2, 3]), (dbl (x 3), [0, 1])]
  | _ + 3 => [(x 3, [0, 0]), (ratR.neg (x 3), [1, 1]), (ratR.neg (x 3), [2, 2]), (x 3, [3, 3]), (dbl (x 1), [1, 3]), (dbl (x 1), [0, 2]), (dbl (x 2), [2, 3]), (ratR.neg (dbl (x 2)), [0, 1])]

theorem ev2 (ρ : Nat → Q) (c : Q) (i j : Nat) (r : MP) : evP ρ ((c, [i, j]) :: r) = ratR.add (ratR.mul c (ratR.mul (ρ i) (ρ j))) (evP ρ r) := by
  show ratR.add (ratR.mul c (ratR.mul (ρ i) (ratR.mul (ρ j) ratR.one))) (evP ρ r) = _
  rw [ratR.mul_comm (ρ j) ratR.one, ratR.one_mul]
theorem ev1 (ρ : Nat → Q) (c : Q) (i j : Nat) : evP ρ [(c, [i, j])] = ratR.mul c (ratR.mul (ρ i) (ρ j)) := by
  rw [ev2]
  show ratR.add _ ratR.zero = _
  generalize ratR.mul c (ratR.mul (ρ i) (ρ j)) = x
  lib_ring

theorem ev_T (h x : Nat → Q) : ∀ k, evP h (T x k) = tv h x k
  | 0 => by
    show evP h [(x 0, [0, 0]), (x 0, [1, 1]), (x 0, [2, 2]), (x 0, [3, 3])] = tv0 h x
    rw [ev2, ev2, ev2, ev1]
    rfl
  | 1 => by
    show evP h [(x 1, [0, 0]), (x 1, [1, 1]), (ratR.neg (x 1), [2, 2]), (ratR.neg (x 1), [3, 3]), (dbl (x 2), [1, 2]), (dbl (x 2), [0, 3]), (dbl (x 3), [1, 3]), (ratR.neg (dbl (x 3)), [0, 2])] = tv1 h x
    rw [ev2, ev2, ev2, ev2, ev2, ev2, ev2, ev1]
    rfl
  | 2 => by
    show evP h [(x 2, [0, 0]), (ratR.neg (x 2), [1, 1]), (x 2, [2, 2]), (ratR.neg (x 2), [3, 3]), (dbl (x 1), [1, 2]), (ratR.neg (dbl (x 1)), [0, 3]), (dbl (x 3), [2, 3]), (dbl (x 3), [0, 1])] = tv2 h x
    rw [ev2, ev2, ev2, ev2, ev2, ev2, ev2, ev1]
    rfl
  | _ + 3 => by
    show evP h [(x 3, [0, 0]), (ratR.neg (x 3), [1, 1]), (ratR.neg (x 3), [2, 2]), (x 3, [3, 3]), (dbl (x 1), [1, 3]), (dbl (x 1), [0, 2]), (dbl (x 2), [2, 3]), (ratR.neg (dbl (x 2)), [0, 1])] = tv3 h x
    rw [ev2, ev2, ev2, ev2, ev2, ev2, ev2, ev1]
    rfl

/-! ## the degree -/

def HL (s : Nat) (P : MP) : Prop := ∀ t, t ∈ P → t.2.length = s

theorem hl_co (s : Nat) (c : Q) (m : List Nat) (r : MP) (h : m.length = s) (hr : HL s r) : HL s ((c, m) :: r) := fun t ht => by
  cases ht with
  | head => exact h
  | tail _ k => exact hr t k
theorem hl_ni (s : Nat) : HL s [] := fun _ k => nomatch k

theorem hl_T (x : Nat → Q) : ∀ k, HL 2 (T x k)
  | 0 => hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_ni _))))
  | 1 => hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_ni _))))))))
  | 2 => hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_ni _))))))))
  | _ + 3 => hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_co _ _ _ _ rfl (hl_ni _))))))))

theorem v2 (i j : Nat) (hi : i < 4) (hj : j < 4) (v : Nat) (h : v ∈ [i, j]) : v < 4 := by
  cases h with
  | head => exact hi
  | tail _ k => cases k with
    | head => exact hj
    | tail _ k => exact nomatch k
theorem vc (c : Q) (i j : Nat) (r : MP) (hi : i < 4) (hj : j < 4) (hr : MPIdent.VarsLt 4 r) : MPIdent.VarsLt 4 ((c, [i, j]) :: r) := fun t ht => by
  cases ht with
  | head => exact v2 i j hi hj
  | tail _ k => exact hr t k
theorem vn : MPIdent.VarsLt 4 ([] : MP) := fun _ k => nomatch k

theorem vl_T (x : Nat → Q) : ∀ k, MPIdent.VarsLt 4 (T x k)
  | 0 => vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) vn)))
  | 1 => vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) vn)))))))
  | 2 => vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) vn)))))))
  | _ + 3 => vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) (vc _ _ _ _ (by decide) (by decide) vn)))))))

theorem hl_ap (s : Nat) (P S : MP) (h : HL s P) (h' : HL s S) : HL s (P ++ S) := fun t ht => by
  cases MPIdent.mem_app_or ht with
  | inl a => exact h t a
  | inr a => exact h' t a
theorem len_ap : ∀ a b : List Nat, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_ap a b, Nat.add_right_comm]
theorem hl_sc (c : Q) (m : List Nat) (s : Nat) : ∀ P : MP, HL s P → HL (m.length + s) (mpScale c m P)
  | [], _ => hl_ni _
  | (d, n) :: r, h => hl_co _ _ _ _ ((len_ap m n).trans (congrArg (m.length + ·) (h (d, n) (List.Mem.head _)))) (hl_sc c m s r (fun t ht => h t (List.Mem.tail _ ht)))
theorem hl_mu (a b : Nat) (S : MP) (hS : HL b S) : ∀ P : MP, HL a P → HL (a + b) (mpMul P S)
  | [], _ => hl_ni _
  | (c, m) :: r, h => hl_ap _ _ _ (by
      have q := hl_sc c m b S hS
      rw [show m.length = a from h (c, m) (List.Mem.head _)] at q
      exact q) (hl_mu a b S hS r (fun t ht => h t (List.Mem.tail _ ht)))

theorem hl_sm (x : Nat → Q) : ∀ m : List Nat, HL (m.length * 2) (substMono (T x) m)
  | [] => hl_co _ _ _ _ rfl (hl_ni _)
  | v :: m => by
    have q := hl_mu 2 (m.length * 2) _ (hl_sm x m) _ (hl_T x v)
    show HL ((m.length + 1) * 2) _
    rw [Nat.succ_mul, Nat.add_comm]
    exact q
theorem vl_sm (x : Nat → Q) : ∀ m : List Nat, MPIdent.VarsLt 4 (substMono (T x) m)
  | [] => MPIdent.vl_C 4 _
  | v :: m => MPIdent.vl_mul (vl_sm x m) (vl_T x v)
theorem ev_sm (h x : Nat → Q) (m : List Nat) : evP h (substMono (T x) m) = evMono (tv h x) m := by
  rw [evP_substMono]
  exact Open.YangMillsC.HaarInv.evMono_ext (ev_T h x) m

/-- the average of a monomial -/
def M (x : Nat → Q) (m : List Nat) : Q := momP (substMono (T x) m)

theorem mom_co (d : Q) (m : List Nat) (r : MP) : momP ((d, m) :: r) = ratR.add (ratR.mul d (momP [(oneQ, m)])) (momP r) := by
  refine (HaarLin.momP_app [(d, m)] r).trans (congrArg (fun t => ratR.add t (momP r)) ?_)
  refine Eq.trans ?_ (HaarLin.momP_scale d [(oneQ, m)])
  show momP [(d, m)] = momP [(ratR.mul d ratR.one, m)]
  rw [ratR.mul_comm, ratR.one_mul]

theorem sumW_h (c : Q) (s : Nat) : ∀ F : MP, HL s F → sumW c F = ratR.mul (wpow ratR c s) (momP F)
  | [], _ => by
    show ratR.zero = ratR.mul (wpow ratR c s) ratR.zero
    generalize wpow ratR c s = x
    lib_ring
  | (d, m) :: r, h => by
    show ratR.add (ratR.mul d (ratR.mul (wpow ratR c m.length) (momP [(oneQ, m)]))) (sumW c r) = _
    rw [mom_co d m r, sumW_h c s r (fun t ht => h t (List.Mem.tail _ ht)), show m.length = s from h (d, m) (List.Mem.head _)]
    generalize wpow ratR c s = x
    generalize momP [(oneQ, m)] = y
    generalize momP r = z
    lib_ring

/-! ## conjugation by a quaternion of any length -/

theorem comp (q ρ x : Nat → Q) : ∀ k, tv (lm q ρ) x k = tv ρ (tv q x) k
  | 0 => by
    show tv0 (lm q ρ) x = tv0 ρ (tv q x)
    unfold tv0
    rw [show tv q x 0 = tv0 q x from rfl, lm0, lm1, lm2, lm3]
    unfold tv0
    lib_ring
  | 1 => by
    show tv1 (lm q ρ) x = tv1 ρ (tv q x)
    unfold tv1
    rw [show tv q x 1 = tv1 q x from rfl, show tv q x 2 = tv2 q x from rfl, show tv q x 3 = tv3 q x from rfl, lm0, lm1, lm2, lm3]
    unfold tv1 tv2 tv3 dbl
    lib_ring
  | 2 => by
    show tv2 (lm q ρ) x = tv2 ρ (tv q x)
    unfold tv2
    rw [show tv q x 1 = tv1 q x from rfl, show tv q x 2 = tv2 q x from rfl, show tv q x 3 = tv3 q x from rfl, lm0, lm1, lm2, lm3]
    unfold tv1 tv2 tv3 dbl
    lib_ring
  | _ + 3 => by
    show tv3 (lm q ρ) x = tv3 ρ (tv q x)
    unfold tv3
    rw [show tv q x 1 = tv1 q x from rfl, show tv q x 2 = tv2 q x from rfl, show tv q x 3 = tv3 q x from rfl, lm0, lm1, lm2, lm3]
    unfold tv1 tv2 tv3 dbl
    lib_ring

/-- **the average at q̄ x q** -/
theorem cA (q x : Nat → Q) (m : List Nat) : M (tv q x) m = ratR.mul (wpow ratR (n4 q) (m.length * 2)) (M x m) := by
  have o := qL_orthS ratR (q 0) (q 1) (q 2) (q 3)
  have n : nrm ratR (q 0) (q 1) (q 2) (q 3) = n4 q := by
    unfold nrm n4
    lib_ring
  rw [n] at o
  refine Eq.trans ?_ ((momP_subst _ (n4 q) o _ (vl_sm x m)).trans (sumW_h _ _ _ (hl_sm x m)))
  refine mom_unit _ _ (vl_sm _ m) (MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) _) (fun ρ _ => ?_)
  rw [evP_subst, ev_sm]
  refine Eq.trans ?_ (ev_sm (lm q ρ) x m).symm
  exact (Open.YangMillsC.HaarInv.evMono_ext (comp q ρ x) m).symm

theorem M_ext (x y : Nat → Q) (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) (m : List Nat) : M x m = M y m := by
  refine mom_unit _ _ (vl_sm _ m) (vl_sm _ m) (fun ρ _ => ?_)
  rw [ev_sm, ev_sm]
  refine Open.YangMillsC.HaarInv.evMono_ext (fun k => ?_) m
  unfold tv tv0 tv1 tv2 tv3
  rw [h0, h1, h2, h3]

theorem tv_sc (c : Q) (h x : Nat → Q) : ∀ k, tv h (fun i => ratR.mul c (x i)) k = ratR.mul c (tv h x k)
  | 0 => by
    show tv0 h (fun i => ratR.mul c (x i)) = ratR.mul c (tv0 h x)
    unfold tv0
    try dsimp only
    lib_ring
  | 1 => by
    show tv1 h (fun i => ratR.mul c (x i)) = ratR.mul c (tv1 h x)
    unfold tv1 dbl
    try dsimp only
    lib_ring
  | 2 => by
    show tv2 h (fun i => ratR.mul c (x i)) = ratR.mul c (tv2 h x)
    unfold tv2 dbl
    try dsimp only
    lib_ring
  | _ + 3 => by
    show tv3 h (fun i => ratR.mul c (x i)) = ratR.mul c (tv3 h x)
    unfold tv3 dbl
    try dsimp only
    lib_ring

theorem mo_sc (c : Q) (f : Nat → Q) : ∀ m : List Nat, evMono (fun k => ratR.mul c (f k)) m = ratR.mul (wpow ratR c (m.length * 2)) (evMono f m)
  | [] => (ratR.one_mul _).symm
  | v :: m => by
    show ratR.mul (ratR.mul c (f v)) (evMono (fun k => ratR.mul c (f k)) m) = ratR.mul (wpow ratR c ((m.length + 1) * 2)) (ratR.mul (f v) (evMono f m))
    rw [mo_sc c f m, show (m.length + 1) * 2 = m.length * 2 + 2 from Nat.succ_mul _ _]
    show _ = ratR.mul (ratR.mul c (wpow ratR c (m.length * 2))) _
    generalize wpow ratR c (m.length * 2) = y
    generalize evMono f m = z
    lib_ring

theorem M_sc (c : Q) (x : Nat → Q) (m : List Nat) : M (fun i => ratR.mul c (x i)) m = ratR.mul (wpow ratR c (m.length * 2)) (M x m) := by
  refine Eq.trans ?_ (HaarLin.momP_scale (wpow ratR c (m.length * 2)) (substMono (T x) m))
  refine mom_unit _ _ (vl_sm _ m) (MPIdent.vl_scale _ (m := []) (fun _ k => nomatch k) (vl_sm x m)) (fun ρ _ => ?_)
  rw [ev_sm, SphGram.ev_s, ev_sm]
  exact (Open.YangMillsC.HaarInv.evMono_ext (tv_sc c ρ x) m).trans (mo_sc c (tv ρ x) m)

theorem wp_ne (c : Q) (h : c ≠ ratR.zero) : ∀ n, wpow ratR c (n * 2) ≠ ratR.zero
  | 0 => HaarGenS.one_ne
  | n + 1 => fun e => by
    rw [show (n + 1) * 2 = n * 2 + 2 from Nat.succ_mul _ _] at e
    cases LibRat.rat_noZD _ _ (show ratR.mul c (wpow ratR c (n * 2)) = ratR.zero from e) with
    | inl a => exact h a
    | inr a => exact wp_ne c h n a

theorem canc (k a b : Q) (hk : k ≠ ratR.zero) (h : ratR.mul k a = ratR.mul k b) : a = b := by
  have e : ratR.mul k (ratR.add a (ratR.neg b)) = ratR.zero := by
    have e1 : ratR.mul k (ratR.add a (ratR.neg b)) = ratR.add (ratR.mul k a) (ratR.neg (ratR.mul k b)) := by lib_ring
    rw [e1, h]
    generalize ratR.mul k b = z
    lib_ring
  cases LibRat.rat_noZD _ _ e with
  | inl z => exact absurd z hk
  | inr z =>
    have e2 : a = ratR.add (ratR.add a (ratR.neg b)) b := by lib_ring
    rw [e2, z, ratR.zero_add]

def n4k (K b c : Q) : Q := ratR.add (ratR.mul K K) (ratR.add (ratR.mul b b) (ratR.mul c c))

/-- **the imaginary part turned to the first axis** -/
theorem red (x0 a b c r : Q) (h : ratR.add (ratR.mul a a) (ratR.add (ratR.mul b b) (ratR.mul c c)) = ratR.mul r r) (hN : n4k (ratR.add a r) b c ≠ ratR.zero) (m : List Nat) :
    M (pt4 x0 a b c) m = M (pt4 x0 r ratR.zero ratR.zero) m := by
  have z : ratR.add (ratR.add (ratR.mul a a) (ratR.add (ratR.mul b b) (ratR.mul c c))) (ratR.neg (ratR.mul r r)) = ratR.zero := by
    rw [h]
    lib_ring
  have u : ∀ k X Y : Q, X = ratR.add Y (ratR.mul k (ratR.add (ratR.add (ratR.mul a a) (ratR.add (ratR.mul b b) (ratR.mul c c))) (ratR.neg (ratR.mul r r)))) → X = Y := fun k X Y e => by
    rw [e, z]
    lib_ring
  have n : n4 (pt4 ratR.zero (ratR.add a r) b c) = n4k (ratR.add a r) b c := by
    show ratR.add (ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.mul (ratR.add a r) (ratR.add a r))) (ratR.add (ratR.mul b b) (ratR.mul c c)) = _
    unfold n4k
    lib_ring
  have e := cA (pt4 ratR.zero (ratR.add a r) b c) (pt4 x0 a b c) m
  rw [n] at e
  have e' : M (tv (pt4 ratR.zero (ratR.add a r) b c) (pt4 x0 a b c)) m = M (fun i => ratR.mul (n4k (ratR.add a r) b c) (pt4 x0 r ratR.zero ratR.zero i)) m := by
    refine M_ext _ _ ?_ ?_ ?_ ?_ m
    · show tv0 _ _ = ratR.mul (n4k (ratR.add a r) b c) x0
      show ratR.add (ratR.mul x0 (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul x0 (ratR.mul (ratR.add a r) (ratR.add a r))) (ratR.add (ratR.mul x0 (ratR.mul b b)) (ratR.mul x0 (ratR.mul c c)))) = _
      unfold n4k
      lib_ring
    · refine u (ratR.add a r) _ _ ?_
      show ratR.add (ratR.mul a (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul a (ratR.mul (ratR.add a r) (ratR.add a r))) (ratR.add (ratR.mul (ratR.neg a) (ratR.mul b b)) (ratR.add (ratR.mul (ratR.neg a) (ratR.mul c c))
        (ratR.add (ratR.mul (dbl b) (ratR.mul (ratR.add a r) b)) (ratR.add (ratR.mul (dbl b) (ratR.mul ratR.zero c)) (ratR.add (ratR.mul (dbl c) (ratR.mul (ratR.add a r) c)) (ratR.mul (ratR.neg (dbl c)) (ratR.mul ratR.zero b)))))))) =
        ratR.add (ratR.mul (n4k (ratR.add a r) b c) r) _
      unfold n4k dbl
      lib_ring
    · refine u b _ _ ?_
      show ratR.add (ratR.mul b (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (ratR.neg b) (ratR.mul (ratR.add a r) (ratR.add a r))) (ratR.add (ratR.mul b (ratR.mul b b)) (ratR.add (ratR.mul (ratR.neg b) (ratR.mul c c))
        (ratR.add (ratR.mul (dbl a) (ratR.mul (ratR.add a r) b)) (ratR.add (ratR.mul (ratR.neg (dbl a)) (ratR.mul ratR.zero c)) (ratR.add (ratR.mul (dbl c) (ratR.mul b c)) (ratR.mul (dbl c) (ratR.mul ratR.zero (ratR.add a r))))))))) =
        ratR.add (ratR.mul (n4k (ratR.add a r) b c) ratR.zero) _
      unfold n4k dbl
      lib_ring
    · refine u c _ _ ?_
      show ratR.add (ratR.mul c (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (ratR.neg c) (ratR.mul (ratR.add a r) (ratR.add a r))) (ratR.add (ratR.mul (ratR.neg c) (ratR.mul b b)) (ratR.add (ratR.mul c (ratR.mul c c))
        (ratR.add (ratR.mul (dbl a) (ratR.mul (ratR.add a r) c)) (ratR.add (ratR.mul (dbl a) (ratR.mul ratR.zero b)) (ratR.add (ratR.mul (dbl b) (ratR.mul b c)) (ratR.mul (ratR.neg (dbl b)) (ratR.mul ratR.zero (ratR.add a r))))))))) =
        ratR.add (ratR.mul (n4k (ratR.add a r) b c) ratR.zero) _
      unfold n4k dbl
      lib_ring
  rw [e', M_sc] at e
  exact (canc _ _ _ (wp_ne _ hN m.length) e).symm

theorem evn (x0 r : Q) (m : List Nat) : M (pt4 x0 r ratR.zero ratR.zero) m = M (pt4 x0 (ratR.neg r) ratR.zero ratR.zero) m := by
  have e := cA (pt4 ratR.zero ratR.zero ratR.one ratR.zero) (pt4 x0 r ratR.zero ratR.zero) m
  have n : n4 (pt4 ratR.zero ratR.zero ratR.one ratR.zero) = ratR.one := by
    show ratR.add (ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero)) = _
    lib_ring
  rw [n, wpow_one, ratR.one_mul] at e
  rw [← e]
  refine M_ext _ _ ?_ ?_ ?_ ?_ m
  · show ratR.add (ratR.mul x0 (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul x0 (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul x0 (ratR.mul ratR.one ratR.one)) (ratR.mul x0 (ratR.mul ratR.zero ratR.zero)))) = x0
    lib_ring
  · show tv1 _ _ = ratR.neg r
    show ratR.add (ratR.mul r (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul r (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (ratR.neg r) (ratR.mul ratR.one ratR.one)) (ratR.add (ratR.mul (ratR.neg r) (ratR.mul ratR.zero ratR.zero))
        (ratR.add (ratR.mul (dbl ratR.zero) (ratR.mul ratR.zero ratR.one)) (ratR.add (ratR.mul (dbl ratR.zero) (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (dbl ratR.zero) (ratR.mul ratR.zero ratR.zero)) (ratR.mul (ratR.neg (dbl ratR.zero)) (ratR.mul ratR.zero ratR.one)))))))) = _
    unfold dbl
    lib_ring
  · show ratR.add (ratR.mul ratR.zero (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (ratR.neg ratR.zero) (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul ratR.zero (ratR.mul ratR.one ratR.one)) (ratR.add (ratR.mul (ratR.neg ratR.zero) (ratR.mul ratR.zero ratR.zero))
        (ratR.add (ratR.mul (dbl r) (ratR.mul ratR.zero ratR.one)) (ratR.add (ratR.mul (ratR.neg (dbl r)) (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (dbl ratR.zero) (ratR.mul ratR.one ratR.zero)) (ratR.mul (dbl ratR.zero) (ratR.mul ratR.zero ratR.zero)))))))) = ratR.zero
    unfold dbl
    lib_ring
  · show ratR.add (ratR.mul ratR.zero (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (ratR.neg ratR.zero) (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (ratR.neg ratR.zero) (ratR.mul ratR.one ratR.one)) (ratR.add (ratR.mul ratR.zero (ratR.mul ratR.zero ratR.zero))
        (ratR.add (ratR.mul (dbl r) (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul (dbl r) (ratR.mul ratR.zero ratR.one)) (ratR.add (ratR.mul (dbl ratR.zero) (ratR.mul ratR.one ratR.zero)) (ratR.mul (ratR.neg (dbl ratR.zero)) (ratR.mul ratR.zero ratR.zero)))))))) = ratR.zero
    unfold dbl
    lib_ring

theorem P0 (a b c d : Q) : pt4 a b c d 0 = a := rfl
theorem P1 (a b c d : Q) : pt4 a b c d 1 = b := rfl
theorem P2 (a b c d : Q) : pt4 a b c d 2 = c := rfl
theorem P3 (a b c d : Q) : pt4 a b c d 3 = d := rfl

/-! ## a polynomial in x₀ and r² -/

/-- the first axis turned by h -/
def ax1 (h : Nat → Q) : Nat → Q := tv h (pt4 ratR.zero ratR.one ratR.zero ratR.zero)

/-- the even and the odd part in r of a monomial, y = r² -/
def eo (h : Nat → Q) (x0 y : Q) : List Nat → Q × Q
  | [] => (ratR.one, ratR.zero)
  | 0 :: m => (ratR.mul (ratR.mul (n4 h) x0) (eo h x0 y m).1, ratR.mul (ratR.mul (n4 h) x0) (eo h x0 y m).2)
  | (k + 1) :: m => (ratR.mul y (ratR.mul (ax1 h (k + 1)) (eo h x0 y m).2), ratR.mul (ax1 h (k + 1)) (eo h x0 y m).1)

theorem tv_ax (h : Nat → Q) (x0 r : Q) : ∀ k, tv h (pt4 x0 r ratR.zero ratR.zero) (k + 1) = ratR.mul r (ax1 h (k + 1))
  | 0 => by
    show tv1 h _ = ratR.mul r (tv1 h _)
    unfold tv1 dbl
    simp only [P0, P1, P2, P3]
    lib_ring
  | 1 => by
    show tv2 h _ = ratR.mul r (tv2 h _)
    unfold tv2 dbl
    simp only [P0, P1, P2, P3]
    lib_ring
  | _ + 2 => by
    show tv3 h _ = ratR.mul r (tv3 h _)
    unfold tv3 dbl
    simp only [P0, P1, P2, P3]
    lib_ring

theorem mo_eo (h : Nat → Q) (x0 r : Q) : ∀ m : List Nat, evMono (tv h (pt4 x0 r ratR.zero ratR.zero)) m =
    ratR.add (eo h x0 (ratR.mul r r) m).1 (ratR.mul r (eo h x0 (ratR.mul r r) m).2)
  | [] => by
    show ratR.one = ratR.add ratR.one (ratR.mul r ratR.zero)
    lib_ring
  | 0 :: m => by
    show ratR.mul (tv0 h (pt4 x0 r ratR.zero ratR.zero)) (evMono (tv h (pt4 x0 r ratR.zero ratR.zero)) m) = ratR.add (ratR.mul (ratR.mul (n4 h) x0) (eo h x0 (ratR.mul r r) m).1) (ratR.mul r (ratR.mul (ratR.mul (n4 h) x0) (eo h x0 (ratR.mul r r) m).2))
    rw [mo_eo h x0 r m]
    generalize (eo h x0 (ratR.mul r r) m).1 = e
    generalize (eo h x0 (ratR.mul r r) m).2 = o
    unfold tv0 n4
    simp only [P0, P1, P2, P3]
    lib_ring
  | (k + 1) :: m => by
    show ratR.mul (tv h (pt4 x0 r ratR.zero ratR.zero) (k + 1)) (evMono (tv h (pt4 x0 r ratR.zero ratR.zero)) m) =
      ratR.add (ratR.mul (ratR.mul r r) (ratR.mul (ax1 h (k + 1)) (eo h x0 (ratR.mul r r) m).2)) (ratR.mul r (ratR.mul (ax1 h (k + 1)) (eo h x0 (ratR.mul r r) m).1))
    rw [mo_eo h x0 r m, tv_ax]
    generalize (eo h x0 (ratR.mul r r) m).1 = e
    generalize (eo h x0 (ratR.mul r r) m).2 = o
    generalize ax1 h (k + 1) = t
    lib_ring

section
variable (w : (Nat → Q) → Q) (l : List (Nat → Q)) (D : Nat) (hx : ∀ P : MP, MPIdent.VarsLt 4 P → DegLe D P → Ex w l P)

/-- the average over the points -/
def Av (x : Nat → Q) (m : List Nat) : Q := sm ratR (fun h => ratR.mul (w h) (evMono (tv h x) m)) l
/-- the polynomial in x₀ and y -/
def Gm (x0 y : Q) (m : List Nat) : Q := sm ratR (fun h => ratR.mul (w h) (eo h x0 y m).1) l

include hx in
theorem av_M (x : Nat → Q) (m : List Nat) (hm : m.length * 2 ≤ D) : Av w l x m = M x m := by
  refine Eq.trans (sm_cg ratR _ _ (fun h => ?_) l) (hx (substMono (T x) m) (vl_sm x m) (fun t ht => Nat.le_trans (Nat.le_of_eq (hl_sm x m t ht)) hm))
  rw [ev_sm]

theorem av_eo (x0 r : Q) (m : List Nat) : Av w l (pt4 x0 r ratR.zero ratR.zero) m =
    ratR.add (Gm w l x0 (ratR.mul r r) m) (ratR.mul r (sm ratR (fun h => ratR.mul (w h) (eo h x0 (ratR.mul r r) m).2) l)) := by
  rw [← sm_sc]
  refine Eq.trans (sm_cg ratR _ _ (fun h => ?_) l) (sm_ad ratR _ _ l)
  rw [mo_eo]
  generalize (eo h x0 (ratR.mul r r) m).1 = e
  generalize (eo h x0 (ratR.mul r r) m).2 = o
  generalize w h = t
  lib_ring

include hx in
/-- **on the first axis** -/
theorem ax (x0 r : Q) (m : List Nat) (hm : m.length * 2 ≤ D) : Av w l (pt4 x0 r ratR.zero ratR.zero) m = Gm w l x0 (ratR.mul r r) m := by
  have e := (av_M w l D hx (pt4 x0 r ratR.zero ratR.zero) m hm).trans ((evn x0 r m).trans (av_M w l D hx (pt4 x0 (ratR.neg r) ratR.zero ratR.zero) m hm).symm)
  have e1 := av_eo w l x0 r m
  have e2 := av_eo w l x0 (ratR.neg r) m
  rw [show ratR.mul (ratR.neg r) (ratR.neg r) = ratR.mul r r by lib_ring] at e2
  rw [e1, e2] at e
  rw [e1]
  generalize sm ratR (fun h => ratR.mul (w h) (eo h x0 (ratR.mul r r) m).2) l = o at *
  generalize Gm w l x0 (ratR.mul r r) m = g at *
  have z : ratR.mul r o = ratR.zero := by
    refine RadMom.dbl_zero ratR ratO _ ?_
    have e3 : ratR.add (ratR.mul r o) (ratR.mul r o) = ratR.add (ratR.add g (ratR.mul r o)) (ratR.neg (ratR.add g (ratR.mul (ratR.neg r) o))) := by lib_ring
    rw [e3, e]
    generalize ratR.add g (ratR.mul (ratR.neg r) o) = u
    lib_ring
  rw [z]
  lib_ring
end

/-! ## polynomial functions of one variable -/

def PF (f : Q → Q) : Prop := ∃ p : List Q, ∀ t, LibPoly.ev ratR p t = f t

theorem pf_cg (f g : Q → Q) (h : ∀ t, f t = g t) : PF f → PF g := fun ⟨p, e⟩ => ⟨p, fun t => (e t).trans (h t)⟩
theorem pf_c (c : Q) : PF (fun _ => c) := ⟨[c], fun t => by
  show ratR.add c (ratR.mul t ratR.zero) = c
  lib_ring⟩
theorem pf_id : PF (fun t => t) := ⟨[ratR.zero, ratR.one], fun t => by
  show ratR.add ratR.zero (ratR.mul t (ratR.add ratR.one (ratR.mul t ratR.zero))) = t
  lib_ring⟩
theorem pf_ad (f g : Q → Q) : PF f → PF g → PF (fun t => ratR.add (f t) (g t)) := fun ⟨p, e⟩ ⟨q, e'⟩ => ⟨LibPoly.addP ratR p q, fun t => by rw [LibPoly.ev_addP, e, e']⟩
theorem pf_mu (f g : Q → Q) : PF f → PF g → PF (fun t => ratR.mul (f t) (g t)) := fun ⟨p, e⟩ ⟨q, e'⟩ => ⟨LibPoly.mulP ratR p q, fun t => by rw [LibPoly.ev_mulP, e, e']⟩
theorem pf_sm {A : Type} (F : A → Q → Q) (h : ∀ a, PF (F a)) : ∀ l : List A, PF (fun t => sm ratR (fun a => F a t) l)
  | [] => pf_c _
  | a :: l => pf_ad _ _ (h a) (pf_sm F h l)

theorem pf_tv (h : Nat → Q) (x0 b c : Q) : ∀ k, PF (fun a => tv h (pt4 x0 a b c) k)
  | 0 => pf_cg (fun _ => tv0 h (pt4 x0 ratR.zero ratR.zero ratR.zero)) _ (fun _ => rfl) (pf_c _)
  | 1 => pf_cg (fun a => ratR.add (ratR.mul (tv1 h (pt4 ratR.zero ratR.one ratR.zero ratR.zero)) a) (tv1 h (pt4 x0 ratR.zero b c))) _ (fun a => by
      show _ = tv1 h (pt4 x0 a b c)
      unfold tv1 dbl
      simp only [P0, P1, P2, P3]
      lib_ring) (pf_ad _ _ (pf_mu _ _ (pf_c _) pf_id) (pf_c _))
  | 2 => pf_cg (fun a => ratR.add (ratR.mul (tv2 h (pt4 ratR.zero ratR.one ratR.zero ratR.zero)) a) (tv2 h (pt4 x0 ratR.zero b c))) _ (fun a => by
      show _ = tv2 h (pt4 x0 a b c)
      unfold tv2 dbl
      simp only [P0, P1, P2, P3]
      lib_ring) (pf_ad _ _ (pf_mu _ _ (pf_c _) pf_id) (pf_c _))
  | _ + 3 => pf_cg (fun a => ratR.add (ratR.mul (tv3 h (pt4 ratR.zero ratR.one ratR.zero ratR.zero)) a) (tv3 h (pt4 x0 ratR.zero b c))) _ (fun a => by
      show _ = tv3 h (pt4 x0 a b c)
      unfold tv3 dbl
      simp only [P0, P1, P2, P3]
      lib_ring) (pf_ad _ _ (pf_mu _ _ (pf_c _) pf_id) (pf_c _))

theorem pf_mo (h : Nat → Q) (x0 b c : Q) : ∀ m : List Nat, PF (fun a => evMono (tv h (pt4 x0 a b c)) m)
  | [] => pf_c _
  | k :: m => pf_mu _ _ (pf_tv h x0 b c k) (pf_mo h x0 b c m)

theorem pf_eo (h : Nat → Q) (x0 : Q) (y : Q → Q) (hy : PF y) : ∀ m : List Nat, PF (fun a => (eo h x0 (y a) m).1) ∧ PF (fun a => (eo h x0 (y a) m).2)
  | [] => ⟨pf_c _, pf_c _⟩
  | 0 :: m => ⟨pf_mu _ _ (pf_c _) (pf_eo h x0 y hy m).1, pf_mu _ _ (pf_c _) (pf_eo h x0 y hy m).2⟩
  | (_ + 1) :: m => ⟨pf_mu _ _ hy (pf_mu _ _ (pf_c _) (pf_eo h x0 y hy m).2), pf_mu _ _ (pf_c _) (pf_eo h x0 y hy m).1⟩

theorem ev_allZ : ∀ p : List Q, LibPoly.AllZ ratR p → ∀ t, LibPoly.ev ratR p t = ratR.zero
  | [], _, _ => rfl
  | c :: p, h, t => by
    show ratR.add c (ratR.mul t (LibPoly.ev ratR p t)) = ratR.zero
    rw [ev_allZ p h.2 t, h.1]
    lib_ring

/-- the points where the length is rational: a = (s - S/s)/2 for s = 1, 2, … -/
def rs (S : Q) (n : Nat) : Q := ratR.mul RpTwist.hf (ratR.add (SU2Char.cN ratR (n + 1)) (ratR.neg (ratR.mul S (invQ (SU2Char.cN ratR (n + 1))))))
def rl (S : Q) : Nat → List Q
  | 0 => []
  | n + 1 => rs S n :: rl S n

theorem rl_len (S : Q) : ∀ n, (rl S n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (rl_len S n)
theorem rl_mem (S : Q) (x : Q) : ∀ n, x ∈ rl S n → ∃ j, j < n ∧ x = rs S j
  | 0, h => nomatch h
  | n + 1, h => by
    cases h with
    | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
    | tail _ k =>
      obtain ⟨j, a, b⟩ := rl_mem S x n k
      exact ⟨j, Nat.lt_succ_of_lt a, b⟩

theorem sN (n : Nat) : ratO.le ratR.one (SU2Char.cN ratR (n + 1)) := HomPos.cN1 n
theorem sne (n : Nat) : SU2Char.cN ratR (n + 1) ≠ ratR.zero := (HomPos.pos_ge _ (sN n)).2

theorem rs_ne (S : Q) (S0 : ratO.le ratR.zero S) (j n : Nat) (hj : j < n) : rs S j ≠ rs S n := fun e => by
  have hd := IdThmR.cN_ne ratR ratO IntBox.one_nn' HaarGenS.one_ne (Nat.succ_lt_succ hj)
  have p1 := HomPos.pos_ge _ (sN j)
  have p2 := HomPos.pos_ge _ (sN n)
  have i1 := mul_invQ _ (sne j)
  have i2 := mul_invQ _ (sne n)
  unfold rs at e
  generalize SU2Char.cN ratR (j + 1) = s at *
  generalize SU2Char.cN ratR (n + 1) = t at *
  generalize invQ s = i at *
  generalize invQ t = k at *
  have i1' : ratR.mul s i = ratR.one := i1
  have i2' : ratR.mul t k = ratR.one := i2
  have e2 : ratR.add s (ratR.neg (ratR.mul S i)) = ratR.add t (ratR.neg (ratR.mul S k)) := by
    have d : ∀ u : Q, u = ratR.add (ratR.mul RpTwist.hf u) (ratR.mul RpTwist.hf u) := fun u => by
      have q : ratR.add (ratR.mul RpTwist.hf u) (ratR.mul RpTwist.hf u) = ratR.mul (ratR.add RpTwist.hf RpTwist.hf) u := by lib_ring
      rw [q, RpTwist.hf2, ratR.one_mul]
    rw [d (ratR.add s (ratR.neg (ratR.mul S i))), e, ← d]
  have e3 : ratR.mul (ratR.add s (ratR.neg t)) (ratR.add (ratR.mul s t) S) = ratR.zero := by
    have q : ratR.mul (ratR.add s (ratR.neg t)) (ratR.add (ratR.mul s t) S) =
        ratR.add (ratR.mul (ratR.mul s t) (ratR.add (ratR.add s (ratR.neg (ratR.mul S i))) (ratR.neg (ratR.add t (ratR.neg (ratR.mul S k))))))
          (ratR.add (ratR.mul (ratR.mul S t) (ratR.add (ratR.mul s i) (ratR.neg ratR.one))) (ratR.neg (ratR.mul (ratR.mul S s) (ratR.add (ratR.mul t k) (ratR.neg ratR.one))))) := by lib_ring
    rw [q, e2, i1', i2']
    generalize ratR.add t (ratR.neg (ratR.mul S k)) = u
    lib_ring
  cases LibRat.rat_noZD _ _ e3 with
  | inl z =>
    refine hd ?_
    have q : s = ratR.add (ratR.add s (ratR.neg t)) t := by lib_ring
    rw [q, z, ratR.zero_add]
  | inr z =>
    have q := HomPos.pos_mul s t p1 p2
    refine q.2 (ratO.le_antisymm _ _ ?_ q.1)
    refine of_cert ratR ratO _ _ _ S0 ?_
    have a : ratR.mul s t = ratR.add (ratR.add (ratR.mul s t) S) (ratR.neg S) := by lib_ring
    rw [a, z]
    lib_ring

theorem rl_dist (S : Q) (S0 : ratO.le ratR.zero S) : ∀ n, LibPoly.Dist (rl S n)
  | 0 => trivial
  | n + 1 => ⟨fun b hb => by
      obtain ⟨j, a, e⟩ := rl_mem S b n hb
      rw [e]
      exact rs_ne S S0 j n a, rl_dist S S0 n⟩

/-- **a polynomial function which is 0 at these points is 0** -/
theorem pf_z (S : Q) (S0 : ratO.le ratR.zero S) (f : Q → Q) (hf : PF f) (h : ∀ n, f (rs S n) = ratR.zero) (t : Q) : f t = ratR.zero := by
  obtain ⟨p, e⟩ := hf
  rw [← e]
  refine ev_allZ p (LibPoly.allZ_of_roots ratR LibRat.rat_noZD (rl S p.length) p (rl_dist S S0 _) (Nat.le_of_eq (rl_len S _).symm) (fun x hx => ?_)) t
  obtain ⟨j, _, e'⟩ := rl_mem S x _ hx
  rw [e', e, h]

section
variable (w : (Nat → Q) → Q) (l : List (Nat → Q)) (D : Nat) (hx : ∀ P : MP, MPIdent.VarsLt 4 P → DegLe D P → Ex w l P)

include hx in
/-- **the average of a monomial over the conjugations** -/
theorem avg (m : List Nat) (hm : m.length * 2 ≤ D) (x0 a b c : Q) :
    Av w l (pt4 x0 a b c) m = Gm w l x0 (ratR.add (ratR.mul a a) (ratR.add (ratR.mul b b) (ratR.mul c c))) m := by
  let S := ratR.add (ratR.mul b b) (ratR.mul c c)
  have S0 : ratO.le ratR.zero S := nn_add ratR ratO _ _ (SphPos.sq0 b) (SphPos.sq0 c)
  have yp : PF (fun a => ratR.add (ratR.mul a a) S) := pf_ad _ _ (pf_mu _ _ pf_id pf_id) (pf_c _)
  have F : PF (fun a => ratR.add (Av w l (pt4 x0 a b c) m) (ratR.mul (ratR.neg ratR.one) (Gm w l x0 (ratR.add (ratR.mul a a) S) m))) :=
    pf_ad _ _ (pf_sm (fun h a => ratR.mul (w h) (evMono (tv h (pt4 x0 a b c)) m)) (fun h => pf_mu _ _ (pf_c _) (pf_mo h x0 b c m)) l)
      (pf_mu _ _ (pf_c _) (pf_sm (fun h a => ratR.mul (w h) (eo h x0 (ratR.add (ratR.mul a a) S) m).1) (fun h => pf_mu _ _ (pf_c _) (pf_eo h x0 _ yp m).1) l))
  have z := pf_z S S0 _ F (fun n => by
    have p1 := HomPos.pos_ge _ (sN n)
    have i1 : ratR.mul (SU2Char.cN ratR (n + 1)) (invQ (SU2Char.cN ratR (n + 1))) = ratR.one := mul_invQ _ (sne n)
    have h2 := RpTwist.hf2
    show ratR.add (Av w l (pt4 x0 (rs S n) b c) m) (ratR.mul (ratR.neg ratR.one) (Gm w l x0 (ratR.add (ratR.mul (rs S n) (rs S n)) S) m)) = ratR.zero
    unfold rs
    generalize SU2Char.cN ratR (n + 1) = s at *
    generalize invQ s = i at *
    generalize RpTwist.hf = f at *
    have sm1 : ratR.add (ratR.mul f (ratR.add s (ratR.neg (ratR.mul S i)))) (ratR.mul f (ratR.add s (ratR.mul S i))) = s := by
      have q : ratR.add (ratR.mul f (ratR.add s (ratR.neg (ratR.mul S i)))) (ratR.mul f (ratR.add s (ratR.mul S i))) = ratR.mul (ratR.add f f) s := by
        generalize ratR.mul S i = u
        lib_ring
      rw [q, h2, ratR.one_mul]
    have sq : ratR.add (ratR.mul (ratR.mul f (ratR.add s (ratR.neg (ratR.mul S i)))) (ratR.mul f (ratR.add s (ratR.neg (ratR.mul S i))))) S =
        ratR.mul (ratR.mul f (ratR.add s (ratR.mul S i))) (ratR.mul f (ratR.add s (ratR.mul S i))) := by
      generalize S = v
      have q : ratR.mul (ratR.mul f (ratR.add s (ratR.mul v i))) (ratR.mul f (ratR.add s (ratR.mul v i))) =
          ratR.add (ratR.mul (ratR.mul f (ratR.add s (ratR.neg (ratR.mul v i)))) (ratR.mul f (ratR.add s (ratR.neg (ratR.mul v i))))) (ratR.mul (ratR.mul (ratR.add f f) (ratR.add f f)) (ratR.mul v (ratR.mul s i))) := by lib_ring
      rw [q, h2, i1]
      generalize ratR.mul (ratR.mul f (ratR.add s (ratR.neg (ratR.mul v i)))) (ratR.mul f (ratR.add s (ratR.neg (ratR.mul v i)))) = u
      lib_ring
    have N0 : n4k (ratR.add (ratR.mul f (ratR.add s (ratR.neg (ratR.mul S i)))) (ratR.mul f (ratR.add s (ratR.mul S i)))) b c ≠ ratR.zero := by
      rw [sm1]
      refine fun e => (HomPos.pos_mul s s p1 p1).2 (ratO.le_antisymm _ _ ?_ (SphPos.sq0 s))
      refine of_cert ratR ratO _ _ _ S0 ?_
      have a : ratR.mul s s = ratR.add (n4k s b c) (ratR.neg S) := by
        show _ = ratR.add (ratR.add (ratR.mul s s) (ratR.add (ratR.mul b b) (ratR.mul c c))) (ratR.neg (ratR.add (ratR.mul b b) (ratR.mul c c)))
        lib_ring
      rw [a, e]
      generalize S = v
      lib_ring
    rw [av_M w l D hx _ m hm, red x0 _ b c _ sq N0 m, ← av_M w l D hx _ m hm, ax w l D hx x0 _ m hm, sq]
    generalize Gm w l x0 _ m = g
    lib_ring) a
  have e : Av w l (pt4 x0 a b c) m = ratR.add (ratR.add (Av w l (pt4 x0 a b c) m) (ratR.mul (ratR.neg ratR.one) (Gm w l x0 (ratR.add (ratR.mul a a) S) m))) (Gm w l x0 (ratR.add (ratR.mul a a) S) m) := by
    generalize Av w l (pt4 x0 a b c) m = u
    generalize Gm w l x0 (ratR.add (ratR.mul a a) S) m = v
    lib_ring
  rw [e]
  exact (congrArg (fun t => ratR.add t _) z).trans (ratR.zero_add _)
end

end ConjAvg

#print axioms ConjAvg.ev_T
#print axioms ConjAvg.comp
#print axioms ConjAvg.cA
#print axioms ConjAvg.red
#print axioms ConjAvg.evn
#print axioms ConjAvg.ax
#print axioms ConjAvg.rs_ne
#print axioms ConjAvg.pf_z
#print axioms ConjAvg.avg
