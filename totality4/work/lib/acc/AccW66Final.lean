/-
  lib/acc/AccW66Final.lean — T46 shared library, P vs NP cell 5' (round 955, W66cls step 4 of 4). **The class-wise
  quadratic wire count.** split_cls, one_cls: class indicators; cls_cs: n^2 <= K * (ordered same-class pairs)
  (Cauchy–Schwarz over class sizes); ordered_le: ordered same-class pairs <= n + 2P, P the pairs x < y.
  w66cls: for an XOR-of-MOD_6 circuit computing T, a class function with K classes, and the product functional of T
  nonzero at every same-class pair, n^2 <= K (n + 2P) and P^2 <= 2n (n + 1) 48 W; so W >= (n^2/K - n)^2 / (384 n (n+1))
  ~ n^2 / (384 K^2). With K = 2^t parity classes this is route U1 of round 949. Lean 4 core only, proofs by hand,
  no axioms.
-/
import lib.acc.AccW66Cube
namespace LibAccW66Final
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf)
open LibAccSurvDP (Jb)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum)
open LibAccW65Stmt (wiresM)

theorem beq_sym (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases h : Nat.beq a b
  · cases h2 : Nat.beq b a
    · rfl
    · rw [Nat.eq_of_beq_eq_true h2, LibMod.beq_self] at h; exact Bool.noConfusion h
  · rw [Nat.eq_of_beq_eq_true h, LibMod.beq_self]

theorem beq_lt (a K : Nat) (h : a < K) : Nat.beq a K = false := by
  cases hb : Nat.beq a K
  · rfl
  · rw [Nat.eq_of_beq_eq_true hb] at h; exact absurd h (Nat.lt_irrefl K)

/-- class indicator decomposition. -/
theorem split_cls (a b : Nat) : ∀ K, a < K →
    gsum (fun c => ind (Nat.beq a c) * ind (Nat.beq b c)) K = ind (Nat.beq a b)
  | 0, h => absurd h (Nat.not_lt_zero a)
  | K + 1, h => by
    show gsum (fun c => ind (Nat.beq a c) * ind (Nat.beq b c)) K + ind (Nat.beq a K) * ind (Nat.beq b K) = _
    match Nat.lt_or_ge a K with
    | .inl hl =>
      rw [split_cls a b K hl, beq_lt a K hl]
      show _ + 0 * _ = _
      rw [Nat.zero_mul]; rfl
    | .inr hg =>
      have e : a = K := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      have z : gsum (fun c => ind (Nat.beq a c) * ind (Nat.beq b c)) K = 0 :=
        LibAccW66Cls.gs_zero_below _ K (fun c hc => by
          rw [e, beq_sym, beq_lt c K hc]; show 0 * _ = 0; exact Nat.zero_mul _)
      rw [z, e, LibMod.beq_self, beq_sym b K]
      show 0 + 1 * _ = _
      rw [Nat.one_mul, Nat.zero_add]

theorem one_cls (a : Nat) : ∀ K, a < K → gsum (fun c => ind (Nat.beq a c)) K = 1 := by
  intro K h
  have q := split_cls a a K h
  rw [LibMod.beq_self] at q
  refine Eq.trans (LibAccW66Cube.gs_eq _ _ K (fun c _ => ?_)) q
  cases Nat.beq a c
  · rfl
  · rfl

theorem beq_sum_le (x : Nat) : ∀ N, gsum (fun y => ind (Nat.beq x y)) N ≤ 1
  | 0 => Nat.zero_le 1
  | N + 1 => by
    show gsum (fun y => ind (Nat.beq x y)) N + ind (Nat.beq x N) ≤ 1
    match Nat.lt_or_ge x N with
    | .inl hl =>
      rw [beq_lt x N hl]; exact beq_sum_le x N
    | .inr hg =>
      have z : gsum (fun y => ind (Nat.beq x y)) N = 0 :=
        LibAccW66Cls.gs_zero_below _ N (fun y hy => by
          rw [beq_sym, beq_lt y x (Nat.lt_of_lt_of_le hy hg)]; rfl)
      rw [z, Nat.zero_add]; exact LibAccW66Cube.ind_le1 _

/-- ordered same-class pairs: at most n + 2 Π. -/
theorem ordered_le (cl : Nat → Nat) (n : Nat) :
    gsum (fun x => gsum (fun y => ind (LibAccW66Cube.sameC cl x y)) n) n
      ≤ n + 2 * gsum (fun x => LibAccW66Cube.jj x (LibAccW66Cube.sameC cl x) n) n := by
  have pt : ∀ x y, ind (LibAccW66Cube.sameC cl x y)
      ≤ ind (Nat.blt x y && LibAccW66Cube.sameC cl x y) + ind (Nat.blt y x && LibAccW66Cube.sameC cl y x)
        + ind (Nat.beq x y) := fun x y => by
    unfold LibAccW66Cube.sameC
    rw [beq_sym (cl y) (cl x)]
    match Nat.lt_or_ge x y with
    | .inl hl =>
      rw [show Nat.blt x y = true from Nat.ble_eq_true_of_le hl]
      cases Nat.beq (cl x) (cl y)
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    | .inr hg =>
      match Nat.lt_or_ge y x with
      | .inl hl =>
        rw [show Nat.blt y x = true from Nat.ble_eq_true_of_le hl]
        cases Nat.beq (cl x) (cl y)
        · exact Nat.zero_le _
        · exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      | .inr hg2 =>
        have e : x = y := Nat.le_antisymm hg2 hg
        rw [e, LibMod.beq_self (cl y), LibMod.beq_self y]
        exact Nat.le_add_left _ _
  have s1 := LibAccW66Cube.gs_le2 _ _ n (fun x _ => LibAccW66Cube.gs_le2 _ _ n (fun y _ => pt x y))
  refine Nat.le_trans s1 ?_
  have e1 : gsum (fun x => gsum (fun y => ind (Nat.blt x y && LibAccW66Cube.sameC cl x y)
        + ind (Nat.blt y x && LibAccW66Cube.sameC cl y x) + ind (Nat.beq x y)) n) n
      = gsum (fun x => gsum (fun y => ind (Nat.blt x y && LibAccW66Cube.sameC cl x y)) n) n
        + gsum (fun x => gsum (fun y => ind (Nat.blt y x && LibAccW66Cube.sameC cl y x)) n) n
        + gsum (fun x => gsum (fun y => ind (Nat.beq x y)) n) n := by
    rw [LibAccW66Cube.gs_eq _ (fun x => gsum (fun y => ind (Nat.blt x y && LibAccW66Cube.sameC cl x y)) n
        + gsum (fun y => ind (Nat.blt y x && LibAccW66Cube.sameC cl y x)) n + gsum (fun y => ind (Nat.beq x y)) n) n
      (fun x _ => by rw [LibAccW66Cube.gs_add, LibAccW66Cube.gs_add]),
      LibAccW66Cube.gs_add, LibAccW66Cube.gs_add]
  have e2 : gsum (fun x => gsum (fun y => ind (Nat.blt y x && LibAccW66Cube.sameC cl y x)) n) n
      = gsum (fun x => LibAccW66Cube.jj x (LibAccW66Cube.sameC cl x) n) n :=
    LibAccW65Sum.gs_swap (fun x y => ind (Nat.blt y x && LibAccW66Cube.sameC cl y x)) n n
  have e3 : gsum (fun x => gsum (fun y => ind (Nat.beq x y)) n) n ≤ n := by
    have q := LibAccW66Cube.gs_le2 _ (fun _ => 1) n (fun x _ => beq_sum_le x n)
    rw [LibAccW66Cube.gs_cst, Nat.mul_one] at q; exact q
  rw [e1, e2]
  show gsum (fun x => LibAccW66Cube.jj x (LibAccW66Cube.sameC cl x) n) n
      + gsum (fun x => LibAccW66Cube.jj x (LibAccW66Cube.sameC cl x) n) n
      + gsum (fun x => gsum (fun y => ind (Nat.beq x y)) n) n ≤ _
  generalize gsum (fun x => LibAccW66Cube.jj x (LibAccW66Cube.sameC cl x) n) n = P
  generalize gsum (fun x => gsum (fun y => ind (Nat.beq x y)) n) n = Q at e3
  have : P + P + Q = Q + 2 * P := by lib_nat
  rw [this]; exact Nat.add_le_add_right e3 _

/-- **Class sizes.** If every input lies in one of K classes, n^2 <= K * (number of ordered same-class pairs). -/
theorem cls_cs (cl : Nat → Nat) (n K : Nat) (hK : ∀ x, x < n → cl x < K) :
    n * n ≤ K * gsum (fun x => gsum (fun y => ind (LibAccW66Cube.sameC cl x y)) n) n := by
  let s := fun c => gsum (fun x => ind (Nat.beq (cl x) c)) n
  have e1 : gsum (fun x => gsum (fun y => ind (LibAccW66Cube.sameC cl x y)) n) n
      = gsum (fun c => s c * s c) K := by
    have a1 : gsum (fun x => gsum (fun y => ind (LibAccW66Cube.sameC cl x y)) n) n
        = gsum (fun x => gsum (fun y => gsum (fun c => ind (Nat.beq (cl x) c) * ind (Nat.beq (cl y) c)) K) n) n :=
      LibAccW66Cube.gs_eq _ _ n (fun x hx => LibAccW66Cube.gs_eq _ _ n (fun y _ =>
        (split_cls (cl x) (cl y) K (hK x hx)).symm))
    rw [a1]
    rw [LibAccW66Cube.gs_eq _ (fun x => gsum (fun c => gsum (fun y => ind (Nat.beq (cl x) c) * ind (Nat.beq (cl y) c)) n) K) n
      (fun x _ => LibAccW65Sum.gs_swap (fun y c => ind (Nat.beq (cl x) c) * ind (Nat.beq (cl y) c)) K n)]
    rw [LibAccW65Sum.gs_swap (fun x c => gsum (fun y => ind (Nat.beq (cl x) c) * ind (Nat.beq (cl y) c)) n) K n]
    refine LibAccW66Cube.gs_eq _ _ K (fun c _ => ?_)
    show gsum (fun x => gsum (fun y => ind (Nat.beq (cl x) c) * ind (Nat.beq (cl y) c)) n) n
      = gsum (fun x => ind (Nat.beq (cl x) c)) n * gsum (fun x => ind (Nat.beq (cl x) c)) n
    rw [← LibAccW66Cube.gs_mulR]
    exact LibAccW66Cube.gs_eq _ _ n (fun x _ => LibAccW66Cube.gs_mulL _ _ n)
  have e2 : gsum s K = n := by
    show gsum (fun c => gsum (fun x => ind (Nat.beq (cl x) c)) n) K = n
    rw [← LibAccW65Sum.gs_swap (fun x c => ind (Nat.beq (cl x) c)) K n]
    rw [LibAccW66Cube.gs_eq _ (fun _ => 1) n (fun x hx => one_cls (cl x) K (hK x hx)), LibAccW66Cube.gs_cst, Nat.mul_one]
  rw [e1]
  have q := LibAccW66Cube.cs s K
  rw [e2] at q
  exact q

/-- **W66cls.** For an XOR-of-MOD_6 circuit computing T and a class function with K classes, if the product
  functional of T is nonzero at Jb x y beta for every beta and every same-class pair x < y < n, then with P the
  number of same-class pairs: n^2 <= K (n + 2P) and P^2 <= 2n (n + 1) 48 W. -/
theorem w66cls (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n K : Nat)
    (ha : ∀ g i, a g i < 6) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (cl : Nat → Nat) (hK : ∀ x, x < n → cl x < K)
    (hT : ∀ x y β, x < y → y < n → LibAccW66Cube.sameC cl x y = true → Lf (Jb x y β) n T ≠ .z) :
    ∃ P, n * n ≤ K * (n + 2 * P) ∧ P * P ≤ n * (2 * ((n + 1) * (48 * wiresM a r n))) :=
  ⟨gsum (fun x => LibAccW66Cube.jj x (LibAccW66Cube.sameC cl x) n) n,
    Nat.le_trans (cls_cs cl n K hK) (Nat.mul_le_mul_left K (ordered_le cl n)),
    Nat.le_trans (LibAccW66Cube.step3 cl n) (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2
      (LibAccW66Cls.dist_bound T h a r n ha hC (LibAccW66Cube.sameC cl) hT)))⟩

end LibAccW66Final

#print axioms LibAccW66Final.beq_sym
#print axioms LibAccW66Final.beq_lt
#print axioms LibAccW66Final.split_cls
#print axioms LibAccW66Final.one_cls
#print axioms LibAccW66Final.beq_sum_le
#print axioms LibAccW66Final.ordered_le
#print axioms LibAccW66Final.cls_cs
#print axioms LibAccW66Final.w66cls
