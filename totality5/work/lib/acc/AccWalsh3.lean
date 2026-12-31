/-
  lib/acc/AccWalsh3.lean — T46 shared library, P vs NP cell 5' (round 281, W37 tool (a) after the MOD_6 split).
  Designed to avoid W38 (no low-degree approximation of the other prime's gates: the MOD_2 layer is used exactly).
  A depth-2 MOD_3 ∘ MOD_2 formula is g(x) = Σ_{(S, c) ∈ L} c · χ_S(x) with χ_S(x) = parity of x on S, read in Z_3 at
  the top. Walsh orthogonality over Z (orth: Σ_x ε_S(x) ε_T(x) = 2^n [S = T], ε = (−1)^{S·x}) and 2χ = 1 − ε give
  2 Σ_x g(x) ε_T(x) = −2^n · coef_L(T) for T ≠ 0 (walsh_coef). walsh_and: if g ≡ 0 (mod 3) off the all-ones point and
  g(1…1) ≢ 0, then every nonzero T has coef_L(T) ≢ 0 (mod 3) — the formula uses all 2^n − 1 nonzero parities
  (matching the exact minima 3, 7 of work/certs/w37e/minw32.c).
    pxor, ip, eps, chi, two_chi, sumV, sumV_congr, sumV_add, sumV_mul, sumV_zero, sumV_cm, eqB, eqB_true, ones,
    zeros, sumV_delta, P2, e_f, e_t0, e_t1, orth, eps_zeros, sum_eps, gF, coef, AllLen, walsh_coef, eps_sq,
    walsh_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpDeg
import lib.acc.AccModqPadG

namespace LibAccWalsh3
open LibAccFpDeg LibAccModqPadG

def pxor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

def ip : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | s :: S, b :: x => pxor (s && b) (ip S x)

def eps (S x : List Bool) : Int := cond (ip S x) (-1) 1
def chi (S x : List Bool) : Int := cond (ip S x) 1 0

theorem two_chi (S x : List Bool) : 2 * chi S x = 1 - eps S x := by
  unfold chi eps; cases ip S x <;> rfl

def sumV : Nat → (List Bool → Int) → Int
  | 0, F => F []
  | n + 1, F => sumV n (fun x => F (false :: x)) + sumV n (fun x => F (true :: x))

theorem sumV_congr : ∀ (n : Nat) (F G : List Bool → Int), (∀ x, x.length = n → F x = G x) → sumV n F = sumV n G
  | 0, _, _, h => h [] rfl
  | n + 1, F, G, h => by
    show sumV n (fun x => F (false :: x)) + sumV n (fun x => F (true :: x)) =
      sumV n (fun x => G (false :: x)) + sumV n (fun x => G (true :: x))
    rw [sumV_congr n _ (fun x => G (false :: x)) (fun x hx => h _ (congrArg (· + 1) hx)),
      sumV_congr n _ (fun x => G (true :: x)) (fun x hx => h _ (congrArg (· + 1) hx))]

theorem sumV_add : ∀ (n : Nat) (F G : List Bool → Int), sumV n (fun x => F x + G x) = sumV n F + sumV n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    show sumV n (fun x => F (false :: x) + G (false :: x)) + sumV n (fun x => F (true :: x) + G (true :: x)) =
      (sumV n (fun x => F (false :: x)) + sumV n (fun x => F (true :: x))) +
      (sumV n (fun x => G (false :: x)) + sumV n (fun x => G (true :: x)))
    rw [sumV_add n (fun x => F (false :: x)) (fun x => G (false :: x)),
      sumV_add n (fun x => F (true :: x)) (fun x => G (true :: x))]
    generalize sumV n (fun x => F (false :: x)) = a; generalize sumV n (fun x => F (true :: x)) = b
    generalize sumV n (fun x => G (false :: x)) = c; generalize sumV n (fun x => G (true :: x)) = d; lib_int

theorem sumV_mul : ∀ (n : Nat) (c : Int) (F : List Bool → Int), sumV n (fun x => c * F x) = c * sumV n F
  | 0, _, _ => rfl
  | n + 1, c, F => by
    show sumV n (fun x => c * F (false :: x)) + sumV n (fun x => c * F (true :: x)) =
      c * (sumV n (fun x => F (false :: x)) + sumV n (fun x => F (true :: x)))
    rw [sumV_mul n c (fun x => F (false :: x)), sumV_mul n c (fun x => F (true :: x))]
    generalize sumV n (fun x => F (false :: x)) = a; generalize sumV n (fun x => F (true :: x)) = b; lib_int

theorem sumV_zero : ∀ n : Nat, sumV n (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    show sumV n (fun _ => (0 : Int)) + sumV n (fun _ => (0 : Int)) = 0
    rw [sumV_zero n]; rfl

theorem cm_of_eq {p a b : Int} (h : a = b) : CongM p a b := h ▸ cm_refl p a

theorem sumV_cm (p : Int) : ∀ (n : Nat) (F G : List Bool → Int), (∀ x, x.length = n → CongM p (F x) (G x)) →
    CongM p (sumV n F) (sumV n G)
  | 0, _, _, h => h [] rfl
  | n + 1, _, G, h => cm_add (sumV_cm p n _ (fun y => G (false :: y)) (fun _ hx => h _ (congrArg (· + 1) hx)))
      (sumV_cm p n _ (fun y => G (true :: y)) (fun _ hx => h _ (congrArg (· + 1) hx)))

def eqB : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | b :: x, c :: y => (b == c) && eqB x y

theorem eqB_true : ∀ x y : List Bool, eqB x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | false :: x, false :: y, h => congrArg (false :: ·) (eqB_true x y h)
  | true :: x, true :: y, h => congrArg (true :: ·) (eqB_true x y h)
  | false :: _, true :: _, h => Bool.noConfusion h
  | true :: _, false :: _, h => Bool.noConfusion h

theorem eqB_self : ∀ x : List Bool, eqB x x = true
  | [] => rfl
  | false :: x => eqB_self x
  | true :: x => eqB_self x

def ones (n : Nat) : List Bool := rep true n
def zeros (n : Nat) : List Bool := rep false n

theorem sumV_delta (v : Int) : ∀ n : Nat, sumV n (fun x => cond (eqB x (ones n)) v 0) = v
  | 0 => rfl
  | n + 1 => by
    show sumV n (fun x => cond (eqB (false :: x) (true :: ones n)) v 0) +
      sumV n (fun x => cond (eqB (true :: x) (true :: ones n)) v 0) = v
    show sumV n (fun _ => (0 : Int)) + sumV n (fun x => cond (eqB x (ones n)) v 0) = v
    rw [sumV_zero, sumV_delta v n]
    generalize v = a; lib_int

def P2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * P2 n

theorem e_f (s : Bool) (S x : List Bool) : eps (s :: S) (false :: x) = eps S x := by
  cases s <;> rfl

theorem e_t0 (S x : List Bool) : eps (false :: S) (true :: x) = eps S x := rfl

theorem e_t1 (S x : List Bool) : eps (true :: S) (true :: x) = - eps S x := by
  show cond (!ip S x) (-1) 1 = - cond (ip S x) (-1) 1
  cases ip S x <;> rfl

/-- **Walsh orthogonality.** -/
theorem orth : ∀ (n : Nat) (S T : List Bool), S.length = n → T.length = n →
    sumV n (fun x => eps S x * eps T x) = cond (eqB S T) (P2 n) 0
  | 0, [], [], _, _ => rfl
  | 0, _ :: _, _, h, _ => Nat.noConfusion h
  | 0, [], _ :: _, _, h => Nat.noConfusion h
  | n + 1, [], _, h, _ => Nat.noConfusion h
  | n + 1, _ :: _, [], _, h => Nat.noConfusion h
  | n + 1, s :: S, t :: T, hS, hT => by
    have hS' : S.length = n := Nat.succ.inj hS
    have hT' : T.length = n := Nat.succ.inj hT
    have ih := orth n S T hS' hT'
    show sumV n (fun x => eps (s :: S) (false :: x) * eps (t :: T) (false :: x)) +
      sumV n (fun x => eps (s :: S) (true :: x) * eps (t :: T) (true :: x)) = cond ((s == t) && eqB S T) (2 * P2 n) 0
    rw [sumV_congr n (fun x => eps (s :: S) (false :: x) * eps (t :: T) (false :: x)) (fun x => eps S x * eps T x)
      (fun x _ => by rw [e_f, e_f]), ih]
    cases s <;> cases t
    · rw [sumV_congr n _ (fun x => eps S x * eps T x) (fun x _ => by rw [e_t0, e_t0]), ih]
      show cond (eqB S T) (P2 n) 0 + cond (eqB S T) (P2 n) 0 = cond (eqB S T) (2 * P2 n) 0
      cases eqB S T
      · rfl
      · show P2 n + P2 n = 2 * P2 n; generalize P2 n = a; lib_int
    · rw [sumV_congr n _ (fun x => (-1) * (eps S x * eps T x)) (fun x _ => by
        rw [e_t0, e_t1]; generalize eps S x = a; generalize eps T x = b; lib_int), sumV_mul, ih]
      show cond (eqB S T) (P2 n) 0 + (-1) * cond (eqB S T) (P2 n) 0 = 0
      cases eqB S T
      · rfl
      · show P2 n + (-1) * P2 n = 0; generalize P2 n = a; lib_int
    · rw [sumV_congr n _ (fun x => (-1) * (eps S x * eps T x)) (fun x _ => by
        rw [e_t1, e_t0]; generalize eps S x = a; generalize eps T x = b; lib_int), sumV_mul, ih]
      show cond (eqB S T) (P2 n) 0 + (-1) * cond (eqB S T) (P2 n) 0 = 0
      cases eqB S T
      · rfl
      · show P2 n + (-1) * P2 n = 0; generalize P2 n = a; lib_int
    · rw [sumV_congr n _ (fun x => eps S x * eps T x) (fun x _ => by
        rw [e_t1, e_t1]; generalize eps S x = a; generalize eps T x = b; lib_int), ih]
      show cond (eqB S T) (P2 n) 0 + cond (eqB S T) (P2 n) 0 = cond (eqB S T) (2 * P2 n) 0
      cases eqB S T
      · rfl
      · show P2 n + P2 n = 2 * P2 n; generalize P2 n = a; lib_int

theorem len_zeros : ∀ n, (zeros n).length = n := len_rep false
theorem len_ones : ∀ n, (ones n).length = n := len_rep true

theorem eps_zeros : ∀ (n : Nat) (x : List Bool), eps (zeros n) x = 1
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, false :: x => by show eps (false :: zeros n) (false :: x) = 1; rw [e_f]; exact eps_zeros n x
  | n + 1, true :: x => by show eps (false :: zeros n) (true :: x) = 1; rw [e_t0]; exact eps_zeros n x

theorem sum_eps (n : Nat) (T : List Bool) (hT : T.length = n) :
    sumV n (fun x => eps T x) = cond (eqB (zeros n) T) (P2 n) 0 := by
  rw [← orth n (zeros n) T (len_zeros n) hT]
  exact sumV_congr n _ _ (fun x _ => by rw [eps_zeros]; generalize eps T x = e; lib_int)

/-- a depth-2 MOD_3 ∘ MOD_2 sum: entries (S, c). -/
def gF : List (List Bool × Int) → List Bool → Int
  | [], _ => 0
  | (S, c) :: L, x => c * chi S x + gF L x

/-- the total coefficient of the parity T. -/
def coef : List (List Bool × Int) → List Bool → Int
  | [], _ => 0
  | (S, c) :: L, T => cond (eqB S T) c 0 + coef L T

def AllLen (n : Nat) : List (List Bool × Int) → Prop
  | [] => True
  | (S, _) :: L => S.length = n ∧ AllLen n L

/-- **2 · Walsh coefficient of g at T ≠ 0 = −2^n · coef_L(T).** -/
theorem walsh_coef (n : Nat) (T : List Bool) (hT : T.length = n) (hz : eqB (zeros n) T = false) :
    ∀ L, AllLen n L → 2 * sumV n (fun x => gF L x * eps T x) = - (P2 n * coef L T)
  | [], _ => by
    show 2 * sumV n (fun x => 0 * eps T x) = - (P2 n * 0)
    rw [sumV_congr n _ (fun _ => (0 : Int)) (fun x _ => by show 0 * eps T x = 0; generalize eps T x = e; lib_int), sumV_zero]
    generalize P2 n = a; lib_int
  | (S, c) :: L, ⟨hS, hL⟩ => by
    have ih := walsh_coef n T hT hz L hL
    have e1 : sumV n (fun x => gF ((S, c) :: L) x * eps T x) =
        sumV n (fun x => c * (chi S x * eps T x)) + sumV n (fun x => gF L x * eps T x) := by
      rw [← sumV_add]
      exact sumV_congr n _ _ (fun x _ => by
        show (c * chi S x + gF L x) * eps T x = _
        generalize chi S x = a; generalize gF L x = b; generalize eps T x = e; lib_int)
    have e2 : 2 * sumV n (fun x => chi S x * eps T x) = sumV n (fun x => eps T x) + (-1) * sumV n (fun x => eps S x * eps T x) := by
      rw [← sumV_mul, ← sumV_mul, ← sumV_add]
      exact sumV_congr n _ _ (fun x _ => by
        have h2 := two_chi S x
        generalize chi S x = a at h2 ⊢; generalize eps S x = b at h2 ⊢; generalize eps T x = e
        rw [show 2 * (a * e) = (2 * a) * e by lib_int, h2]; lib_int)
    rw [sum_eps n T hT, hz, orth n S T hS hT] at e2
    rw [e1, sumV_mul]
    show 2 * (c * sumV n (fun x => chi S x * eps T x) + sumV n (fun x => gF L x * eps T x)) =
      - (P2 n * (cond (eqB S T) c 0 + coef L T))
    have e3 : 2 * (c * sumV n (fun x => chi S x * eps T x) + sumV n (fun x => gF L x * eps T x)) =
        c * (2 * sumV n (fun x => chi S x * eps T x)) + 2 * sumV n (fun x => gF L x * eps T x) := by
      generalize sumV n (fun x => chi S x * eps T x) = a; generalize sumV n (fun x => gF L x * eps T x) = b; lib_int
    rw [e3, e2, ih]
    cases eqB S T
    · show c * ((0 : Int) + (-1) * 0) + - (P2 n * coef L T) = - (P2 n * (0 + coef L T))
      generalize P2 n = a; generalize coef L T = b; lib_int
    · show c * ((0 : Int) + (-1) * P2 n) + - (P2 n * coef L T) = - (P2 n * (c + coef L T))
      generalize P2 n = a; generalize coef L T = b; lib_int

theorem eps_sq (T x : List Bool) : eps T x * eps T x = 1 := by
  unfold eps; cases ip T x <;> rfl

theorem p2_cm3 : ∀ n, CongM 3 (P2 n * P2 n) 1
  | 0 => cm_refl 3 1
  | n + 1 => by
    have ih := p2_cm3 n
    show CongM 3 (2 * P2 n * (2 * P2 n)) 1
    have : CongM 3 (4 * (P2 n * P2 n)) (4 * 1) := cm_mul (cm_refl 3 4) ih
    refine cm_trans (cm_of_eq (by generalize P2 n = a; lib_int)) (cm_trans this ⟨1, by rfl⟩)

/-- **A MOD_3 ∘ MOD_2 formula for AND uses every nonzero parity T with coefficient ≢ 0 (mod 3).** -/
theorem walsh_and (n : Nat) (L : List (List Bool × Int)) (hL : AllLen n L)
    (hZ : ∀ x : List Bool, x.length = n → eqB x (ones n) = false → CongM 3 (gF L x) 0)
    (hO : ¬ CongM 3 (gF L (ones n)) 0)
    (T : List Bool) (hT : T.length = n) (hz : eqB (zeros n) T = false) : ¬ CongM 3 (coef L T) 0 := by
  intro hc
  have hw := walsh_coef n T hT hz L hL
  -- the Walsh sum collapses to the all-ones point modulo 3
  have hd : CongM 3 (sumV n (fun x => gF L x * eps T x))
      (sumV n (fun x => cond (eqB x (ones n)) (gF L (ones n) * eps T (ones n)) 0)) :=
    sumV_cm 3 n _ _ (fun x hx => by
      match h : eqB x (ones n) with
      | true =>
        have e := eqB_true x (ones n) h
        rw [e]; exact cm_refl 3 _
      | false =>
        show CongM 3 (gF L x * eps T x) 0
        exact cm_trans (cm_mul (hZ x hx h) (cm_refl 3 (eps T x))) (cm_of_eq (by generalize eps T x = e; lib_int)))
  rw [sumV_delta] at hd
  generalize sumV n (fun x => gF L x * eps T x) = W at hw hd
  generalize gF L (ones n) = g1 at hd hO
  have he := eps_sq T (ones n)
  generalize eps T (ones n) = e at hd he
  -- 2W = -2^n coef ≡ 0, and 2W ≡ 2 g1 e
  have h0 : CongM 3 (2 * W) 0 := by
    rw [hw]
    exact cm_trans (cm_of_eq (by generalize P2 n = a; generalize coef L T = b; lib_int))
      (cm_trans (cm_mul (cm_refl 3 (-(P2 n))) hc) (cm_of_eq (by lib_int)))
  have h1 : CongM 3 (2 * e * (2 * W)) (2 * e * (2 * (g1 * e))) := cm_mul (cm_refl 3 _) (cm_mul (cm_refl 3 2) hd)
  have h2 : CongM 3 (2 * e * (2 * W)) 0 :=
    cm_trans (cm_mul (cm_refl 3 (2 * e)) h0) (cm_of_eq (by lib_int))
  have h3 : CongM 3 (4 * g1) 0 := by
    have : 2 * e * (2 * (g1 * e)) = 4 * g1 := by
      rw [show 2 * e * (2 * (g1 * e)) = 4 * g1 * (e * e) by lib_int, he]; lib_int
    rw [← this]; exact cm_trans (cm_symm h1) h2
  exact hO (cm_trans (cm_of_eq (by lib_int : g1 = 4 * g1 + 3 * (-g1))) (cm_trans (cm_add h3 (cm_of_eq rfl))
    ⟨-g1, by lib_int⟩))

end LibAccWalsh3

#print axioms LibAccWalsh3.two_chi
#print axioms LibAccWalsh3.sumV_congr
#print axioms LibAccWalsh3.sumV_add
#print axioms LibAccWalsh3.sumV_mul
#print axioms LibAccWalsh3.sumV_zero
#print axioms LibAccWalsh3.cm_of_eq
#print axioms LibAccWalsh3.sumV_cm
#print axioms LibAccWalsh3.eqB_true
#print axioms LibAccWalsh3.eqB_self
#print axioms LibAccWalsh3.sumV_delta
#print axioms LibAccWalsh3.e_f
#print axioms LibAccWalsh3.e_t0
#print axioms LibAccWalsh3.e_t1
#print axioms LibAccWalsh3.orth
#print axioms LibAccWalsh3.len_zeros
#print axioms LibAccWalsh3.len_ones
#print axioms LibAccWalsh3.eps_zeros
#print axioms LibAccWalsh3.sum_eps
#print axioms LibAccWalsh3.walsh_coef
#print axioms LibAccWalsh3.eps_sq
#print axioms LibAccWalsh3.p2_cm3
#print axioms LibAccWalsh3.walsh_and
