/-
  lib/acc/AccSliceUnc.lean — T46 shared library, P vs NP cell 5' (round 1192, ladder U4-U5 of slice_unc).
  slice_unc: for n = 2k, a nonzero 0/1 function I on {0,1}^n on whose support the second count bit e2 is constant
  has at least 2^(n/2) Walsh coefficients that are nonzero mod 3 (2^n <= T*T).
  Route: g = (-1)^e2 satisfies g(x xor a) = g(x) g(a) eps_{Mm a}(x) (g_shift, from e2_polar); hence the correlation
  of g with eps_t eps_m is g(Mm t) eps_m(Mm t) Gw(m) (g_corr), and g I = s I gives the convolution identity
  2^n Ih(m) = s Gw(m) sum_t Ih(t) g(Mm t) eps_m(Mm t) (conv_id). Since Gw = +-2^k (g_bent) and 2^n are units mod 3,
  the function d(a) = Ih(Mm a) g(a) has the same number T of nonzero values and of nonzero Walsh values mod 3
  (red_wal, Mm_invN), and the uncertainty principle unc3 gives 2^n <= T*T.
  Reduction mod 3: red = toZ o r3 is additive and multiplicative (red_add, red_mul).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSumTools
import lib.acc.AccUnc3
import lib.acc.AccResid3
namespace LibAccSliceUnc
open LibAccWalsh3 LibAccB2Walsh LibAccB2Aff LibAccSpars LibAccE2Polar LibAccGBent LibAccSumTools
open LibAccUnc3 (Z3 nz wal supp unc3 sumN_eq_zero nz_zero)
open LibAccUnc3.Z3
open LibAccResid3 (r3 r3_lt r3_dv r3_eq)
open LibAccYBasis (Cong)
open LibMod (md)

/-! ### Reduction modulo 3 -/

def toZ : Nat → Z3
  | 0 => z0
  | 1 => z1
  | _ + 2 => z2

def red (a : Int) : Z3 := toZ (r3 a)

def mul3 : Z3 → Z3 → Z3
  | z0, z0 => z0
  | z0, z1 => z0
  | z0, z2 => z0
  | z1, z0 => z0
  | z1, z1 => z1
  | z1, z2 => z2
  | z2, z0 => z0
  | z2, z1 => z2
  | z2, z2 => z1

theorem cg_add {a b c d : Int} (h1 : Cong a c) (h2 : Cong b d) : Cong (a + b) (c + d) := by
  obtain ⟨k1, e1⟩ := h1
  obtain ⟨k2, e2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [show a + b - (c + d) = (a - c) + (b - d) by lib_int, e1, e2]
  generalize k1 = u; generalize k2 = v; lib_int

theorem cg_mul {a b c d : Int} (h1 : Cong a c) (h2 : Cong b d) : Cong (a * b) (c * d) := by
  obtain ⟨k1, e1⟩ := h1
  obtain ⟨k2, e2⟩ := h2
  refine ⟨a * k2 + d * k1, ?_⟩
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by lib_int, e1, e2]
  generalize k1 = u; generalize k2 = v; lib_int

theorem red_cong {a b : Int} (h : Cong a b) : red a = red b := by
  unfold red; rw [r3_eq h]

theorem no3 (u : Nat) (h : u + 3 < 3) : False :=
  Nat.not_succ_le_zero u (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

theorem tab_add : ∀ u v : Nat, u < 3 → v < 3 → toZ (md 3 (u + v)) = LibAccUnc3.add (toZ u) (toZ v)
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, 2, _, _ => rfl
  | 1, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 1, 2, _, _ => rfl
  | 2, 0, _, _ => rfl
  | 2, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | u + 3, _, h, _ => absurd h (no3 u)
  | 0, v + 3, _, h => absurd h (no3 v)
  | 1, v + 3, _, h => absurd h (no3 v)
  | 2, v + 3, _, h => absurd h (no3 v)

theorem tab_mul : ∀ u v : Nat, u < 3 → v < 3 → toZ (md 3 (u * v)) = mul3 (toZ u) (toZ v)
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, 2, _, _ => rfl
  | 1, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 1, 2, _, _ => rfl
  | 2, 0, _, _ => rfl
  | 2, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | u + 3, _, h, _ => absurd h (no3 u)
  | 0, v + 3, _, h => absurd h (no3 v)
  | 1, v + 3, _, h => absurd h (no3 v)
  | 2, v + 3, _, h => absurd h (no3 v)

theorem red_add (a b : Int) : red (a + b) = LibAccUnc3.add (red a) (red b) := by
  have c : Cong (a + b) (((r3 a + r3 b : Nat)) : Int) := by
    rw [Int.natCast_add]; exact cg_add (r3_dv a) (r3_dv b)
  rw [red_cong c]
  show toZ (md 3 (r3 a + r3 b)) = LibAccUnc3.add (toZ (r3 a)) (toZ (r3 b))
  exact tab_add (r3 a) (r3 b) (r3_lt a) (r3_lt b)

theorem red_mul (a b : Int) : red (a * b) = mul3 (red a) (red b) := by
  have c : Cong (a * b) (((r3 a * r3 b : Nat)) : Int) := by
    rw [Int.natCast_mul]; exact cg_mul (r3_dv a) (r3_dv b)
  rw [red_cong c]
  show toZ (md 3 (r3 a * r3 b)) = mul3 (toZ (r3 a)) (toZ (r3 b))
  exact tab_mul (r3 a) (r3 b) (r3_lt a) (r3_lt b)

theorem red_m1 : red (-1) = z2 := rfl
theorem red_one : red 1 = z1 := rfl
theorem red_two : red 2 = z2 := rfl

theorem m2_sub (a b : Z3) : LibAccUnc3.add a (mul3 z2 b) = LibAccUnc3.sub a b := by
  cases a <;> cases b <;> rfl

/-- Units of Z3. -/
def U3 (u : Z3) : Prop := nz u = 1

theorem nz_mul_unit (u y : Z3) (hu : U3 u) : nz (mul3 u y) = nz y := by
  cases u
  · exact Nat.noConfusion hu
  · cases y <;> rfl
  · cases y <;> rfl

theorem nz_mul_unitR (u y : Z3) (hu : U3 u) : nz (mul3 y u) = nz y := by
  cases u
  · exact Nat.noConfusion hu
  · cases y <;> rfl
  · cases y <;> rfl

theorem unit_mul (u v : Z3) (hu : U3 u) (hv : U3 v) : U3 (mul3 u v) := by
  cases u
  · exact Nat.noConfusion hu
  · cases v
    · exact Nat.noConfusion hv
    · rfl
    · rfl
  · cases v
    · exact Nat.noConfusion hv
    · rfl
    · rfl

theorem unit_sg (b : Bool) : U3 (red (sg b)) := by cases b <;> rfl

theorem unit_pow2 : ∀ k : Nat, U3 (red ((2 : Int) ^ k))
  | 0 => rfl
  | k + 1 => by
    show U3 (red ((2 : Int) ^ k * 2))
    rw [red_mul]; exact unit_mul _ _ (unit_pow2 k) rfl

theorem unit_val (σ : Bool) (k : Nat) : U3 (red (val σ k)) := by
  cases σ
  · exact unit_pow2 k
  · show U3 (red (-((2 : Int) ^ k)))
    rw [show -((2 : Int) ^ k) = (-1) * (2 : Int) ^ k by generalize (2 : Int) ^ k = z; lib_int, red_mul]
    exact unit_mul _ _ rfl (unit_pow2 k)

theorem red_P2 : ∀ k : Nat, red (P2 (2 * k)) = z1
  | 0 => rfl
  | k + 1 => by
    show red (2 * (2 * P2 (2 * k))) = z1
    rw [red_mul, red_mul, red_P2 k]; rfl

theorem par2k : ∀ k : Nat, par (2 * k) = false
  | 0 => rfl
  | k + 1 => by
    show (!!par (2 * k)) = false
    rw [par2k k]; rfl

/-- Reduction of an integer Walsh coefficient is the Z3 Walsh coefficient of the reduction. -/
theorem red_wal : ∀ (n : Nat) (f : List Bool → Int) (m : List Bool), m.length = n →
    red (sumV n (fun x => f x * eps m x)) = wal n (fun x => red (f x)) m
  | 0, f, [], _ => by
    show red (f [] * 1) = red (f [])
    rw [show f [] * 1 = f [] by generalize f [] = z; lib_int]
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | n + 1, f, false :: m, h => by
    have hm := Nat.succ.inj h
    show red (sumV n (fun x => f (false :: x) * eps m x) + sumV n (fun x => f (true :: x) * eps m x)) =
      LibAccUnc3.add (wal n (fun x => red (f (false :: x))) m) (wal n (fun x => red (f (true :: x))) m)
    rw [red_add, red_wal n (fun x => f (false :: x)) m hm, red_wal n (fun x => f (true :: x)) m hm]
  | n + 1, f, true :: m, h => by
    have hm := Nat.succ.inj h
    have e : sumV n (fun x => f (true :: x) * eps (true :: m) (true :: x)) =
        (-1) * sumV n (fun x => f (true :: x) * eps m x) := by
      rw [← sumV_mul]
      exact sumV_congr n _ _ (fun x _ => by
        show f (true :: x) * cond (!ip m x) (-1) 1 = (-1) * (f (true :: x) * cond (ip m x) (-1) 1)
        cases ip m x
        · show f (true :: x) * (-1) = (-1) * (f (true :: x) * 1); generalize f (true :: x) = z; lib_int
        · show f (true :: x) * 1 = (-1) * (f (true :: x) * (-1)); generalize f (true :: x) = z; lib_int)
    show red (sumV n (fun x => f (false :: x) * eps m x) + sumV n (fun x => f (true :: x) * eps (true :: m) (true :: x))) =
      LibAccUnc3.sub (wal n (fun x => red (f (false :: x))) m) (wal n (fun x => red (f (true :: x))) m)
    rw [e, red_add, red_mul, red_m1, red_wal n (fun x => f (false :: x)) m hm,
      red_wal n (fun x => f (true :: x)) m hm, m2_sub]

theorem red_sum_zero : ∀ (n : Nat) (h e : List Bool → Int), (∀ t, t.length = n → red (h t) = z0) →
    red (sumV n (fun t => h t * e t)) = z0
  | 0, h, e, hz => by
    show red (h [] * e []) = z0
    rw [red_mul, hz [] rfl]; cases red (e []) <;> rfl
  | n + 1, h, e, hz => by
    show red (sumV n (fun t => h (false :: t) * e (false :: t)) + sumV n (fun t => h (true :: t) * e (true :: t))) = z0
    rw [red_add, red_sum_zero n (fun t => h (false :: t)) (fun t => e (false :: t)) (fun t ht => hz _ (congrArg (· + 1) ht)),
      red_sum_zero n (fun t => h (true :: t)) (fun t => e (true :: t)) (fun t ht => hz _ (congrArg (· + 1) ht))]
    rfl

/-! ### The convolution identity -/

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl
theorem eps_sq (m x : List Bool) : eps m x * eps m x = 1 := by unfold eps; cases ip m x <;> rfl

theorem len_Mm (a : List Bool) : (Mm a).length = a.length := by
  unfold Mm; cases par (cntB a)
  · rfl
  · exact len_flip a

theorem g_shift (x a : List Bool) (h : x.length = a.length) :
    sg (e2 (lx x a)) = sg (e2 x) * sg (e2 a) * eps (Mm a) x := by
  rw [e2_polar x a h]
  unfold eps
  rw [ip_M a x h.symm]
  generalize e2 x = p; generalize e2 a = q; generalize ip a x = r
  generalize (par (cntB a) && par (cntB x)) = u
  cases p <;> cases q <;> cases r <;> cases u <;> rfl

theorem eps_pt (m x a : List Bool) (hx : x.length = a.length) (hm : m.length = x.length) :
    eps m (lx x a) = eps m x * eps m a := by
  rw [eps_comm m (lx x a) (by rw [len_lx x a hx]; exact hm), eps_comm m x hm, eps_comm m a (by rw [hm, hx]),
    eps_mul x a m hx]

/-- Correlation of g with a product of two characters. -/
theorem g_corr (n : Nat) (hn : par n = false) (t m : List Bool) (ht : t.length = n) (hm : m.length = n) :
    sumV n (fun x => sg (e2 x) * (eps t x * eps m x)) = sg (e2 (Mm t)) * eps m (Mm t) * Gw n m := by
  have ha : (Mm t).length = n := by rw [len_Mm, ht]
  have hMM : Mm (Mm t) = t := Mm_Mm t (by rw [ht]; exact hn)
  have step : ∀ x, x.length = n → sg (e2 x) * (eps t x * eps m x) =
      sg (e2 (Mm t)) * eps m (Mm t) * (sg (e2 (lx x (Mm t))) * eps m (lx x (Mm t))) := by
    intro x hx
    rw [g_shift x (Mm t) (by rw [hx, ha]), hMM, eps_pt m x (Mm t) (by rw [hx, ha]) (by rw [hm, hx])]
    have h1 := sg_sq (e2 (Mm t))
    have h2 := eps_sq m (Mm t)
    revert h1 h2
    generalize sg (e2 x) = G; generalize eps t x = E; generalize eps m x = F
    generalize sg (e2 (Mm t)) = A; generalize eps m (Mm t) = B
    intro h1 h2
    show G * (E * F) = A * B * (G * A * E * (F * B))
    rw [show A * B * (G * A * E * (F * B)) = (A * A) * (B * B) * (G * (E * F)) by lib_int, h1, h2]
    generalize G * (E * F) = z; lib_int
  rw [sumV_congr n _ _ step, sumV_mul,
    shift_inv n (fun y => sg (e2 y) * eps m y) (Mm t) ha]
  rfl

def Ih (n : Nat) (I : List Bool → Int) (t : List Bool) : Int := sumV n (fun x => I x * eps t x)

/-- **Convolution identity.** If g * I = s * I pointwise (g = (-1)^e2, n even), then
    2^n Ih(m) = s * Gw(m) * sum_t Ih(t) g(Mm t) eps_m(Mm t). -/
theorem conv_id (n : Nat) (hn : par n = false) (I : List Bool → Int) (s : Int) (hs : s * s = 1)
    (hI : ∀ x, x.length = n → sg (e2 x) * I x = s * I x) (m : List Bool) (hm : m.length = n) :
    P2 n * Ih n I m = s * Gw n m * sumV n (fun t => Ih n I t * (sg (e2 (Mm t)) * eps m (Mm t))) := by
  have e1 : P2 n * Ih n I m = s * sumV n (fun x => sg (e2 x) * (P2 n * I x) * eps m x) := by
    unfold Ih
    rw [← sumV_mul, ← sumV_mul]
    exact sumV_congr n _ _ (fun x hx => by
      have h := hI x hx
      have g2 := sg_sq (e2 x)
      revert h g2
      generalize sg (e2 x) = G; generalize I x = J; generalize eps m x = E; generalize P2 n = P
      intro h g2
      show P * (J * E) = s * (G * (P * J) * E)
      rw [show s * (G * (P * J) * E) = P * E * (s * (G * J)) by lib_int, h,
        show P * E * (s * (s * J)) = P * E * (s * s) * J by lib_int, hs]
      lib_int)
  have e2' : sumV n (fun x => sg (e2 x) * (P2 n * I x) * eps m x) =
      sumV n (fun x => sumV n (fun t => Ih n I t * (sg (e2 x) * (eps t x * eps m x)))) :=
    sumV_congr n _ _ (fun x hx => by
      rw [← inv_walsh n I x hx]
      unfold Ih
      rw [show sg (e2 x) * sumV n (fun t => sumV n (fun y => I y * eps t y) * eps t x) * eps m x =
          (sg (e2 x) * eps m x) * sumV n (fun t => sumV n (fun y => I y * eps t y) * eps t x) by
        generalize sumV n (fun t => sumV n (fun y => I y * eps t y) * eps t x) = S
        generalize sg (e2 x) = G; generalize eps m x = E; lib_int, ← sumV_mul]
      exact sumV_congr n _ _ (fun t _ => by
        generalize sumV n (fun y => I y * eps t y) = A
        generalize sg (e2 x) = G; generalize eps m x = E; generalize eps t x = F; lib_int))
  rw [e1, e2', sumV_swap]
  have e3 : sumV n (fun t => sumV n (fun x => Ih n I t * (sg (e2 x) * (eps t x * eps m x)))) =
      sumV n (fun t => Ih n I t * (sg (e2 (Mm t)) * eps m (Mm t) * Gw n m)) :=
    sumV_congr n _ _ (fun t ht => by rw [sumV_mul, g_corr n hn t m ht hm])
  have e4 : sumV n (fun t => Ih n I t * (sg (e2 (Mm t)) * eps m (Mm t) * Gw n m)) =
      Gw n m * sumV n (fun t => Ih n I t * (sg (e2 (Mm t)) * eps m (Mm t))) := by
    rw [← sumV_mul]
    exact sumV_congr n _ _ (fun t _ => by
      generalize Ih n I t = A; generalize sg (e2 (Mm t)) = G; generalize eps m (Mm t) = E
      generalize Gw n m = W; lib_int)
  rw [e3, e4]
  generalize sumV n (fun t => Ih n I t * (sg (e2 (Mm t)) * eps m (Mm t))) = S
  generalize Gw n m = W; lib_int

/-! ### The slice uncertainty bound -/

def dF (n : Nat) (I : List Bool → Int) (a : List Bool) : Int := Ih n I (Mm a) * sg (e2 a)

theorem reidx (n : Nat) (hn : par n = false) (I : List Bool → Int) (m : List Bool) :
    sumV n (fun t => Ih n I t * (sg (e2 (Mm t)) * eps m (Mm t))) = sumV n (fun a => dF n I a * eps m a) := by
  rw [← Mm_inv n hn (fun a => dF n I a * eps m a)]
  exact sumV_congr n _ _ (fun t ht => by
    show Ih n I t * (sg (e2 (Mm t)) * eps m (Mm t)) = Ih n I (Mm (Mm t)) * sg (e2 (Mm t)) * eps m (Mm t)
    rw [Mm_Mm t (by rw [ht]; exact hn)]
    generalize Ih n I t = A; generalize sg (e2 (Mm t)) = G; generalize eps m (Mm t) = E; lib_int)

/-- **slice_unc.** Let n = 2k and let I be a nonzero 0/1 function on {0,1}^n such that the second count bit e2 is
    constant on {I = 1}. Then the number T of Walsh coefficients of I that are nonzero mod 3 satisfies 2^n <= T*T. -/
theorem slice_unc (k : Nat) (I : List Bool → Int) (κ : Bool)
    (h01 : ∀ x, x.length = 2 * k → I x = 0 ∨ I x = 1)
    (hc : ∀ x, x.length = 2 * k → I x = 1 → e2 x = κ)
    (x0 : List Bool) (hx0 : x0.length = 2 * k) (h1 : I x0 = 1) :
    2 ^ (2 * k) ≤ sumN (2 * k) (fun m => nz (red (Ih (2 * k) I m))) *
      sumN (2 * k) (fun m => nz (red (Ih (2 * k) I m))) := by
  have hn := par2k k
  have hI : ∀ x, x.length = 2 * k → sg (e2 x) * I x = sg κ * I x := fun x hx => by
    cases h01 x hx with
    | inl h => rw [h]; generalize sg (e2 x) = a; generalize sg κ = b; lib_int
    | inr h => rw [hc x hx h]
  have key : ∀ m, m.length = 2 * k →
      nz (red (Ih (2 * k) I m)) = nz (wal (2 * k) (fun a => red (dF (2 * k) I a)) m) := fun m hm => by
    have c := conv_id (2 * k) hn I (sg κ) (sg_sq κ) hI m hm
    rw [reidx (2 * k) hn I m] at c
    obtain ⟨σ, hσ⟩ := g_bent k m hm
    rw [hσ] at c
    have r := congrArg red c
    rw [red_mul (P2 (2 * k)) (Ih (2 * k) I m), red_P2, red_mul (sg κ * val σ k), red_mul (sg κ) (val σ k),
      red_wal (2 * k) (dF (2 * k) I) m hm] at r
    have e1 : nz (mul3 z1 (red (Ih (2 * k) I m))) = nz (red (Ih (2 * k) I m)) := nz_mul_unit _ _ rfl
    rw [← e1, r, nz_mul_unit _ _ (unit_mul _ _ (unit_sg κ) (unit_val σ k))]
  have hS : supp (2 * k) (wal (2 * k) (fun a => red (dF (2 * k) I a))) =
      sumN (2 * k) (fun m => nz (red (Ih (2 * k) I m))) :=
    sumN_congr (2 * k) _ _ (fun m hm => (key m hm).symm)
  have hD : supp (2 * k) (fun a => red (dF (2 * k) I a)) = sumN (2 * k) (fun m => nz (red (Ih (2 * k) I m))) := by
    show sumN (2 * k) (fun a => nz (red (Ih (2 * k) I (Mm a) * sg (e2 a)))) = _
    rw [sumN_congr (2 * k) _ (fun a => nz (red (Ih (2 * k) I (Mm a))))
      (fun a _ => by rw [red_mul]; exact nz_mul_unitR _ _ (unit_sg _))]
    exact Mm_invN (2 * k) hn (fun a => nz (red (Ih (2 * k) I a)))
  have hpos : 1 ≤ supp (2 * k) (fun a => red (dF (2 * k) I a)) := by
    rw [hD]
    cases hT : sumN (2 * k) (fun m => nz (red (Ih (2 * k) I m))) with
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
    | zero =>
      exfalso
      have hz : ∀ t, t.length = 2 * k → red (Ih (2 * k) I t) = z0 :=
        fun t ht => nz_zero _ (sumN_eq_zero (2 * k) _ hT t ht)
      have e : sumV (2 * k) (fun m => Ih (2 * k) I m * eps m x0) = P2 (2 * k) * I x0 := inv_walsh (2 * k) I x0 hx0
      have r := congrArg red e
      rw [red_sum_zero (2 * k) (fun m => Ih (2 * k) I m) (fun m => eps m x0) hz, red_mul, red_P2, h1] at r
      have r' : z0 = z1 := r
      exact Z3.noConfusion r'
  have u := unc3 (2 * k) (fun a => red (dF (2 * k) I a)) hpos
  rw [hD, hS] at u
  exact u

end LibAccSliceUnc

#print axioms LibAccSliceUnc.slice_unc
#print axioms LibAccSliceUnc.reidx
#print axioms LibAccSliceUnc.conv_id
#print axioms LibAccSliceUnc.g_corr
#print axioms LibAccSliceUnc.g_shift
#print axioms LibAccSliceUnc.eps_pt
#print axioms LibAccSliceUnc.red_wal
#print axioms LibAccSliceUnc.red_sum_zero
#print axioms LibAccSliceUnc.red_add
#print axioms LibAccSliceUnc.red_mul
#print axioms LibAccSliceUnc.red_P2
#print axioms LibAccSliceUnc.unit_val
#print axioms LibAccSliceUnc.unit_sg
#print axioms LibAccSliceUnc.nz_mul_unit
#print axioms LibAccSliceUnc.par2k
#print axioms LibAccSliceUnc.len_Mm

#print axioms LibAccSliceUnc.cg_add
#print axioms LibAccSliceUnc.cg_mul
#print axioms LibAccSliceUnc.red_cong
#print axioms LibAccSliceUnc.no3
#print axioms LibAccSliceUnc.tab_add
#print axioms LibAccSliceUnc.tab_mul
#print axioms LibAccSliceUnc.red_m1
#print axioms LibAccSliceUnc.red_one
#print axioms LibAccSliceUnc.red_two
#print axioms LibAccSliceUnc.m2_sub
#print axioms LibAccSliceUnc.nz_mul_unitR
#print axioms LibAccSliceUnc.unit_mul
#print axioms LibAccSliceUnc.unit_pow2
#print axioms LibAccSliceUnc.sg_sq
#print axioms LibAccSliceUnc.eps_sq
