/-
  lib/acc/AccDavCover.lean — T46 shared library, P vs NP cell 5' (round 1024, Davenport ladder step 2).
  **Covering characters forces a zero sum in Z_6^B** (dav_cover): Alford-Granville-Pomerance, Annals 140 (1994),
  proof of Thm 1.1 (original checked), over F_7. Expanding prod_i (a_i - chi(g_i)) over the cube (expand), swapping
  with the character grid sum (csum_xs) and using orthogonality (AccChar6.csum_chi) leaves only zero-sum subsets;
  if every character is covered the sum is 0, but the empty subset alone gives a nonzero power of zeta (zp_ne).
  The subset is found by finite search (AccTBStep.exC), so no excluded middle. Lean 4 core only, no axioms.
-/
import lib.acc.AccChar6
import lib.acc.AccTBStep
namespace LibAccDavCover
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)

open LibAccChar6 (F7 K7 zp zp_add zp_md chi chi_congr setN csum csum_congr csum_mulr csum_chi rsP rsP_zero rsP_one allZ6 sum6 sum6_congr)
open LibAccInterp (setAt setAt_lt)
open LibAccWeakOr (allF allF_congr allF_spec)
open LibAccTBStep (exC exC_t exC_f cut cut_eq)

def prodF (f : Nat → F7) : Nat → F7
  | 0 => K7.one
  | n + 1 => K7.mul (prodF f n) (f n)

theorem prodF_congr (f g : Nat → F7) : ∀ n, (∀ i, i < n → f i = g i) → prodF f n = prodF g n
  | 0, _ => rfl
  | n + 1, h => by
    show K7.mul (prodF f n) (f n) = K7.mul (prodF g n) (g n)
    rw [prodF_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem prodF_zero (f : Nat → F7) : ∀ n, (∃ i, i < n ∧ f i = K7.zero) → prodF f n = K7.zero
  | 0, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | n + 1, ⟨i, hi, hz⟩ => by
    show K7.mul (prodF f n) (f n) = K7.zero
    match Nat.lt_or_ge i n with
    | .inl hl => rw [prodF_zero f n ⟨i, hl, hz⟩]; show (znR 6).mul (znR 6).zero _ = (znR 6).zero; lib_ring
    | .inr hg =>
      rw [← Nat.le_antisymm (Nat.le_of_lt_succ hi) hg, hz]; show (znR 6).mul _ (znR 6).zero = (znR 6).zero; lib_ring

theorem prodF_mul (f h : Nat → F7) : ∀ n, prodF (fun i => K7.mul (f i) (h i)) n = K7.mul (prodF f n) (prodF h n)
  | 0 => by show K7.one = K7.mul K7.one K7.one; show (znR 6).one = (znR 6).mul (znR 6).one (znR 6).one; lib_ring
  | n + 1 => by
    show K7.mul (prodF (fun i => K7.mul (f i) (h i)) n) (K7.mul (f n) (h n)) = K7.mul (K7.mul (prodF f n) (f n)) (K7.mul (prodF h n) (h n))
    rw [prodF_mul f h n]
    show (znR 6).mul ((znR 6).mul (prodF f n) (prodF h n)) ((znR 6).mul (f n) (h n))
      = (znR 6).mul ((znR 6).mul (prodF f n) (f n)) ((znR 6).mul (prodF h n) (h n))
    lib_ring

/-- Sum over x in {0,1}^n. -/
def xs (F : (Nat → Bool) → F7) : Nat → F7
  | 0 => F (fun _ => false)
  | n + 1 => K7.add (xs (fun x => F (setAt x n false)) n) (xs (fun x => F (setAt x n true)) n)

theorem xs_congr : ∀ n (F G : (Nat → Bool) → F7), (∀ x, F x = G x) → xs F n = xs G n
  | 0, _, _, h => h _
  | n + 1, F, G, h => by
    show K7.add (xs (fun x => F (setAt x n false)) n) (xs (fun x => F (setAt x n true)) n)
      = K7.add (xs (fun x => G (setAt x n false)) n) (xs (fun x => G (setAt x n true)) n)
    rw [xs_congr n _ _ (fun x => h _), xs_congr n (fun x => F (setAt x n true)) _ (fun x => h _)]

theorem xs_mulr : ∀ n (F : (Nat → Bool) → F7) (k : F7), xs (fun x => K7.mul (F x) k) n = K7.mul (xs F n) k
  | 0, _, _ => rfl
  | n + 1, F, k => by
    show K7.add (xs (fun x => K7.mul (F (setAt x n false)) k) n) (xs (fun x => K7.mul (F (setAt x n true)) k) n)
      = K7.mul (K7.add (xs (fun x => F (setAt x n false)) n) (xs (fun x => F (setAt x n true)) n)) k
    rw [xs_mulr n (fun x => F (setAt x n false)) k, xs_mulr n (fun x => F (setAt x n true)) k]
    show (znR 6).add ((znR 6).mul _ k) ((znR 6).mul _ k) = (znR 6).mul ((znR 6).add _ _) k
    lib_ring

theorem xs_zero : ∀ n (F : (Nat → Bool) → F7), (∀ x, F x = K7.zero) → xs F n = K7.zero
  | 0, _, h => h _
  | n + 1, F, h => by
    show K7.add (xs (fun x => F (setAt x n false)) n) (xs (fun x => F (setAt x n true)) n) = K7.zero
    rw [xs_zero n _ (fun x => h _), xs_zero n (fun x => F (setAt x n true)) (fun x => h _)]
    show (znR 6).add (znR 6).zero (znR 6).zero = (znR 6).zero; lib_ring

/-- **Product expansion over the cube.** -/
theorem expand (u v : Nat → F7) : ∀ n, prodF (fun i => K7.add (u i) (v i)) n
    = xs (fun x => prodF (fun i => cond (x i) (v i) (u i)) n) n
  | 0 => rfl
  | n + 1 => by
    show K7.mul (prodF (fun i => K7.add (u i) (v i)) n) (K7.add (u n) (v n))
      = K7.add (xs (fun x => prodF (fun i => cond (setAt x n false i) (v i) (u i)) (n + 1)) n)
          (xs (fun x => prodF (fun i => cond (setAt x n true i) (v i) (u i)) (n + 1)) n)
    have hb : ∀ b, xs (fun x => prodF (fun i => cond (setAt x n b i) (v i) (u i)) (n + 1)) n
        = K7.mul (xs (fun x => prodF (fun i => cond (x i) (v i) (u i)) n) n) (cond b (v n) (u n)) := fun b => by
      rw [← xs_mulr]
      apply xs_congr
      intro x
      show K7.mul (prodF (fun i => cond (setAt x n b i) (v i) (u i)) n) (cond (setAt x n b n) (v n) (u n)) = _
      rw [prodF_congr _ (fun i => cond (x i) (v i) (u i)) n (fun i hi => by rw [setAt_lt x n b i hi])]
      show K7.mul _ (cond (cond (Nat.beq n n) b (x n)) (v n) (u n)) = _
      rw [LibMod.beq_self]; rfl
    rw [hb false, hb true, expand u v n]
    show (znR 6).mul _ ((znR 6).add (u n) (v n)) = (znR 6).add ((znR 6).mul _ (u n)) ((znR 6).mul _ (v n))
    lib_ring

theorem sum6_add (f g : Nat → F7) : sum6 (fun t => K7.add (f t) (g t)) = K7.add (sum6 f) (sum6 g) := by
  show (znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add (f 0) (g 0)) ((znR 6).add (f 1) (g 1)))
    ((znR 6).add (f 2) (g 2))) ((znR 6).add (f 3) (g 3))) ((znR 6).add (f 4) (g 4))) ((znR 6).add (f 5) (g 5))
    = (znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5))
      ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add (g 0) (g 1)) (g 2)) (g 3)) (g 4)) (g 5))
  lib_ring

theorem csum_add : ∀ B (F G : (Nat → Nat) → F7), csum (fun c => K7.add (F c) (G c)) B = K7.add (csum F B) (csum G B)
  | 0, _, _ => rfl
  | B + 1, F, G => by
    show sum6 (fun t => csum (fun c => K7.add (F (setN c B t)) (G (setN c B t))) B)
      = K7.add (sum6 (fun t => csum (fun c => F (setN c B t)) B)) (sum6 (fun t => csum (fun c => G (setN c B t)) B))
    rw [sum6_congr _ _ (fun t => csum_add B (fun c => F (setN c B t)) (fun c => G (setN c B t)))]
    exact sum6_add _ _

theorem csum_xs : ∀ n B (G : (Nat → Nat) → (Nat → Bool) → F7),
    csum (fun c => xs (G c) n) B = xs (fun x => csum (fun c => G c x) B) n
  | 0, _, _ => rfl
  | n + 1, B, G => by
    show csum (fun c => K7.add (xs (fun x => G c (setAt x n false)) n) (xs (fun x => G c (setAt x n true)) n)) B
      = K7.add (xs (fun x => csum (fun c => G c (setAt x n false)) B) n) (xs (fun x => csum (fun c => G c (setAt x n true)) B) n)
    rw [csum_add, csum_xs n B (fun c x => G c (setAt x n false)), csum_xs n B (fun c x => G c (setAt x n true))]

theorem setN_lt6 (c : Nat → Nat) (B t : Nat) (ht : t < 6) (hc : ∀ b, b < B → c b < 6) :
    ∀ b, b < B + 1 → setN c B t b < 6 := fun b hb => by
  show cond (Nat.beq b B) t (c b) < 6
  match Nat.lt_or_ge b B with
  | .inl hl => rw [LibAccCube1.beq_lt b B hl]; exact hc b hl
  | .inr hg =>
    rw [Nat.le_antisymm (Nat.le_of_lt_succ hb) hg, LibMod.beq_self]; exact ht

theorem sum6_zero (f : Nat → F7) (h : ∀ t, t < 6 → f t = K7.zero) : sum6 f = K7.zero := by
  unfold sum6
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide)]
  show (znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add (znR 6).zero (znR 6).zero) (znR 6).zero) (znR 6).zero)
    (znR 6).zero) (znR 6).zero = (znR 6).zero
  lib_ring

theorem csum_zero : ∀ B (F : (Nat → Nat) → F7), (∀ c, (∀ b, b < B → c b < 6) → F c = K7.zero) → csum F B = K7.zero
  | 0, F, h => h _ (fun b hb => absurd hb (Nat.not_lt_zero b))
  | B + 1, F, h => by
    show sum6 (fun t => csum (fun c => F (setN c B t)) B) = K7.zero
    exact sum6_zero _ (fun t ht => csum_zero B _ (fun c hc => h _ (setN_lt6 c B t ht hc)))

/-- Sum of the vectors g i over i < n with x i = true, coordinate b. -/
def sumG (g : Nat → Nat → Nat) (x : Nat → Bool) (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumG g x b n + cond (x n) (g n b) 0

def anyT (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => anyT x n || x n

theorem sumG_congr (g : Nat → Nat → Nat) (x y : Nat → Bool) (b : Nat) : ∀ n, (∀ i, i < n → x i = y i) → sumG g x b n = sumG g y b n
  | 0, _ => rfl
  | n + 1, h => by
    show sumG g x b n + cond (x n) (g n b) 0 = sumG g y b n + cond (y n) (g n b) 0
    rw [sumG_congr g x y b n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem anyT_congr (x y : Nat → Bool) : ∀ n, (∀ i, i < n → x i = y i) → anyT x n = anyT y n
  | 0, _ => rfl
  | n + 1, h => by
    show (anyT x n || x n) = (anyT y n || y n)
    rw [anyT_congr x y n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem anyT_f (x : Nat → Bool) : ∀ n, anyT x n = false → ∀ i, i < n → x i = false
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (anyT x n || x n) = false := h
    cases e1 : anyT x n
    · cases e2 : x n
      · match Nat.lt_or_ge i n with
        | .inl hl => exact anyT_f x n e1 i hl
        | .inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) hg]; exact e2
      · rw [e1, e2] at h'; exact absurd h' (fun q => Bool.noConfusion q)
    · rw [e1] at h'; exact absurd h' (fun q => Bool.noConfusion q)

theorem sumG_false (g : Nat → Nat → Nat) (b : Nat) : ∀ n, sumG g (fun _ => false) b n = 0
  | 0 => rfl
  | n + 1 => sumG_false g b n

theorem chi_add (c v w : Nat → Nat) : ∀ B, chi c (fun b => v b + w b) B = K7.mul (chi c v B) (chi c w B)
  | 0 => by show (znR 6).one = (znR 6).mul (znR 6).one (znR 6).one; lib_ring
  | B + 1 => by
    show K7.mul (chi c (fun b => v b + w b) B) (zp (c B * (v B + w B)))
      = K7.mul (K7.mul (chi c v B) (zp (c B * v B))) (K7.mul (chi c w B) (zp (c B * w B)))
    rw [chi_add c v w B, Nat.left_distrib, zp_add]
    show (znR 6).mul ((znR 6).mul (chi c v B) (chi c w B)) ((znR 6).mul (zp (c B * v B)) (zp (c B * w B)))
      = (znR 6).mul ((znR 6).mul (chi c v B) (zp (c B * v B))) ((znR 6).mul (chi c w B) (zp (c B * w B)))
    lib_ring

theorem chi_zero (c : Nat → Nat) : ∀ B, chi c (fun _ => 0) B = K7.one
  | 0 => rfl
  | B + 1 => by
    show K7.mul (chi c (fun _ => 0) B) (zp (c B * 0)) = K7.one
    rw [chi_zero c B]; show (znR 6).mul (znR 6).one (znR 6).one = (znR 6).one; lib_ring

theorem prod_chi (g : Nat → Nat → Nat) (x : Nat → Bool) (c : Nat → Nat) (B : Nat) :
    ∀ n, prodF (fun i => cond (x i) (chi c (g i) B) K7.one) n = chi c (fun b => sumG g x b n) B
  | 0 => (chi_zero c B).symm
  | n + 1 => by
    show K7.mul (prodF (fun i => cond (x i) (chi c (g i) B) K7.one) n) (cond (x n) (chi c (g n) B) K7.one)
      = chi c (fun b => sumG g x b n + cond (x n) (g n b) 0) B
    rw [chi_add, prod_chi g x c B n]
    cases h : x n
    · show _ = K7.mul _ (chi c (fun _ => 0) B); rw [chi_zero]; rfl
    · rfl

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem prodF_zp (f : Nat → Nat) : ∀ n, prodF (fun i => zp (f i)) n = zp (sumN f n)
  | 0 => rfl
  | n + 1 => by
    show K7.mul (prodF (fun i => zp (f i)) n) (zp (f n)) = zp (sumN f n + f n)
    rw [prodF_zp f n, zp_add]

theorem zp_ne (t : Nat) : (zp t).val ≠ 0 := by
  rw [zp_md]
  have h := LibMod.md_lt (by decide : 0 < 6) t
  generalize md 6 t = v at h
  match v, h with
  | 0, _ => exact fun q => Nat.noConfusion q
  | 1, _ => exact fun q => Nat.noConfusion q
  | 2, _ => exact fun q => Nat.noConfusion q
  | 3, _ => exact fun q => Nat.noConfusion q
  | 4, _ => exact fun q => Nat.noConfusion q
  | 5, _ => exact fun q => Nat.noConfusion q
  | k + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

theorem allZ6_zero (v : Nat → Nat) : ∀ B, (∀ b, b < B → v b = 0) → allZ6 v B = true
  | 0, _ => rfl
  | B + 1, h => by
    show (allZ6 v B && Nat.beq (md 6 (v B)) 0) = true
    rw [allZ6_zero v B (fun b hb => h b (Nat.lt_succ_of_lt hb)), h B (Nat.lt_succ_self B)]; rfl

theorem rsP_congr (v w : Nat → Nat) : ∀ B, (∀ b, b < B → v b = w b) → rsP v B = rsP w B
  | 0, _ => rfl
  | B + 1, h => by
    show K7.mul (rsP v B) (LibAccChar6.rs (v B)) = K7.mul (rsP w B) (LibAccChar6.rs (w B))
    rw [rsP_congr v w B (fun b hb => h b (Nat.lt_succ_of_lt hb)), h B (Nat.lt_succ_self B)]

theorem allZ6_congr (v w : Nat → Nat) : ∀ B, (∀ b, b < B → v b = w b) → allZ6 v B = allZ6 w B
  | 0, _ => rfl
  | B + 1, h => by
    show (allZ6 v B && Nat.beq (md 6 (v B)) 0) = (allZ6 w B && Nat.beq (md 6 (w B)) 0)
    rw [allZ6_congr v w B (fun b hb => h b (Nat.lt_succ_of_lt hb)), h B (Nat.lt_succ_self B)]

/-- Sum over the cube of a function that vanishes off the origin. -/
theorem xs_single : ∀ n (F : (Nat → Bool) → F7), (∀ x, anyT x n = true → F x = K7.zero) →
    (∀ x, (∀ i, i < n → x i = false) → F x = F (fun _ => false)) → xs F n = F (fun _ => false)
  | 0, _, _, _ => rfl
  | n + 1, F, hz, hc => by
    show K7.add (xs (fun x => F (setAt x n false)) n) (xs (fun x => F (setAt x n true)) n) = F (fun _ => false)
    have h1 : xs (fun x => F (setAt x n true)) n = K7.zero := xs_zero n _ (fun x => hz _ (by
      show (anyT (setAt x n true) n || setAt x n true n) = true
      show (anyT (setAt x n true) n || cond (Nat.beq n n) true (x n)) = true
      rw [LibMod.beq_self]; show (anyT (setAt x n true) n || true) = true; rw [Bool.or_true]))
    have h0 : xs (fun x => F (setAt x n false)) n = F (setAt (fun _ => false) n false) := xs_single n _
      (fun x hx => hz _ (by
        show (anyT (setAt x n false) n || setAt x n false n) = true
        rw [anyT_congr (setAt x n false) x n (fun i hi => setAt_lt x n false i hi), hx]; rfl))
      (fun x hx => by
        rw [hc (setAt x n false) (fun i hi => by
          show cond (Nat.beq i n) false (x i) = false
          cases e : Nat.beq i n
          · match Nat.lt_or_ge i n with
            | .inl hl => exact hx i hl
            | .inr hg =>
              rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) hg, LibMod.beq_self] at e; exact absurd e (fun q => Bool.noConfusion q)
          · rfl),
          hc (setAt (fun _ => false) n false) (fun i _ => by show cond (Nat.beq i n) false false = false; cases Nat.beq i n <;> rfl)])
    rw [h0, h1, hc (setAt (fun _ => false) n false) (fun i _ => by show cond (Nat.beq i n) false false = false; cases Nat.beq i n <;> rfl)]
    show (znR 6).add _ (znR 6).zero = _; lib_ring

/-- The predicate "x is a nonempty zero-sum choice". -/
def Pz (g : Nat → Nat → Nat) (n B : Nat) (x : Nat → Bool) : Bool := anyT x n && allZ6 (fun b => sumG g x b n) B

def Aof (a : Nat → Nat) (n : Nat) (x : Nat → Bool) : F7 := prodF (fun i => cond (x i) (K7.neg K7.one) (zp (a i))) n

/-- **Covering characters forces a zero sum** (Alford-Granville-Pomerance, Annals 140 (1994), proof of Thm 1.1,
    over F_7 for Z_6^B). If exponents a_i are such that every character c of Z_6^B takes the value zeta^(a_i) at some
    g_i (i < n), then some nonempty subset of g_0..g_{n-1} sums to 0 mod 6 in every coordinate b < B. -/
theorem dav_cover (n B : Nat) (g : Nat → Nat → Nat) (a : Nat → Nat)
    (hcov : ∀ c, (∀ b, b < B → c b < 6) → ∃ i, i < n ∧ chi c (g i) B = zp (a i)) :
    ∃ x, anyT x n = true ∧ allZ6 (fun b => sumG g x b n) B = true := by
  cases e : exC (Pz g n B) n
  · have hP : ∀ x, Pz g n B (cut x n) = false := exC_f n (Pz g n B) (fun q q' h => by
      show (anyT q n && allZ6 (fun b => sumG g q b n) B) = (anyT q' n && allZ6 (fun b => sumG g q' b n) B)
      rw [anyT_congr q q' n (fun i _ => h i),
        allZ6_congr (fun b => sumG g q b n) (fun b => sumG g q' b n) B (fun b _ => sumG_congr g q q' b n (fun i _ => h i))]) e
    have hz : ∀ x, anyT x n = true → allZ6 (fun b => sumG g x b n) B = false := fun x hx => by
      have h2 : (anyT (cut x n) n && allZ6 (fun b => sumG g (cut x n) b n) B) = false := hP x
      rw [anyT_congr _ x n (fun i hi => cut_eq x n i hi),
        allZ6_congr _ (fun b => sumG g x b n) B (fun b _ => sumG_congr g _ x b n (fun i hi => cut_eq x n i hi)), hx] at h2
      exact h2
    have T1 : csum (fun c => prodF (fun i => K7.add (zp (a i)) (K7.neg (chi c (g i) B))) n) B = K7.zero :=
      csum_zero B _ (fun c hc => by
        obtain ⟨i, hi, he⟩ := hcov c hc
        exact prodF_zero _ n ⟨i, hi, by
          show K7.add (zp (a i)) (K7.neg (chi c (g i) B)) = K7.zero
          rw [he]; show (znR 6).add (zp (a i)) ((znR 6).neg (zp (a i))) = (znR 6).zero; lib_ring⟩)
    have T2 : csum (fun c => prodF (fun i => K7.add (zp (a i)) (K7.neg (chi c (g i) B))) n) B
        = xs (fun x => K7.mul (rsP (fun b => sumG g x b n) B) (Aof a n x)) n := by
      rw [csum_congr _ _ (fun c => expand (fun i => zp (a i)) (fun i => K7.neg (chi c (g i) B)) n) B, csum_xs]
      apply xs_congr; intro x
      rw [csum_congr _ (fun c => K7.mul (chi c (fun b => sumG g x b n) B) (Aof a n x)) (fun c => by
        rw [← prod_chi g x c B n]
        show _ = K7.mul _ (prodF (fun i => cond (x i) (K7.neg K7.one) (zp (a i))) n)
        rw [← prodF_mul]
        exact prodF_congr _ _ n (fun i _ => by
          cases x i
          · show zp (a i) = K7.mul K7.one (zp (a i))
            show _ = (znR 6).mul (znR 6).one _; lib_ring
          · show K7.neg (chi c (g i) B) = K7.mul (chi c (g i) B) (K7.neg K7.one)
            show (znR 6).neg _ = (znR 6).mul _ ((znR 6).neg (znR 6).one); lib_ring)) B, csum_mulr, csum_chi]
    have T3 : xs (fun x => K7.mul (rsP (fun b => sumG g x b n) B) (Aof a n x)) n
        = K7.mul (rsP (fun b => sumG g (fun _ => false) b n) B) (Aof a n (fun _ => false)) :=
      xs_single n _ (fun x hx => by
          rw [rsP_zero _ B (hz x hx)]; show (znR 6).mul (znR 6).zero _ = (znR 6).zero; lib_ring)
        (fun x hx => by
          rw [rsP_congr (fun b => sumG g x b n) (fun b => sumG g (fun _ => false) b n) B
            (fun b _ => sumG_congr g x _ b n hx)]
          show K7.mul _ (prodF (fun i => cond (x i) (K7.neg K7.one) (zp (a i))) n)
            = K7.mul _ (prodF (fun i => cond false (K7.neg K7.one) (zp (a i))) n)
          rw [prodF_congr (fun i => cond (x i) (K7.neg K7.one) (zp (a i))) (fun i => cond false (K7.neg K7.one) (zp (a i))) n
            (fun i hi => by rw [hx i hi])])
    have hA : Aof a n (fun _ => false) = zp (sumN a n) := prodF_zp a n
    have hR := rsP_one (fun b => sumG g (fun _ => false) b n) B (allZ6_zero _ B (fun b _ => sumG_false g b n))
    have hT := T1.symm.trans (T2.trans T3)
    rw [hA] at hT
    match hR with
    | .inl h1 =>
      have q : rsP (fun b => sumG g (fun _ => false) b n) B = zp 0 := LibMod.ext 6 h1
      rw [q, ← zp_add] at hT
      exact absurd (congrArg Subtype.val hT).symm (zp_ne _)
    | .inr h6 =>
      have q : rsP (fun b => sumG g (fun _ => false) b n) B = zp 3 := LibMod.ext 6 h6
      rw [q, ← zp_add] at hT
      exact absurd (congrArg Subtype.val hT).symm (zp_ne _)
  · obtain ⟨q, hq⟩ := exC_t n (Pz g n B) e
    have hq' : (anyT q n && allZ6 (fun b => sumG g q b n) B) = true := hq
    cases e1 : anyT q n
    · rw [e1] at hq'; exact absurd hq' (fun h => Bool.noConfusion h)
    · rw [e1] at hq'; exact ⟨q, e1, hq'⟩

end LibAccDavCover

#print axioms LibAccDavCover.prodF
#print axioms LibAccDavCover.prodF_congr
#print axioms LibAccDavCover.prodF_zero
#print axioms LibAccDavCover.prodF_mul
#print axioms LibAccDavCover.xs
#print axioms LibAccDavCover.xs_congr
#print axioms LibAccDavCover.xs_mulr
#print axioms LibAccDavCover.xs_zero
#print axioms LibAccDavCover.expand
#print axioms LibAccDavCover.sum6_add
#print axioms LibAccDavCover.csum_add
#print axioms LibAccDavCover.csum_xs
#print axioms LibAccDavCover.setN_lt6
#print axioms LibAccDavCover.sum6_zero
#print axioms LibAccDavCover.csum_zero
#print axioms LibAccDavCover.sumG
#print axioms LibAccDavCover.anyT
#print axioms LibAccDavCover.sumG_congr
#print axioms LibAccDavCover.anyT_congr
#print axioms LibAccDavCover.anyT_f
#print axioms LibAccDavCover.sumG_false
#print axioms LibAccDavCover.chi_add
#print axioms LibAccDavCover.chi_zero
#print axioms LibAccDavCover.prod_chi
#print axioms LibAccDavCover.sumN
#print axioms LibAccDavCover.prodF_zp
#print axioms LibAccDavCover.zp_ne
#print axioms LibAccDavCover.allZ6_zero
#print axioms LibAccDavCover.rsP_congr
#print axioms LibAccDavCover.allZ6_congr
#print axioms LibAccDavCover.xs_single
#print axioms LibAccDavCover.Pz
#print axioms LibAccDavCover.Aof
#print axioms LibAccDavCover.dav_cover
