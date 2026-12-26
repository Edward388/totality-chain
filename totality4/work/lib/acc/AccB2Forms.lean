/-
  lib/acc/AccB2Forms.lean — T46 shared library, P vs NP cell 5' (round 641, ladder Y10f). **The second count bit is
  hard for functions of few linear forms mod 3.** If r linear forms L_g(x) = sum_j A g j x_j (g < r) on n Boolean
  inputs separate the second bit of the count, in the sense that equal residues of all L_g mod 3 force equal
  bit 1 of the count, then 16^n <= 2 * 3^r * 15^n (b2_forms); in particular n < 18 (r + 1) (b2_forms_lin). This covers
  any circuit whose output is a function of r MOD_3 gates on the inputs (XOR, MAJ or any other top gate) and gives
  r >= n/18 - 1 gates with no condition on the gate supports. Proof: the sum over b in Z_3^r of |sum_x a_x w^(b.L(x))|^2
  is 4 * 3^r times sum_{x,y} a_x a_y [L(x) = L(y) mod 3] (AccZ3Orth, AccEisSum); this is the same for a_x = 1 and
  a_x = (-1)^(bit 1 of the count) because the fibres are monochromatic; the b = 0 term with a = 1 is 4 * 4^n and each
  term with a = (-1)^b2 is at most 8 * 15^n / 4^n (AccEisRun.T_bound). Ladder Y10 (PNP_MAG 636), the d = 1 case of
  the exponential-sum bounds in Bourgain, C. R. Acad. Sci. Paris I 340 (2005), proved here directly.
    gs_add, gs_mul, gs_zero, comb_lf, comb2, S, tt, isum_congr, sum_form, e3_cases, ind01, md3_small, md3_eq,
    fI_sq, bit1, fI_bit, sum_same, bsumN, cast_bsum, bsumN_ge, bsumN_le, bsumN_mul, csum_one, n4_const, pw2,
    pw4, S_zero, S_T, b2_forms, pow_add', one_pow', base18, stepGen, regroup, c18, step18, b2_forms_lin
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ3Orth
namespace LibAccB2Forms
set_option autoImplicit false
open LibAccEisQ (n4 nI n4_cast cast_eq)
open LibAccEisSum (psc pw csum isum nI_csum cI)
open LibAccEisRun (eU eV fI cnt lf T T_bound csum_congr)
open LibAccZ3Orth (upd upd_lt upd_self gs gs_congr bsumI bsumI_congr bsumI_mul bsumI_isum orthI e3 indP)
open LibMod (md)

theorem gs_add : ∀ r (F G : Nat → Nat), gs r (fun g => F g + G g) = gs r F + gs r G
  | 0, _, _ => rfl
  | r + 1, F, G => by
    show gs r (fun g => F g + G g) + (F r + G r) = gs r F + F r + (gs r G + G r)
    rw [gs_add r F G]
    generalize gs r F = a; generalize gs r G = b; generalize F r = c; generalize G r = d
    lib_nat

theorem gs_mul (c : Nat) : ∀ r (F : Nat → Nat), gs r (fun g => c * F g) = c * gs r F
  | 0, _ => rfl
  | r + 1, F => by
    show gs r (fun g => c * F g) + c * F r = c * (gs r F + F r)
    rw [gs_mul c r F, Nat.left_distrib]

theorem gs_zero : ∀ r, gs r (fun _ => 0) = 0
  | 0 => rfl
  | r + 1 => by show gs r (fun _ => 0) + 0 = 0; rw [gs_zero r]

/-- The combined form has weights lb b j = sum_g b_g A g j. -/
theorem comb_lf (A : Nat → Nat → Nat) (b : Nat → Nat) (r : Nat) :
    ∀ x : List Bool, gs r (fun g => b g * lf (A g) x) = lf (fun j => gs r (fun g => b g * A g j)) x
  | [] => (gs_congr r _ (fun _ => 0) (fun g _ => Nat.mul_zero (b g))).trans (gs_zero r)
  | false :: w => by
    show gs r (fun g => b g * (0 + lf (A g) w)) = 0 + lf (fun j => gs r (fun g => b g * A g j)) w
    rw [Nat.zero_add, gs_congr r _ (fun g => b g * lf (A g) w) (fun g _ => by rw [Nat.zero_add])]
    exact comb_lf A b r w
  | true :: w => by
    show gs r (fun g => b g * (A g w.length + lf (A g) w))
      = gs r (fun g => b g * A g w.length) + lf (fun j => gs r (fun g => b g * A g j)) w
    rw [gs_congr r _ (fun g => b g * A g w.length + b g * lf (A g) w) (fun g _ => Nat.left_distrib _ _ _), gs_add,
      comb_lf A b r w]

theorem comb2 (A : Nat → Nat → Nat) (b : Nat → Nat) (r : Nat) (x y : List Bool) :
    gs r (fun g => b g * lf (A g) x) + 2 * gs r (fun g => b g * lf (A g) y)
      = gs r (fun g => b g * (lf (A g) x + 2 * lf (A g) y)) := by
  rw [← gs_mul, ← gs_add]
  apply gs_congr; intro g _
  generalize b g = c; generalize lf (A g) x = p; generalize lf (A g) y = q
  lib_nat

def S (n r : Nat) (A : Nat → Nat → Nat) (a : List Bool → Int) (b : Nat → Nat) : Int × Int :=
  csum n (fun x => psc (a x) (pw (gs r (fun g => b g * lf (A g) x))))

def tt (A : Nat → Nat → Nat) (x y : List Bool) : Nat → Nat := fun g => lf (A g) x + 2 * lf (A g) y

theorem isum_congr : ∀ n (F G : List Bool → Int), (∀ w, w.length = n → F w = G w) → isum n F = isum n G
  | 0, _, _, h => h [] rfl
  | n + 1, F, G, h => by
    show isum n (fun w => F (false :: w)) + isum n (fun w => F (true :: w))
      = isum n (fun w => G (false :: w)) + isum n (fun w => G (true :: w))
    rw [isum_congr n _ _ (fun w hw => h (false :: w) (congrArg (· + 1) hw)),
      isum_congr n _ _ (fun w hw => h (true :: w) (congrArg (· + 1) hw))]

/-- **Parseval on Z_3^r.** -/
theorem sum_form (n r : Nat) (A : Nat → Nat → Nat) (a : List Bool → Int) :
    bsumI r (fun b => nI (S n r A a b))
      = 2 * isum n (fun x => isum n (fun y => a x * a y * (2 * ((3 : Int) ^ r * indP r (tt A x y))))) := by
  rw [bsumI_congr r (fun b => nI (S n r A a b))
      (fun b => 2 * isum n (fun x => isum n (fun y =>
        a x * a y * cI (gs r (fun g => b g * lf (A g) x) + 2 * gs r (fun g => b g * lf (A g) y)))))
      (fun b => nI_csum n a (fun x => gs r (fun g => b g * lf (A g) x))), bsumI_mul, bsumI_isum]
  apply congrArg (2 * ·)
  apply isum_congr n; intro x _
  rw [bsumI_isum]
  apply isum_congr n; intro y _
  rw [bsumI_mul]
  apply congrArg (a x * a y * ·)
  rw [← orthI (tt A x y) r]
  apply bsumI_congr; intro b
  rw [comb2]
  rfl

theorem e3_cases (k : Nat) : e3 k = 0 ∨ (e3 k = 1 ∧ md 3 k = 0) := by
  unfold e3
  generalize md 3 k = s
  match s with
  | 0 => exact Or.inr ⟨rfl, rfl⟩
  | _ + 1 => exact Or.inl rfl

theorem ind01 (t : Nat → Nat) : ∀ r, indP r t = 0 ∨ (indP r t = 1 ∧ ∀ g, g < r → md 3 (t g) = 0)
  | 0 => Or.inr ⟨rfl, fun g hg => absurd hg (Nat.not_lt_zero g)⟩
  | r + 1 => by
    show indP r t * e3 (t r) = 0 ∨ (indP r t * e3 (t r) = 1 ∧ ∀ g, g < r + 1 → md 3 (t g) = 0)
    cases ind01 t r with
    | inl h => rw [h]; exact Or.inl (by generalize e3 (t r) = E; lib_int)
    | inr h =>
      cases e3_cases (t r) with
      | inl he => rw [he]; exact Or.inl (Int.mul_zero _)
      | inr he =>
        rw [h.1, he.1]
        refine Or.inr ⟨rfl, fun g hg => ?_⟩
        cases Nat.lt_or_ge g r with
        | inl hl => exact h.2 g hl
        | inr hge =>
          have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) hge
          rw [this]; exact he.2

theorem md3_small (s u : Nat) (hs : s < 3) (hu : u < 3) (h : md 3 (s + md 3 (2 * u)) = 0) : s = u :=
  match s, u, hs, hu with
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => absurd h (by decide)
  | 0, 2, _, _ => absurd h (by decide)
  | 1, 0, _, _ => absurd h (by decide)
  | 1, 1, _, _ => rfl
  | 1, 2, _, _ => absurd h (by decide)
  | 2, 0, _, _ => absurd h (by decide)
  | 2, 1, _, _ => absurd h (by decide)
  | 2, 2, _, _ => rfl
  | _ + 3, _, hs, _ => absurd hs (Nat.not_lt_of_le (Nat.le_add_left 3 _))
  | 0, _ + 3, _, hu => absurd hu (Nat.not_lt_of_le (Nat.le_add_left 3 _))
  | 1, _ + 3, _, hu => absurd hu (Nat.not_lt_of_le (Nat.le_add_left 3 _))
  | 2, _ + 3, _, hu => absurd hu (Nat.not_lt_of_le (Nat.le_add_left 3 _))

theorem md3_eq (a b : Nat) (h : md 3 (a + 2 * b) = 0) : md 3 a = md 3 b := by
  have h3 : (0 : Nat) < 3 := Nat.succ_pos 2
  rw [LibMod.md_add h3, ← LibMod.md_mul_r h3 2 b] at h
  exact md3_small _ _ (LibMod.md_lt h3 a) (LibMod.md_lt h3 b) h

theorem fI_sq : ∀ c, fI c * fI c = 1
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 => fI_sq c

/-- Bit 1 of the count. -/
def bit1 : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true
  | c + 4 => bit1 c

theorem fI_bit : ∀ c, fI c = cond (bit1 c) (-1) 1
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 => fI_bit c

/-- Monochromatic fibres make the two sums agree. -/
theorem sum_same (n r : Nat) (A : Nat → Nat → Nat)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g < r → md 3 (lf (A g) x) = md 3 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    bsumI r (fun b => nI (S n r A (fun x => fI (cnt x)) b)) = bsumI r (fun b => nI (S n r A (fun _ => 1) b)) := by
  rw [sum_form, sum_form]
  apply congrArg (2 * ·)
  apply isum_congr n; intro x hx
  apply isum_congr n; intro y hy
  show fI (cnt x) * fI (cnt y) * (2 * ((3 : Int) ^ r * indP r (tt A x y)))
    = 1 * 1 * (2 * ((3 : Int) ^ r * indP r (tt A x y)))
  cases ind01 (tt A x y) r with
  | inl h0 =>
    rw [h0]
    generalize fI (cnt x) = p; generalize fI (cnt y) = q; generalize (3 : Int) ^ r = P
    lib_int
  | inr h1 =>
    have hb : bit1 (cnt x) = bit1 (cnt y) := H x y hx hy (fun g hg => md3_eq _ _ (h1.2 g hg))
    have hf : fI (cnt x) = fI (cnt y) := by rw [fI_bit, fI_bit, hb]
    rw [← hf, fI_sq]
    generalize 2 * ((3 : Int) ^ r * indP r (tt A x y)) = K
    lib_int

def bsumN : Nat → ((Nat → Nat) → Nat) → Nat
  | 0, G => G (fun _ => 0)
  | r + 1, G => bsumN r (fun b => G (upd b r 0)) + bsumN r (fun b => G (upd b r 1)) + bsumN r (fun b => G (upd b r 2))

theorem cast_bsum : ∀ r (F : (Nat → Nat) → Nat), ((bsumN r F : Nat) : Int) = bsumI r (fun b => ((F b : Nat) : Int))
  | 0, _ => rfl
  | r + 1, F => by
    show ((bsumN r (fun b => F (upd b r 0)) + bsumN r (fun b => F (upd b r 1)) + bsumN r (fun b => F (upd b r 2)) : Nat) : Int)
      = bsumI r (fun b => ((F (upd b r 0) : Nat) : Int)) + bsumI r (fun b => ((F (upd b r 1) : Nat) : Int))
        + bsumI r (fun b => ((F (upd b r 2) : Nat) : Int))
    rw [Int.natCast_add, Int.natCast_add, cast_bsum r, cast_bsum r, cast_bsum r]

theorem bsumN_ge (c : Nat) : ∀ r (F : (Nat → Nat) → Nat), (∀ b, (∀ g, g < r → b g = 0) → c ≤ F b) → c ≤ bsumN r F
  | 0, _, h => h _ (fun _ _ => rfl)
  | r + 1, F, h => by
    show c ≤ bsumN r (fun b => F (upd b r 0)) + bsumN r (fun b => F (upd b r 1)) + bsumN r (fun b => F (upd b r 2))
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    apply bsumN_ge c r
    intro b hb
    apply h
    intro g hg
    cases Nat.lt_or_ge g r with
    | inl hl => rw [upd_lt b r 0 g hl]; exact hb g hl
    | inr hge =>
      have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) hge
      rw [this, upd_self]

theorem bsumN_le (M : Nat) : ∀ r (F : (Nat → Nat) → Nat), (∀ b, F b ≤ M) → bsumN r F ≤ 3 ^ r * M
  | 0, _, h => by show _ ≤ 1 * M; rw [Nat.one_mul]; exact h _
  | r + 1, F, h => by
    show bsumN r (fun b => F (upd b r 0)) + bsumN r (fun b => F (upd b r 1)) + bsumN r (fun b => F (upd b r 2))
      ≤ 3 ^ r * 3 * M
    have e : 3 ^ r * 3 * M = 3 ^ r * M + 3 ^ r * M + 3 ^ r * M := by generalize 3 ^ r = P; lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add (bsumN_le M r _ (fun b => h _)) (bsumN_le M r _ (fun b => h _)))
      (bsumN_le M r _ (fun b => h _))

theorem bsumN_mul (c : Nat) : ∀ r (F : (Nat → Nat) → Nat), bsumN r (fun b => c * F b) = c * bsumN r F
  | 0, _ => rfl
  | r + 1, F => by
    show bsumN r (fun b => c * F (upd b r 0)) + bsumN r (fun b => c * F (upd b r 1)) + bsumN r (fun b => c * F (upd b r 2))
      = c * (bsumN r (fun b => F (upd b r 0)) + bsumN r (fun b => F (upd b r 1)) + bsumN r (fun b => F (upd b r 2)))
    rw [bsumN_mul c r, bsumN_mul c r, bsumN_mul c r, Nat.left_distrib, Nat.left_distrib]

theorem csum_one : ∀ n, csum n (fun _ => ((1 : Int), (0 : Int))) = (((2 ^ n : Nat) : Int), 0)
  | 0 => rfl
  | n + 1 => by
    show LibAccEisQ.padd (csum n (fun _ => ((1 : Int), (0 : Int)))) (csum n (fun _ => ((1 : Int), (0 : Int))))
      = (((2 ^ n * 2 : Nat) : Int), 0)
    rw [csum_one n, Int.natCast_mul]
    show ((((2 ^ n : Nat) : Int) + ((2 ^ n : Nat) : Int)), (0 : Int) + 0) = ((((2 ^ n : Nat) : Int) * 2), 0)
    generalize ((2 ^ n : Nat) : Int) = X
    rw [show X + X = X * 2 by lib_int, show (0 : Int) + 0 = 0 by lib_int]

theorem n4_const (M : Nat) : n4 (((M : Nat) : Int), 0) = 4 * (M * M) := by
  have e : 2 * ((M : Nat) : Int) - 0 = ((2 * M : Nat) : Int) := by
    rw [Int.natCast_mul]; show 2 * ((M : Nat) : Int) - 0 = 2 * ((M : Nat) : Int); generalize ((M : Nat) : Int) = X; lib_int
  show (2 * ((M : Nat) : Int) - 0).natAbs * (2 * ((M : Nat) : Int) - 0).natAbs + 3 * ((0 : Int).natAbs * (0 : Int).natAbs)
    = 4 * (M * M)
  rw [e]
  show 2 * M * (2 * M) + 3 * (0 * 0) = 4 * (M * M)
  lib_nat

theorem pw2 : ∀ n, 2 ^ n * 2 ^ n = 4 ^ n
  | 0 => rfl
  | n + 1 => by
    show 2 ^ n * 2 * (2 ^ n * 2) = 4 ^ n * 4
    rw [← pw2 n]; generalize 2 ^ n = X; lib_nat

theorem pw4 : ∀ n, 4 ^ n * 4 ^ n = 16 ^ n
  | 0 => rfl
  | n + 1 => by
    show 4 ^ n * 4 * (4 ^ n * 4) = 16 ^ n * 16
    rw [← pw4 n]; generalize 4 ^ n = X; lib_nat

/-- The b = 0 term with a = 1 is 4 * 4^n. -/
theorem S_zero (n r : Nat) (A : Nat → Nat → Nat) (b : Nat → Nat) (hb : ∀ g, g < r → b g = 0) :
    n4 (S n r A (fun _ => 1) b) = 4 * 4 ^ n := by
  have h : S n r A (fun _ => 1) b = csum n (fun _ => ((1 : Int), (0 : Int))) := by
    apply csum_congr; intro w _
    rw [gs_congr r _ (fun _ => 0) (fun g hg => by rw [hb g hg, Nat.zero_mul]), gs_zero]
    rfl
  rw [h, csum_one, n4_const, pw2]

theorem S_T (n r : Nat) (A : Nat → Nat → Nat) (b : Nat → Nat) :
    S n r A (fun x => fI (cnt x)) b = T (fun j => gs r (fun g => b g * A g j)) n := by
  apply csum_congr; intro w _
  show psc (fI (cnt w)) (pw (gs r (fun g => b g * lf (A g) w))) = psc (fI (cnt w)) (pw (lf (fun j => gs r (fun g => b g * A g j)) w))
  rw [comb_lf]

/-- **The second count bit needs many forms mod 3: 16^n <= 2 * 3^r * 15^n.** -/
theorem b2_forms (n r : Nat) (A : Nat → Nat → Nat)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g < r → md 3 (lf (A g) x) = md 3 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    16 ^ n ≤ 2 * 3 ^ r * 15 ^ n := by
  have hs := sum_same n r A H
  rw [bsumI_congr r _ _ (fun b => (n4_cast _).symm), bsumI_congr r (fun b => nI (S n r A (fun _ => 1) b)) _
    (fun b => (n4_cast _).symm), ← cast_bsum, ← cast_bsum] at hs
  have he := cast_eq hs
  have hlow : 4 * 4 ^ n ≤ bsumN r (fun b => n4 (S n r A (fun _ => 1) b)) :=
    bsumN_ge _ r _ (fun b hb => Nat.le_of_eq (S_zero n r A b hb).symm)
  have hhigh : bsumN r (fun b => 4 ^ n * n4 (S n r A (fun x => fI (cnt x)) b)) ≤ 3 ^ r * (8 * 15 ^ n) :=
    bsumN_le _ r _ (fun b => by rw [S_T]; exact T_bound _ n)
  rw [bsumN_mul, he] at hhigh
  have h1 : 4 ^ n * (4 * 4 ^ n) ≤ 3 ^ r * (8 * 15 ^ n) := Nat.le_trans (Nat.mul_le_mul_left _ hlow) hhigh
  have e1 : 4 ^ n * (4 * 4 ^ n) = 4 * 16 ^ n := by rw [← pw4]; generalize 4 ^ n = X; lib_nat
  have e2 : 3 ^ r * (8 * 15 ^ n) = 4 * (2 * 3 ^ r * 15 ^ n) := by
    generalize 3 ^ r = P; generalize 15 ^ n = Q; lib_nat
  rw [e1, e2] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos 3)

theorem pow_add' (a m : Nat) : ∀ k, a ^ (m + k) = a ^ m * a ^ k
  | 0 => (Nat.mul_one _).symm
  | k + 1 => by
    show a ^ (m + k) * a = a ^ m * (a ^ k * a)
    rw [pow_add' a m k]; generalize a ^ m = P; generalize a ^ k = Q; lib_nat

theorem one_pow' : ∀ e, 1 ^ e = 1
  | 0 => rfl
  | e + 1 => by show 1 ^ e * 1 = 1; rw [one_pow' e]

theorem base18 : 3 * 15 ^ 18 + 1 ≤ 16 ^ 18 := by decide

theorem stepGen (X B Y Z : Nat) (hY : 1 ≤ Y) (hYZ : Y ≤ Z) (ih : X + 1 ≤ B) : X * Y + 1 ≤ B * Z := by
  have h1 : X * Y + 1 ≤ (X + 1) * Y := by
    rw [show (X + 1) * Y = X * Y + Y by lib_nat]; exact Nat.add_le_add_left hY _
  exact Nat.le_trans h1 (Nat.mul_le_mul ih hYZ)

theorem regroup (P Q R : Nat) : P * 3 * (Q * R) = P * Q * (3 * R) := by lib_nat

def c18 : Nat := 18

theorem step18 : ∀ k, 3 ^ (k + 1) * 15 ^ (c18 * (k + 1)) + 1 ≤ 16 ^ (c18 * (k + 1))
  | 0 => by
    rw [show c18 * (0 + 1) = 18 from rfl, show 3 ^ (0 + 1) = 3 from rfl]; exact base18
  | k + 1 => by
    have ih := step18 k
    have ek : c18 * (k + 1 + 1) = c18 * (k + 1) + c18 := Nat.mul_succ c18 (k + 1)
    rw [ek, pow_add' 15, pow_add' 16, Nat.pow_succ 3 (k + 1), regroup]
    have hY : 1 ≤ 3 * 15 ^ c18 := by decide
    exact stepGen _ _ _ _ hY (Nat.le_of_succ_le base18) ih

/-- **Linear lower bound on the number of forms: n < 18 (r + 1).** -/
theorem b2_forms_lin (n r : Nat) (A : Nat → Nat → Nat)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g < r → md 3 (lf (A g) x) = md 3 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    n < 18 * (r + 1) := by
  have hb := b2_forms n r A H
  cases Nat.lt_or_ge n (18 * (r + 1)) with
  | inl h => exact h
  | inr hge0 =>
    have hge : c18 * (r + 1) ≤ n := hge0
    obtain ⟨e, he⟩ := Nat.le.dest hge
    rw [← he, pow_add' 15, pow_add' 16] at hb
    have hs := step18 r
    have h2 : 2 * 3 ^ r ≤ 3 ^ (r + 1) := by
      show 2 * 3 ^ r ≤ 3 ^ r * 3
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ 2)
    have hp : 1 ≤ 15 ^ e := by rw [← one_pow' e]; exact Nat.pow_le_pow_left (Nat.le_of_lt (by decide)) e
    have hq : 15 ^ e ≤ 16 ^ e := Nat.pow_le_pow_left (Nat.le_succ 15) e
    have h3 : 2 * 3 ^ r * (15 ^ (c18 * (r + 1)) * 15 ^ e) ≤ 3 ^ (r + 1) * 15 ^ (c18 * (r + 1)) * 15 ^ e := by
      rw [show 2 * 3 ^ r * (15 ^ (c18 * (r + 1)) * 15 ^ e) = 2 * 3 ^ r * 15 ^ (c18 * (r + 1)) * 15 ^ e by
        generalize 2 * 3 ^ r = P; generalize 15 ^ (c18 * (r + 1)) = Q; generalize 15 ^ e = R; lib_nat]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    generalize 3 ^ (r + 1) * 15 ^ (c18 * (r + 1)) = X at hs h3
    generalize 16 ^ (c18 * (r + 1)) = B at hs hb
    have h4 : X * 15 ^ e + 15 ^ e ≤ B * 16 ^ e := by
      rw [show X * 15 ^ e + 15 ^ e = (X + 1) * 15 ^ e by lib_nat]; exact Nat.mul_le_mul hs hq
    have h5 : B * 16 ^ e + 1 ≤ B * 16 ^ e :=
      Nat.le_trans (Nat.add_le_add (Nat.le_trans hb h3) hp) h4
    exact absurd h5 (Nat.not_succ_le_self _)

end LibAccB2Forms

#print axioms LibAccB2Forms.gs_add
#print axioms LibAccB2Forms.gs_mul
#print axioms LibAccB2Forms.gs_zero
#print axioms LibAccB2Forms.comb_lf
#print axioms LibAccB2Forms.comb2
#print axioms LibAccB2Forms.S
#print axioms LibAccB2Forms.tt
#print axioms LibAccB2Forms.isum_congr
#print axioms LibAccB2Forms.sum_form
#print axioms LibAccB2Forms.e3_cases
#print axioms LibAccB2Forms.ind01
#print axioms LibAccB2Forms.md3_small
#print axioms LibAccB2Forms.md3_eq
#print axioms LibAccB2Forms.fI_sq
#print axioms LibAccB2Forms.bit1
#print axioms LibAccB2Forms.fI_bit
#print axioms LibAccB2Forms.sum_same
#print axioms LibAccB2Forms.bsumN
#print axioms LibAccB2Forms.cast_bsum
#print axioms LibAccB2Forms.bsumN_ge
#print axioms LibAccB2Forms.bsumN_le
#print axioms LibAccB2Forms.bsumN_mul
#print axioms LibAccB2Forms.csum_one
#print axioms LibAccB2Forms.n4_const
#print axioms LibAccB2Forms.pw2
#print axioms LibAccB2Forms.pw4
#print axioms LibAccB2Forms.S_zero
#print axioms LibAccB2Forms.S_T
#print axioms LibAccB2Forms.b2_forms
#print axioms LibAccB2Forms.pow_add'
#print axioms LibAccB2Forms.one_pow'
#print axioms LibAccB2Forms.base18
#print axioms LibAccB2Forms.stepGen
#print axioms LibAccB2Forms.regroup
#print axioms LibAccB2Forms.c18
#print axioms LibAccB2Forms.step18
#print axioms LibAccB2Forms.b2_forms_lin
