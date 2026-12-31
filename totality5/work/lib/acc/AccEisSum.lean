/-
  lib/acc/AccEisSum.lean — T46 shared library, P vs NP cell 5' (round 638, ladder Y10c). Sums over the Boolean cube
  (inputs as List Bool, newest coordinate first) with values in the Eisenstein integers Z[w] (pairs, AccEisQ), powers
  pw k = w^k (pw_add, pw_per), the bilinear form bil p q = 2 Re (p conj q) with nI p = 2 bil p p (nI_bil) and
  bil (w^i) (w^j) = cI (i + 2 j) where cI k = 2 if 3 | k and -1 otherwise (bil_pw), and the quadratic expansion
  bil (sum_x F x) (sum_y G y) = sum_x sum_y bil (F x) (G y) (bil_csum2). These turn |sum_x a_x w^(l x)|^2 into a
  double sum of a_x a_y cI (l x + 2 l y), the form used by the character-sum bound (ladder Y10, PNP_MAG 636).
    pmul, pconj, psc, lam, bil, pw, cI, pmul_comm, pmul_assoc, pmul_one, pw_add, pw_three, pw_per, cI_per,
    lam_pw, pconj_mul, pconj_pw, bil_lam, bil_pw, nI_bil, csum, isum, isum_congr, bil_add_l, bil_add_r, bil_csum_l,
    bil_csum_r, bil_csum2, bil_psc, nI_csum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEisQ
namespace LibAccEisSum
set_option autoImplicit false
open LibAccEisQ (mulw nI padd)
open LibMod (md)

def pmul (p q : Int × Int) : Int × Int := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
def pconj (p : Int × Int) : Int × Int := (p.1 - p.2, -p.2)
def psc (a : Int) (p : Int × Int) : Int × Int := (a * p.1, a * p.2)
def lam (p : Int × Int) : Int := 2 * p.1 - p.2
def bil (p q : Int × Int) : Int := 2 * (p.1 * q.1) - p.1 * q.2 - p.2 * q.1 + 2 * (p.2 * q.2)

def pw : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => pmul (0, 1) (pw k)

def cI (k : Nat) : Int :=
  match md 3 k with
  | 0 => 2
  | _ + 1 => -1

theorem pmul_comm (p q : Int × Int) : pmul p q = pmul q p := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold pmul; dsimp only
  show (a * c - b * d, a * d + b * c - b * d) = (c * a - d * b, c * b + d * a - d * b)
  rw [show a * c - b * d = c * a - d * b by lib_int, show a * d + b * c - b * d = c * b + d * a - d * b by lib_int]

theorem pmul_assoc (p q s : Int × Int) : pmul (pmul p q) s = pmul p (pmul q s) := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q; obtain ⟨e, f⟩ := s
  unfold pmul; dsimp only
  rw [show (a * c - b * d) * e - (a * d + b * c - b * d) * f = a * (c * e - d * f) - b * (c * f + d * e - d * f) by lib_int,
    show (a * c - b * d) * f + (a * d + b * c - b * d) * e - (a * d + b * c - b * d) * f
      = a * (c * f + d * e - d * f) + b * (c * e - d * f) - b * (c * f + d * e - d * f) by lib_int]

theorem pmul_one (p : Int × Int) : pmul (1, 0) p = p := by
  obtain ⟨a, b⟩ := p
  unfold pmul; dsimp only
  rw [show (1 : Int) * a - 0 * b = a by lib_int, show (1 : Int) * b + 0 * a - 0 * b = b by lib_int]

theorem pw_add (i : Nat) : ∀ j, pw (i + j) = pmul (pw i) (pw j)
  | 0 => by
    show pw i = pmul (pw i) (1, 0)
    rw [pmul_comm, pmul_one]
  | j + 1 => by
    show pmul (0, 1) (pw (i + j)) = pmul (pw i) (pmul (0, 1) (pw j))
    rw [pw_add i j, ← pmul_assoc, pmul_comm (0, 1) (pw i), pmul_assoc]

theorem pw_three : pw 3 = (1, 0) := rfl

theorem pw_per (k : Nat) : pw (k + 3) = pw k := by
  rw [pw_add k 3, pw_three, pmul_comm, pmul_one]

theorem cI_per (k : Nat) : cI (k + 3) = cI k := by
  unfold cI
  rw [show k + 3 = k + 3 * 1 by rfl, LibMod.md_add_mul (Nat.succ_pos 2) k 1]

theorem lam_pw : ∀ k, lam (pw k) = cI k
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => by rw [pw_per, cI_per]; exact lam_pw k

theorem pconj_mul (p q : Int × Int) : pconj (pmul p q) = pmul (pconj p) (pconj q) := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold pconj pmul; dsimp only
  rw [show a * c - b * d - (a * d + b * c - b * d) = (a - b) * (c - d) - -b * -d by lib_int,
    show -(a * d + b * c - b * d) = (a - b) * -d + -b * (c - d) - -b * -d by lib_int]

theorem pconj_pw : ∀ j, pconj (pw j) = pw (2 * j)
  | 0 => rfl
  | j + 1 => by
    show pconj (pmul (0, 1) (pw j)) = pw (2 * j + 2)
    rw [pconj_mul, pconj_pw j, pw_add (2 * j) 2, pmul_comm]
    rfl

theorem bil_lam (p q : Int × Int) : bil p q = lam (pmul p (pconj q)) := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold bil lam pmul pconj; dsimp only; lib_int

/-- **bil (w^i) (w^j) = cI (i + 2 j).** -/
theorem bil_pw (i j : Nat) : bil (pw i) (pw j) = cI (i + 2 * j) := by
  rw [bil_lam, pconj_pw, ← pw_add, lam_pw]

theorem nI_bil (p : Int × Int) : nI p = 2 * bil p p := by
  obtain ⟨a, b⟩ := p
  unfold nI bil; dsimp only; lib_int

/-! Cube sums (newest coordinate first). -/

def csum : Nat → (List Bool → Int × Int) → Int × Int
  | 0, F => F []
  | n + 1, F => padd (csum n (fun w => F (false :: w))) (csum n (fun w => F (true :: w)))

def isum : Nat → (List Bool → Int) → Int
  | 0, F => F []
  | n + 1, F => isum n (fun w => F (false :: w)) + isum n (fun w => F (true :: w))

theorem isum_congr : ∀ n (F G : List Bool → Int), (∀ w, F w = G w) → isum n F = isum n G
  | 0, _, _, h => h []
  | n + 1, F, G, h => by
    show isum n (fun w => F (false :: w)) + isum n (fun w => F (true :: w))
      = isum n (fun w => G (false :: w)) + isum n (fun w => G (true :: w))
    rw [isum_congr n _ _ (fun w => h (false :: w)), isum_congr n _ _ (fun w => h (true :: w))]

theorem bil_add_l (p q s : Int × Int) : bil (padd p q) s = bil p s + bil q s := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q; obtain ⟨e, f⟩ := s
  unfold bil padd; dsimp only; lib_int

theorem bil_add_r (p q s : Int × Int) : bil s (padd p q) = bil s p + bil s q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q; obtain ⟨e, f⟩ := s
  unfold bil padd; dsimp only; lib_int

theorem bil_csum_l (s : Int × Int) : ∀ n (F : List Bool → Int × Int), bil (csum n F) s = isum n (fun x => bil (F x) s)
  | 0, _ => rfl
  | n + 1, F => by
    show bil (padd (csum n (fun w => F (false :: w))) (csum n (fun w => F (true :: w)))) s
      = isum n (fun w => bil (F (false :: w)) s) + isum n (fun w => bil (F (true :: w)) s)
    rw [bil_add_l, bil_csum_l s n, bil_csum_l s n]

theorem bil_csum_r (s : Int × Int) : ∀ n (F : List Bool → Int × Int), bil s (csum n F) = isum n (fun x => bil s (F x))
  | 0, _ => rfl
  | n + 1, F => by
    show bil s (padd (csum n (fun w => F (false :: w))) (csum n (fun w => F (true :: w))))
      = isum n (fun w => bil s (F (false :: w))) + isum n (fun w => bil s (F (true :: w)))
    rw [bil_add_r, bil_csum_r s n, bil_csum_r s n]

/-- **Quadratic expansion over the cube.** -/
theorem bil_csum2 (n : Nat) (F G : List Bool → Int × Int) :
    bil (csum n F) (csum n G) = isum n (fun x => isum n (fun y => bil (F x) (G y))) := by
  rw [bil_csum_l]
  exact isum_congr n _ _ (fun x => bil_csum_r (F x) n G)

theorem bil_psc (a b : Int) (p q : Int × Int) : bil (psc a p) (psc b q) = a * b * bil p q := by
  obtain ⟨c, d⟩ := p; obtain ⟨e, f⟩ := q
  unfold bil psc; dsimp only; lib_int

/-- **|sum_x a_x w^(l x)|^2 as a double sum.** -/
theorem nI_csum (n : Nat) (a : List Bool → Int) (l : List Bool → Nat) :
    nI (csum n (fun x => psc (a x) (pw (l x))))
      = 2 * isum n (fun x => isum n (fun y => a x * a y * cI (l x + 2 * l y))) := by
  rw [nI_bil, bil_csum2]
  apply congrArg (2 * ·)
  apply isum_congr; intro x
  apply isum_congr; intro y
  rw [bil_psc, bil_pw]

end LibAccEisSum

#print axioms LibAccEisSum.pmul
#print axioms LibAccEisSum.pconj
#print axioms LibAccEisSum.psc
#print axioms LibAccEisSum.lam
#print axioms LibAccEisSum.bil
#print axioms LibAccEisSum.pw
#print axioms LibAccEisSum.cI
#print axioms LibAccEisSum.pmul_comm
#print axioms LibAccEisSum.pmul_assoc
#print axioms LibAccEisSum.pmul_one
#print axioms LibAccEisSum.pw_add
#print axioms LibAccEisSum.pw_three
#print axioms LibAccEisSum.pw_per
#print axioms LibAccEisSum.cI_per
#print axioms LibAccEisSum.lam_pw
#print axioms LibAccEisSum.pconj_mul
#print axioms LibAccEisSum.pconj_pw
#print axioms LibAccEisSum.bil_lam
#print axioms LibAccEisSum.bil_pw
#print axioms LibAccEisSum.nI_bil
#print axioms LibAccEisSum.csum
#print axioms LibAccEisSum.isum
#print axioms LibAccEisSum.isum_congr
#print axioms LibAccEisSum.bil_add_l
#print axioms LibAccEisSum.bil_add_r
#print axioms LibAccEisSum.bil_csum_l
#print axioms LibAccEisSum.bil_csum_r
#print axioms LibAccEisSum.bil_csum2
#print axioms LibAccEisSum.bil_psc
#print axioms LibAccEisSum.nI_csum
