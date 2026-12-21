/-
  lib/acc/AccLineDeg.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification (II) step (β-2): degree along
  lines. Ord k g := difN k g ≡ 0 ("g has degree < k"). Ord is monotone, closed under sums and scalar multiples, and
  multiplicative: Ord (a+1) f → Ord (b+1) g → Ord (a+b+1) (f·g) (finite-difference Leibniz rule). A line λ ↦ z + λ·v
  has Ord 2 in each coordinate, so a polynomial P in m variables of total degree ≤ d restricted to a line has
  Ord (d+1), and P(z) is the fixed integer combination of P(z + j·v), j = 1..d+1, of AccFinDiff.interp (line_interp).
    Ord, ord_mono, ord_add, ord_smul, ord_mul, ord_lin, monE, ord_mon, polyE, ord_poly, line_interp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFinDiff

namespace LibAccLineDeg
open LibAccFinDiff

def Ord (k : Nat) (g : Nat → Int) : Prop := ∀ n, difN k g n = 0

theorem ord_congr (k : Nat) (f g : Nat → Int) (h : ∀ n, f n = g n) (hf : Ord k f) : Ord k g :=
  fun n => (difN_congr k g f (fun m => (h m).symm) n).trans (hf n)

theorem difN_succ' : ∀ (k : Nat) (f : Nat → Int) (n : Nat), difN (k + 1) f n = difN k f (n + 1) - difN k f n
  | 0, _, _ => rfl
  | k + 1, f, n => by
    show difN (k + 1) (dif f) n = difN (k + 1) f (n + 1) - difN (k + 1) f n
    rw [difN_succ' k (dif f) n]
    rfl

theorem ord_mono (k : Nat) (f : Nat → Int) (h : Ord k f) : Ord (k + 1) f := fun n => by
  rw [difN_succ', h (n + 1), h n]; rfl

theorem ord_mono' (k : Nat) (f : Nat → Int) (h : Ord k f) : ∀ j, Ord (k + j) f
  | 0 => h
  | j + 1 => ord_mono (k + j) f (ord_mono' k f h j)

theorem ord_add (k : Nat) (f g : Nat → Int) (hf : Ord k f) (hg : Ord k g) : Ord k (fun m => f m + g m) := fun n => by
  rw [difN_add, hf n, hg n]; rfl

theorem ord_smul (k : Nat) (c : Int) (f : Nat → Int) (hf : Ord k f) : Ord k (fun m => c * f m) := fun n => by
  rw [difN_smul, hf n]; lib_int

theorem ord_shift (k : Nat) (f : Nat → Int) (hf : Ord k f) : Ord k (fun m => f (m + 1)) := fun n => by
  rw [difN_shift]; exact hf (n + 1)

theorem ord_dif (k : Nat) (f : Nat → Int) (hf : Ord (k + 1) f) : Ord k (dif f) := fun n => hf n

theorem ord_zero_eq (f : Nat → Int) (hf : Ord 0 f) : ∀ n, f n = 0 := hf

theorem ord_of_dif (k : Nat) (f : Nat → Int) (h : Ord k (dif f)) : Ord (k + 1) f := fun n => h n

/-- **Leibniz rule for difference orders.** -/
theorem ord_mul : ∀ (s a b : Nat), a + b = s → ∀ (f g : Nat → Int), Ord (a + 1) f → Ord (b + 1) g →
    Ord (a + b + 1) (fun m => f m * g m)
  | 0, 0, 0, _, f, g, hf, hg => by
    refine ord_of_dif 0 _ (fun n => ?_)
    show f (n + 1) * g (n + 1) - f n * g n = 0
    have a1 : dif f n = 0 := hf n
    have a2 : dif g n = 0 := hg n
    have e1 : f (n + 1) = f n := by
      have : f (n + 1) - f n = 0 := a1
      generalize f (n + 1) = u at this ⊢; generalize f n = w at this ⊢
      have e : u = (u - w) + w := by lib_int
      rw [e, this]; lib_int
    have e2 : g (n + 1) = g n := by
      have : g (n + 1) - g n = 0 := a2
      generalize g (n + 1) = u at this ⊢; generalize g n = w at this ⊢
      have e : u = (u - w) + w := by lib_int
      rw [e, this]; lib_int
    rw [e1, e2]; lib_int
  | 0, 0, _ + 1, h, _, _, _, _ => absurd h (fun e => Nat.noConfusion e)
  | 0, _ + 1, _, h, _, _, _, _ => absurd h (fun e => Nat.noConfusion (show _ = 0 from (Nat.succ_add _ _).symm.trans h))
  | s + 1, a, b, hs, f, g, hf, hg => by
    refine ord_of_dif (a + b) _ (ord_congr (a + b) (fun m => f (m + 1) * dif g m + dif f m * g m) _ (fun m => by
      show f (m + 1) * (g (m + 1) - g m) + (f (m + 1) - f m) * g m = f (m + 1) * g (m + 1) - f m * g m
      generalize f (m + 1) = u; generalize g (m + 1) = v; generalize f m = w; generalize g m = x; lib_int) ?_)
    refine ord_add (a + b) _ _ ?_ ?_
    · match b with
      | 0 =>
        have hz : ∀ m, dif g m = 0 := hg
        exact fun n => (difN_congr (a + 0) (fun m => f (m + 1) * dif g m) (fun _ => 0) (fun m => by rw [hz m]; lib_int) n).trans
          (difN_zero _ n)
      | b' + 1 =>
        have e : a + (b' + 1) = a + b' + 1 := rfl
        rw [e]
        exact ord_mul s a b' (Nat.succ.inj (hs.symm ▸ (show a + (b' + 1) = a + b' + 1 from rfl)).symm ▸ by
            have : a + b' + 1 = s + 1 := hs
            exact Nat.succ.inj this) (fun m => f (m + 1)) (dif g) (ord_shift (a + 1) f hf) (ord_dif (b' + 1) g hg)
    · match a with
      | 0 =>
        have hz : ∀ m, dif f m = 0 := hf
        exact fun n => (difN_congr (0 + b) (fun m => dif f m * g m) (fun _ => 0) (fun m => by rw [hz m]; lib_int) n).trans
          (difN_zero _ n)
      | a' + 1 =>
        have e : a' + 1 + b = a' + b + 1 := by lib_nat
        rw [e]
        exact ord_mul s a' b (by
            have : a' + 1 + b = s + 1 := hs
            rw [e] at this
            exact Nat.succ.inj this) (dif f) g (ord_dif (a' + 1) f hf) hg

theorem ord_lin (z v : Int) : Ord 2 (fun m => z + Int.ofNat m * v) :=
  ord_congr 2 (evP [z, v]) _ (fun m => by
    show z + Int.ofNat m * (v + Int.ofNat m * 0) = z + Int.ofNat m * v
    generalize Int.ofNat m = x; lib_int) (poly_dif [z, v] 2 (Nat.le_refl 2))

/-- A monomial: product over its factor list of the coordinates (each factor an index into the point). -/
def monE (z v : Nat → Int) : List Nat → Nat → Int
  | [], _ => 1
  | i :: is, m => (z i + Int.ofNat m * v i) * monE z v is m

theorem ord_mon (z v : Nat → Int) : ∀ is : List Nat, Ord (is.length + 1) (monE z v is)
  | [] => ord_congr 1 (fun _ => (1 : Int)) _ (fun _ => rfl) (fun n => difN_const 0 1 n)
  | i :: is => by
    have h := ord_mul (1 + is.length) 1 is.length rfl (fun m => z i + Int.ofNat m * v i) (monE z v is) (ord_lin (z i) (v i))
      (ord_mon z v is)
    exact ord_congr _ _ _ (fun _ => rfl) (by
      have e : 1 + is.length + 1 = is.length + 1 + 1 := by lib_nat
      rw [e] at h; exact h)

/-- A polynomial: list of (coefficient, factor list). -/
def polyE (z v : Nat → Int) : List (Int × List Nat) → Nat → Int
  | [], _ => 0
  | t :: ts, m => t.1 * monE z v t.2 m + polyE z v ts m

def DegLe (d : Nat) : List (Int × List Nat) → Prop
  | [] => True
  | t :: ts => t.2.length ≤ d ∧ DegLe d ts

theorem ord_poly (z v : Nat → Int) (d : Nat) : ∀ ts, DegLe d ts → Ord (d + 1) (polyE z v ts)
  | [], _ => ord_congr (d + 1) (fun _ => (0 : Int)) _ (fun _ => rfl) (fun n => difN_zero _ n)
  | t :: ts, ⟨h1, h2⟩ => by
    refine ord_add (d + 1) (fun m => t.1 * monE z v t.2 m) (polyE z v ts) ?_ (ord_poly z v d ts h2)
    refine ord_smul (d + 1) t.1 _ ?_
    match Nat.le.dest h1 with
    | ⟨j, hj⟩ =>
      have := ord_mono' (t.2.length + 1) _ (ord_mon z v t.2) j
      have e : t.2.length + 1 + j = d + 1 := by rw [← hj]; lib_nat
      rw [e] at this; exact this

/-- **Local interpolation along a line.** -/
theorem line_interp (z v : Nat → Int) (d : Nat) (ts : List (Int × List Nat)) (hd : DegLe d ts) :
    polyE z v ts 0 = (0 - sgnK (d + 1)) * sumC (tailC (co (d + 1))) (polyE z v ts) 1 :=
  interp d (polyE z v ts) (ord_poly z v d ts hd 0)

end LibAccLineDeg

#print axioms LibAccLineDeg.ord_congr
#print axioms LibAccLineDeg.difN_succ'
#print axioms LibAccLineDeg.ord_mono
#print axioms LibAccLineDeg.ord_mono'
#print axioms LibAccLineDeg.ord_add
#print axioms LibAccLineDeg.ord_smul
#print axioms LibAccLineDeg.ord_shift
#print axioms LibAccLineDeg.ord_dif
#print axioms LibAccLineDeg.ord_zero_eq
#print axioms LibAccLineDeg.ord_of_dif
#print axioms LibAccLineDeg.ord_mul
#print axioms LibAccLineDeg.ord_lin
#print axioms LibAccLineDeg.ord_mon
#print axioms LibAccLineDeg.ord_poly
#print axioms LibAccLineDeg.line_interp
