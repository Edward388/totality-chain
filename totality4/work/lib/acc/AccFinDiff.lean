/-
  lib/acc/AccFinDiff.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification (II) step (β-1): finite
  differences and interpolation without division. dif g n = g (n+1) - g n, difN k = k-fold difference. A polynomial
  (Horner list cs) is killed by difN |cs| (poly_dif); difN k g n is an explicit integer combination of g n, …, g (n+k)
  with coefficient list co k whose first entry is ±1 (dif_co, co_head). Hence for every g killed by difN (d+1),
  g 0 = -s·Σ_{j≥1} c_j g j with fixed integers (interp) — the interpolation step of the local decoder of Reed–Muller
  codes along lines (fixed integer linear combination, i.e. MOD_p gates after reduction mod p).
    dif, difN, difN_congr, difN_zero, difN_add, difN_smul, difN_shift, difN_const, difN_mulx, evP, poly_dif,
    sumC, negL, zipSub, sumC_neg, sumC_zip, co, dif_co, sgnK, co_head, interp, interp_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccProdTail
import lib.IntRing

namespace LibAccFinDiff

def dif (g : Nat → Int) (n : Nat) : Int := g (n + 1) - g n

def difN : Nat → (Nat → Int) → Nat → Int
  | 0, g => g
  | k + 1, g => difN k (dif g)

theorem difN_congr : ∀ (k : Nat) (f g : Nat → Int), (∀ n, f n = g n) → ∀ n, difN k f n = difN k g n
  | 0, _, _, h, n => h n
  | k + 1, f, g, h, n => difN_congr k (dif f) (dif g) (fun m => by
      show f (m + 1) - f m = g (m + 1) - g m
      rw [h (m + 1), h m]) n

theorem difN_zero : ∀ (k n : Nat), difN k (fun _ => (0 : Int)) n = 0
  | 0, _ => rfl
  | k + 1, n => (difN_congr k (dif (fun _ => (0 : Int))) (fun _ => 0) (fun m => by
      show (0 : Int) - 0 = 0; lib_int) n).trans (difN_zero k n)

theorem difN_add : ∀ (k : Nat) (f g : Nat → Int) (n : Nat), difN k (fun m => f m + g m) n = difN k f n + difN k g n
  | 0, _, _, _ => rfl
  | k + 1, f, g, n => by
    show difN k (dif (fun m => f m + g m)) n = difN k (dif f) n + difN k (dif g) n
    rw [difN_congr k (dif (fun m => f m + g m)) (fun m => dif f m + dif g m) (fun m => by
      show f (m + 1) + g (m + 1) - (f m + g m) = (f (m + 1) - f m) + (g (m + 1) - g m)
      generalize f (m + 1) = a; generalize g (m + 1) = b; generalize f m = c; generalize g m = e; lib_int) n]
    exact difN_add k (dif f) (dif g) n

theorem difN_smul : ∀ (k : Nat) (c : Int) (f : Nat → Int) (n : Nat), difN k (fun m => c * f m) n = c * difN k f n
  | 0, _, _, _ => rfl
  | k + 1, c, f, n => by
    show difN k (dif (fun m => c * f m)) n = c * difN k (dif f) n
    rw [difN_congr k (dif (fun m => c * f m)) (fun m => c * dif f m) (fun m => by
      show c * f (m + 1) - c * f m = c * (f (m + 1) - f m)
      generalize f (m + 1) = a; generalize f m = b; lib_int) n]
    exact difN_smul k c (dif f) n

theorem difN_shift : ∀ (k : Nat) (f : Nat → Int) (n : Nat), difN k (fun m => f (m + 1)) n = difN k f (n + 1)
  | 0, _, _ => rfl
  | k + 1, f, n => by
    show difN k (dif (fun m => f (m + 1))) n = difN k (dif f) (n + 1)
    exact (difN_congr k (dif (fun m => f (m + 1))) (fun m => dif f (m + 1)) (fun _ => rfl) n).trans
      (difN_shift k (dif f) n)

theorem difN_const (k : Nat) (c : Int) (n : Nat) : difN (k + 1) (fun _ => c) n = 0 :=
  (difN_congr k (dif (fun _ => c)) (fun _ => 0) (fun m => by show c - c = 0; lib_int) n).trans (difN_zero k n)

/-- Multiplying by the variable raises the order of vanishing differences by one. -/
theorem difN_mulx : ∀ (k : Nat) (h : Nat → Int), (∀ n, difN k h n = 0) →
    ∀ n, difN (k + 1) (fun x => Int.ofNat x * h x) n = 0
  | 0, h, hh, n => by
    show Int.ofNat (n + 1) * h (n + 1) - Int.ofNat n * h n = 0
    have a1 : h (n + 1) = 0 := hh (n + 1)
    have a2 : h n = 0 := hh n
    rw [a1, a2]
    generalize Int.ofNat (n + 1) = a; generalize Int.ofNat n = b; lib_int
  | k + 1, h, hh, n => by
    show difN (k + 1) (dif (fun x => Int.ofNat x * h x)) n = 0
    rw [difN_congr (k + 1) (dif (fun x => Int.ofNat x * h x)) (fun m => Int.ofNat m * dif h m + h (m + 1)) (fun m => by
      show Int.ofNat (m + 1) * h (m + 1) - Int.ofNat m * h m = Int.ofNat m * (h (m + 1) - h m) + h (m + 1)
      have e : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      rw [e]
      generalize Int.ofNat m = a; generalize h (m + 1) = b; generalize h m = c; lib_int) n]
    rw [difN_add]
    have h1 := difN_mulx k (dif h) (fun m => hh m) n
    have h2 : difN (k + 1) (fun m => h (m + 1)) n = 0 := (difN_shift (k + 1) h n).trans (hh (n + 1))
    rw [h1, h2]; rfl

def evP : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, x => c + Int.ofNat x * evP cs x

/-- **A polynomial with |cs| coefficients is killed by |cs| differences.** -/
theorem poly_dif : ∀ (cs : List Int) (d : Nat), cs.length ≤ d → ∀ n, difN d (evP cs) n = 0
  | [], d, _, n => (difN_congr d (evP []) (fun _ => 0) (fun _ => rfl) n).trans (difN_zero d n)
  | c :: cs, d, hd, n => by
    match d, hd with
    | 0, hd => exact absurd hd (Nat.not_succ_le_zero _)
    | d' + 1, hd =>
      have hcs : cs.length ≤ d' := Nat.le_of_succ_le_succ hd
      rw [difN_congr (d' + 1) (evP (c :: cs)) (fun m => (fun _ => c) m + (fun x => Int.ofNat x * evP cs x) m) (fun _ => rfl) n,
        difN_add, difN_const, difN_mulx d' (evP cs) (poly_dif cs d' hcs) n]
      rfl

def sumC : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: cs, g, n => c * g n + sumC cs g (n + 1)

def negL : List Int → List Int
  | [] => []
  | b :: bs => (0 - b) :: negL bs

def zipSub : List Int → List Int → List Int
  | [], bs => negL bs
  | a :: as, bs => match bs with
    | [] => a :: as
    | b :: bs' => (a - b) :: zipSub as bs'

theorem sumC_neg : ∀ (bs : List Int) (g : Nat → Int) (n : Nat), sumC (negL bs) g n = 0 - sumC bs g n
  | [], _, _ => by show (0 : Int) = 0 - 0; lib_int
  | b :: bs, g, n => by
    show (0 - b) * g n + sumC (negL bs) g (n + 1) = 0 - (b * g n + sumC bs g (n + 1))
    rw [sumC_neg bs g (n + 1)]
    generalize sumC bs g (n + 1) = s; generalize g n = x; lib_int

theorem sumC_zip : ∀ (as bs : List Int) (g : Nat → Int) (n : Nat), sumC (zipSub as bs) g n = sumC as g n - sumC bs g n
  | [], bs, g, n => by
    show sumC (negL bs) g n = (0 : Int) - sumC bs g n
    exact sumC_neg bs g n
  | a :: as, [], g, n => by
    show sumC (a :: as) g n = sumC (a :: as) g n - 0
    generalize sumC (a :: as) g n = s; lib_int
  | a :: as, b :: bs, g, n => by
    show (a - b) * g n + sumC (zipSub as bs) g (n + 1) = (a * g n + sumC as g (n + 1)) - (b * g n + sumC bs g (n + 1))
    rw [sumC_zip as bs g (n + 1)]
    generalize sumC as g (n + 1) = s; generalize sumC bs g (n + 1) = t; generalize g n = x; lib_int

def co : Nat → List Int
  | 0 => [1]
  | k + 1 => zipSub (0 :: co k) (co k)

theorem dif_co : ∀ (k : Nat) (g : Nat → Int) (n : Nat), difN k g n = sumC (co k) g n
  | 0, g, n => by show g n = 1 * g n + 0; generalize g n = x; lib_int
  | k + 1, g, n => by
    show difN k (dif g) n = sumC (zipSub (0 :: co k) (co k)) g n
    rw [dif_co k (dif g) n, sumC_zip]
    show sumC (co k) (dif g) n = (0 * g n + sumC (co k) g (n + 1)) - sumC (co k) g n
    have lin : ∀ (cs : List Int) (m : Nat), sumC cs (dif g) m = sumC cs g (m + 1) - sumC cs g m := by
      intro cs
      induction cs with
      | nil => intro m; show (0 : Int) = 0 - 0; lib_int
      | cons c cs ih =>
        intro m
        show c * (g (m + 1) - g m) + sumC cs (dif g) (m + 1) = (c * g (m + 1) + sumC cs g (m + 1 + 1)) - (c * g m + sumC cs g (m + 1))
        rw [ih (m + 1)]
        generalize g (m + 1) = a; generalize g m = b; generalize sumC cs g (m + 1 + 1) = s; generalize sumC cs g (m + 1) = t; lib_int
    rw [lin]
    generalize sumC (co k) g (n + 1) = s; generalize sumC (co k) g n = t; generalize g n = x; lib_int

def sgnK : Nat → Int
  | 0 => 1
  | k + 1 => 0 - sgnK k

def tailC : List Int → List Int
  | [] => []
  | _ :: cs => cs

theorem co_head : ∀ k : Nat, co k = sgnK k :: tailC (co k)
  | 0 => rfl
  | k + 1 => by
    have ih := co_head k
    show zipSub (0 :: co k) (co k) = (0 - sgnK k) :: tailC (zipSub (0 :: co k) (co k))
    rw [ih]
    rfl

theorem sgn_sq : ∀ k : Nat, sgnK k * sgnK k = 1
  | 0 => rfl
  | k + 1 => by
    show (0 - sgnK k) * (0 - sgnK k) = 1
    have ih := sgn_sq k
    generalize sgnK k = s at ih ⊢
    have e : (0 - s) * (0 - s) = s * s := by lib_int
    rw [e, ih]

/-- **Interpolation: g 0 is a fixed integer combination of g 1, …, g (d+1).** -/
theorem interp (d : Nat) (g : Nat → Int) (hg : difN (d + 1) g 0 = 0) :
    g 0 = (0 - sgnK (d + 1)) * sumC (tailC (co (d + 1))) g 1 := by
  rw [dif_co, co_head] at hg
  have hg' : sgnK (d + 1) * g 0 + sumC (tailC (co (d + 1))) g 1 = 0 := hg
  have hs := sgn_sq (d + 1)
  generalize sgnK (d + 1) = s at hg' hs ⊢
  generalize sumC (tailC (co (d + 1))) g 1 = t at hg' ⊢
  generalize g 0 = x at hg' ⊢
  have e1 : x = s * s * x := by rw [hs]; lib_int
  have e2 : s * s * x = s * (s * x + t) - s * t := by lib_int
  rw [e1, e2, hg']
  lib_int

theorem interp_poly (cs : List Int) (d : Nat) (hd : cs.length ≤ d + 1) :
    evP cs 0 = (0 - sgnK (d + 1)) * sumC (tailC (co (d + 1))) (evP cs) 1 :=
  interp d (evP cs) (poly_dif cs (d + 1) hd 0)

end LibAccFinDiff

#print axioms LibAccFinDiff.difN_congr
#print axioms LibAccFinDiff.difN_zero
#print axioms LibAccFinDiff.difN_add
#print axioms LibAccFinDiff.difN_smul
#print axioms LibAccFinDiff.difN_shift
#print axioms LibAccFinDiff.difN_const
#print axioms LibAccFinDiff.difN_mulx
#print axioms LibAccFinDiff.poly_dif
#print axioms LibAccFinDiff.sumC_neg
#print axioms LibAccFinDiff.sumC_zip
#print axioms LibAccFinDiff.dif_co
#print axioms LibAccFinDiff.co_head
#print axioms LibAccFinDiff.sgn_sq
#print axioms LibAccFinDiff.interp
#print axioms LibAccFinDiff.interp_poly
