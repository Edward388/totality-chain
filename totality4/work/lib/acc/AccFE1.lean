/-
  lib/acc/AccFE1.lean — T46 shared library, P vs NP cell 5' (round 878, ladder FE toward a linear gate bound for the
  second count bit with any MOD_6 weights). **Sums over Z_6^r are shift invariant.** Vectors of Z_6^r are lists of
  length r; sumV r f sums f over all lists of r digits below 6 (digit by digit, s6 = sum of six values). shL w v adds w
  to v digit by digit mod 6. s6_shift: a sum of six values is unchanged by u -> (u + a) mod 6; sumV_shift: sumV r is
  unchanged by v -> shL w v. Used for the inner-product identities of the one-input step (rounds 876-877).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW65Zs
namespace LibAccFE1
set_option autoImplicit false
open LibMod (md)

/-- Sum of six values. -/
def s6 (g : Nat → Int) : Int := g 0 + g 1 + g 2 + g 3 + g 4 + g 5

/-- Sum over all digit lists of length r with digits below 6. -/
def sumV : Nat → (List Nat → Int) → Int
  | 0, f => f []
  | r + 1, f => s6 (fun u => sumV r (fun v => f (u :: v)))

def hd0 : List Nat → Nat
  | [] => 0
  | a :: _ => a

def tl0 : List Nat → List Nat
  | [] => []
  | _ :: w => w

/-- Digitwise shift mod 6. -/
def shL (w : List Nat) : List Nat → List Nat
  | [] => []
  | u :: v => md 6 (u + hd0 w) :: shL (tl0 w) v

theorem s6_congr (g h : Nat → Int) (e : ∀ u, g u = h u) : s6 g = s6 h := by
  unfold s6; rw [e 0, e 1, e 2, e 3, e 4, e 5]

theorem six_pos : 0 < 6 := Nat.succ_pos 5

theorem md_lt6 (a : Nat) : md 6 a < 6 := LibMod.md_lt six_pos a

theorem s6_rot (g : Nat → Int) : ∀ c, c < 6 → s6 (fun u => g (md 6 (u + c))) = s6 g
  | 0, _ => rfl
  | 1, _ => by
    show g 1 + g 2 + g 3 + g 4 + g 5 + g 0 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5
    generalize g 0 = a0; generalize g 1 = a1; generalize g 2 = a2; generalize g 3 = a3; generalize g 4 = a4; generalize g 5 = a5
    lib_int
  | 2, _ => by
    show g 2 + g 3 + g 4 + g 5 + g 0 + g 1 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5
    generalize g 0 = a0; generalize g 1 = a1; generalize g 2 = a2; generalize g 3 = a3; generalize g 4 = a4; generalize g 5 = a5
    lib_int
  | 3, _ => by
    show g 3 + g 4 + g 5 + g 0 + g 1 + g 2 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5
    generalize g 0 = a0; generalize g 1 = a1; generalize g 2 = a2; generalize g 3 = a3; generalize g 4 = a4; generalize g 5 = a5
    lib_int
  | 4, _ => by
    show g 4 + g 5 + g 0 + g 1 + g 2 + g 3 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5
    generalize g 0 = a0; generalize g 1 = a1; generalize g 2 = a2; generalize g 3 = a3; generalize g 4 = a4; generalize g 5 = a5
    lib_int
  | 5, _ => by
    show g 5 + g 0 + g 1 + g 2 + g 3 + g 4 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5
    generalize g 0 = a0; generalize g 1 = a1; generalize g 2 = a2; generalize g 3 = a3; generalize g 4 = a4; generalize g 5 = a5
    lib_int
  | c + 6, h => absurd h (fun h' => Nat.lt_irrefl 6 (Nat.lt_of_le_of_lt (Nat.le_add_left 6 c) h'))

/-- **A sum of six values is invariant under u -> (u + a) mod 6.** -/
theorem s6_shift (g : Nat → Int) (a : Nat) : s6 (fun u => g (md 6 (u + a))) = s6 g := by
  have e : ∀ u, g (md 6 (u + a)) = g (md 6 (u + md 6 a)) := fun u => by
    rw [LibMod.md_add six_pos u a, LibMod.md_add six_pos u (md 6 a), LibMod.md_md six_pos]
  rw [s6_congr _ _ e]
  exact s6_rot g (md 6 a) (md_lt6 a)

/-- **Shift invariance of sums over Z_6^r.** -/
theorem sumV_shift : ∀ (r : Nat) (w : List Nat) (f : List Nat → Int), sumV r (fun v => f (shL w v)) = sumV r f
  | 0, _, _ => rfl
  | r + 1, w, f => by
    show s6 (fun u => sumV r (fun v => f (md 6 (u + hd0 w) :: shL (tl0 w) v))) = s6 (fun u => sumV r (fun v => f (u :: v)))
    have e : ∀ u, sumV r (fun v => f (md 6 (u + hd0 w) :: shL (tl0 w) v)) = (fun c => sumV r (fun v => f (c :: v))) (md 6 (u + hd0 w)) :=
      fun u => sumV_shift r (tl0 w) (fun v => f (md 6 (u + hd0 w) :: v))
    rw [s6_congr _ _ e]
    exact s6_shift (fun c => sumV r (fun v => f (c :: v))) (hd0 w)

theorem sumV_congr : ∀ (r : Nat) (f g : List Nat → Int), (∀ v, f v = g v) → sumV r f = sumV r g
  | 0, _, _, e => e []
  | r + 1, _, _, e => s6_congr _ _ (fun u => sumV_congr r _ _ (fun v => e (u :: v)))

theorem sumV_add : ∀ (r : Nat) (f g : List Nat → Int), sumV r (fun v => f v + g v) = sumV r f + sumV r g
  | 0, _, _ => rfl
  | r + 1, f, g => by
    show s6 (fun u => sumV r (fun v => f (u :: v) + g (u :: v))) = s6 (fun u => sumV r (fun v => f (u :: v))) + s6 (fun u => sumV r (fun v => g (u :: v)))
    rw [s6_congr _ _ (fun u => sumV_add r (fun v => f (u :: v)) (fun v => g (u :: v)))]
    dsimp only [s6]
    generalize sumV r (fun v => f (0 :: v)) = a0; generalize sumV r (fun v => f (1 :: v)) = a1
    generalize sumV r (fun v => f (2 :: v)) = a2; generalize sumV r (fun v => f (3 :: v)) = a3
    generalize sumV r (fun v => f (4 :: v)) = a4; generalize sumV r (fun v => f (5 :: v)) = a5
    generalize sumV r (fun v => g (0 :: v)) = b0; generalize sumV r (fun v => g (1 :: v)) = b1
    generalize sumV r (fun v => g (2 :: v)) = b2; generalize sumV r (fun v => g (3 :: v)) = b3
    generalize sumV r (fun v => g (4 :: v)) = b4; generalize sumV r (fun v => g (5 :: v)) = b5
    lib_int

theorem sumV_smul : ∀ (r : Nat) (c : Int) (f : List Nat → Int), sumV r (fun v => c * f v) = c * sumV r f
  | 0, _, _ => rfl
  | r + 1, c, f => by
    show s6 (fun u => sumV r (fun v => c * f (u :: v))) = c * s6 (fun u => sumV r (fun v => f (u :: v)))
    rw [s6_congr _ _ (fun u => sumV_smul r c (fun v => f (u :: v)))]
    dsimp only [s6]
    generalize sumV r (fun v => f (0 :: v)) = a0; generalize sumV r (fun v => f (1 :: v)) = a1
    generalize sumV r (fun v => f (2 :: v)) = a2; generalize sumV r (fun v => f (3 :: v)) = a3
    generalize sumV r (fun v => f (4 :: v)) = a4; generalize sumV r (fun v => f (5 :: v)) = a5
    lib_int

theorem nn2 : ∀ {a b : Int}, 0 ≤ a → 0 ≤ b → 0 ≤ a + b
  | Int.ofNat m, Int.ofNat k, _, _ => by show Int.NonNeg (Int.ofNat (m + k)); exact Int.NonNeg.mk (m + k)
  | Int.negSucc m, _, ha, _ => absurd ha (fun h => by have h' : Int.NonNeg (Int.negSucc m) := h; nomatch h')
  | Int.ofNat _, Int.negSucc k, _, hb => absurd hb (fun h => by have h' : Int.NonNeg (Int.negSucc k) := h; nomatch h')

theorem sumV_nonneg : ∀ (r : Nat) (f : List Nat → Int), (∀ v, 0 ≤ f v) → 0 ≤ sumV r f
  | 0, _, h => h []
  | r + 1, f, h => by
    show 0 ≤ s6 (fun u => sumV r (fun v => f (u :: v)))
    have q : ∀ u, 0 ≤ sumV r (fun v => f (u :: v)) := fun u => sumV_nonneg r _ (fun v => h (u :: v))
    unfold s6
    exact nn2 (nn2 (nn2 (nn2 (nn2 (q 0) (q 1)) (q 2)) (q 3)) (q 4)) (q 5)

end LibAccFE1

#print axioms LibAccFE1.s6
#print axioms LibAccFE1.sumV
#print axioms LibAccFE1.shL
#print axioms LibAccFE1.s6_congr
#print axioms LibAccFE1.s6_rot
#print axioms LibAccFE1.s6_shift
#print axioms LibAccFE1.sumV_shift
#print axioms LibAccFE1.sumV_congr
#print axioms LibAccFE1.sumV_add
#print axioms LibAccFE1.sumV_smul
#print axioms LibAccFE1.nn2
#print axioms LibAccFE1.sumV_nonneg

#print axioms LibAccFE1.six_pos
#print axioms LibAccFE1.md_lt6
