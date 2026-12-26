/-
  lib/acc/AccFE7.lean — T46 shared library, P vs NP cell 5' (round 884, ladder FE). **W65full holds: XOR-of-MOD_6
  circuits for the second count bit need linearly many gates, any weights.** Bridge from the gate form
  xsF (fun g y => h g (md 6 (sw (a g) y n))) t y = b2f (cntB y n) to AccFE6.gates_lin: the weight columns
  W i = [a 0 i, ..., a (t-1) i] make digit g of thS W n x (zr t) equal to md 6 (sw (a g) x n) (nth_thS), so the circuit
  value is a function of thS (circ_top). Hence n < 28 t + 28 (circ_lin) and LibAccW65Full.W65full holds with c = 28
  (w65full; the full-support hypothesis is not needed). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFE6
namespace LibAccFE7
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFE1 (shL hd0 tl0 six_pos)
open LibAccFE2 (mulL shK)
open LibAccFE4 (thS cnt zr len len_shL)
open LibAccFE6 (gates_lin)

/-- Digit g of a list (0 past the end). -/
def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | u :: _, 0 => u
  | _ :: v, g + 1 => nthD v g

theorem nth_hd : ∀ w : List Nat, nthD w 0 = hd0 w
  | [] => rfl
  | _ :: _ => rfl

theorem nth_tl : ∀ (w : List Nat) (g : Nat), nthD w (g + 1) = nthD (tl0 w) g
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem nth_shL : ∀ (w v : List Nat) (g : Nat), g < len v → nthD (shL w v) g = md 6 (nthD v g + nthD w g)
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | w, u :: v, 0, _ => by show md 6 (u + hd0 w) = md 6 (u + nthD w 0); rw [nth_hd]
  | w, u :: v, g + 1, h => by
    show nthD (shL (tl0 w) v) g = md 6 (nthD v g + nthD w (g + 1))
    rw [nth_tl, nth_shL (tl0 w) v g (Nat.lt_of_succ_lt_succ h)]

theorem nth_mul1 : ∀ (w : List Nat) (g : Nat), nthD (mulL 1 w) g = md 6 (nthD w g)
  | [], _ => rfl
  | a :: _, 0 => by show md 6 (1 * a) = md 6 a; rw [Nat.one_mul]
  | _ :: w, g + 1 => nth_mul1 w g

theorem len_zr : ∀ t : Nat, len (zr t) = t
  | 0 => rfl
  | t + 1 => by show len (zr t) + 1 = t + 1; rw [len_zr t]

theorem nth_zr : ∀ (t g : Nat), nthD (zr t) g = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | t + 1, g + 1 => nth_zr t g

/-- Column of input i: [a s i, a (s+1) i, ...], k entries. -/
def colL (a : Nat → Nat → Nat) (i : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | s, k + 1 => a s i :: colL a i (s + 1) k

theorem nth_col (a : Nat → Nat → Nat) (i : Nat) : ∀ (k s g : Nat), g < k → nthD (colL a i s k) g = a (s + g) i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, s, 0, _ => rfl
  | k + 1, s, g + 1, h => by
    show nthD (colL a i (s + 1) k) g = a (s + (g + 1)) i
    rw [nth_col a i k (s + 1) g (Nat.lt_of_succ_lt_succ h), show s + 1 + g = s + (g + 1) by lib_nat]

theorem len_thS (W : Nat → List Nat) (x : Nat → Bool) (z : List Nat) : ∀ n, len (thS W n x z) = len z
  | 0 => rfl
  | n + 1 => by
    show len (cond (x n) (shK 1 (W n) (thS W n x z)) (thS W n x z)) = len z
    cases x n
    · exact len_thS W x z n
    · show len (shL (mulL 1 (W n)) (thS W n x z)) = len z; rw [len_shL, len_thS W x z n]

/-- **Digit g of the column sum is the gate residue.** -/
theorem nth_thS (a : Nat → Nat → Nat) (t : Nat) (x : Nat → Bool) (g : Nat) (hg : g < t) :
    ∀ n, nthD (thS (fun i => colL a i 0 t) n x (zr t)) g = md 6 (sw (a g) x n)
  | 0 => by rw [show thS (fun i => colL a i 0 t) 0 x (zr t) = zr t from rfl, nth_zr]; rfl
  | n + 1 => by
    have hl : g < len (thS (fun i => colL a i 0 t) n x (zr t)) := by rw [len_thS, len_zr]; exact hg
    show nthD (cond (x n) (shK 1 (colL a n 0 t) (thS (fun i => colL a i 0 t) n x (zr t))) (thS (fun i => colL a i 0 t) n x (zr t))) g
      = md 6 (sw (a g) x n + cond (x n) (a g n) 0)
    cases x n
    · show _ = md 6 (sw (a g) x n + 0); rw [Nat.add_zero]; exact nth_thS a t x g hg n
    · show nthD (shL (mulL 1 (colL a n 0 t)) (thS (fun i => colL a i 0 t) n x (zr t))) g = md 6 (sw (a g) x n + a g n)
      rw [nth_shL _ _ g hl, nth_thS a t x g hg n, nth_mul1, nth_col a n t 0 g hg, Nat.zero_add,
        LibMod.md_add six_pos (md 6 (sw (a g) x n)) (md 6 (a g n)), LibMod.md_md six_pos, LibMod.md_md six_pos,
        ← LibMod.md_add six_pos]

theorem cnt_eq (x : Nat → Bool) : ∀ n, cnt n x = cntB x n
  | 0 => rfl
  | n + 1 => by
    show cnt n x + cond (x n) 1 0 = cntB x n + cond (x n) 1 0
    rw [cnt_eq x n]

theorem xsF_congr_lt (F G : Nat → (Nat → Bool) → Bool) (y y' : Nat → Bool) :
    ∀ r, (∀ g, g < r → F g y = G g y') → xsF F r y = xsF G r y'
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xsF F r y) (F r y) = xor (xsF G r y') (G r y')
    rw [xsF_congr_lt F G y y' r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

/-- The top function read off the column sums. -/
def topF (h : Nat → Nat → Bool) (t : Nat) (v : List Nat) : Bool :=
  xsF (fun g _ => h g (nthD v g)) t (fun _ => false)

theorem circ_top (n t : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (x : Nat → Bool) :
    xsF (fun g y => h g (md 6 (sw (a g) y n))) t x = topF h t (thS (fun i => colL a i 0 t) n x (zr t)) :=
  xsF_congr_lt _ _ _ _ t (fun g hg => by
    show h g (md 6 (sw (a g) x n)) = h g (nthD (thS (fun i => colL a i 0 t) n x (zr t)) g)
    rw [nth_thS a t x g hg n])

/-- **Any XOR-of-MOD_6 circuit (any weights) for the second count bit has more than n/28 - 1 gates.** -/
theorem circ_lin (n t : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) t y = b2f (cntB y n)) : n < 28 * t + 28 :=
  gates_lin (fun i => colL a i 0 t) t n (topF h t) (fun x => by rw [cnt_eq, ← hC x, circ_top])

/-- **W65full holds (c = 28).** -/
theorem w65full : LibAccW65Full.W65full :=
  ⟨28, fun n t h a _ hC => Nat.le_of_lt_succ (show n < 28 * (t + 1) + 1 from
    Nat.lt_succ_of_lt (show n < 28 * (t + 1) by rw [Nat.mul_succ]; exact circ_lin n t h a hC))⟩

end LibAccFE7

#print axioms LibAccFE7.nthD
#print axioms LibAccFE7.nth_hd
#print axioms LibAccFE7.nth_tl
#print axioms LibAccFE7.nth_shL
#print axioms LibAccFE7.nth_mul1
#print axioms LibAccFE7.len_zr
#print axioms LibAccFE7.nth_zr
#print axioms LibAccFE7.colL
#print axioms LibAccFE7.nth_col
#print axioms LibAccFE7.len_thS
#print axioms LibAccFE7.nth_thS
#print axioms LibAccFE7.cnt_eq
#print axioms LibAccFE7.xsF_congr_lt
#print axioms LibAccFE7.topF
#print axioms LibAccFE7.circ_top
#print axioms LibAccFE7.circ_lin
#print axioms LibAccFE7.w65full
