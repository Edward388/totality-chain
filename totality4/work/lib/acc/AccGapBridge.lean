/-
  lib/acc/AccGapBridge.lean — T46 shared library, P vs NP cell 4 (A3-EW), bridge to window 5's gapSolv
  (found/Pnp2153: satCnt n f = count (fun y => evA (asgB y) f) (allBits n)). Any list family with the recursion of
  allBits (L 0 = [[]], L (n+1) = C false (L n) ++ C true (L n), C b prefixing b) is cube, and any counter with the
  recursion of count (cnt g [] = 0, cnt g (x :: xs) = cnt g xs + [g x]) is cntT; so satCnt is the count used by the
  scan theorems (AccScan, AccConcatPrefix) once the defining equations are supplied (each one rfl on window 5's side).
    cons_char      C with C b [] = [], C b (a :: l) = (b :: a) :: C b l is consL b
    cube_char      the allBits recursion gives cube
    cnt_char       the count recursion gives cntT
    sat_bridge     cnt (fun y => evA (asgB' y) f) (L n) = cntT (fun y => evA (asgB y) f) (cube n) when asgB' = asgB pointwise
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConcatPrefix

namespace LibAccGapBridge
open Found.Pnp815 LibAccEwAF2 LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccNWAssemble

theorem cons_char (C : Bool → List (List Bool) → List (List Bool)) (b : Bool)
    (h0 : C b [] = []) (h1 : ∀ a l, C b (a :: l) = (b :: a) :: C b l) : ∀ l, C b l = consL b l
  | [] => h0
  | a :: l => by rw [h1 a l, cons_char C b h0 h1 l]; rfl

theorem cube_char (L : Nat → List (List Bool)) (C : Bool → List (List Bool) → List (List Bool))
    (h0 : ∀ b, C b [] = []) (h1 : ∀ b a l, C b (a :: l) = (b :: a) :: C b l)
    (hz : L 0 = [[]]) (hs : ∀ n, L (n + 1) = C false (L n) ++ C true (L n)) : ∀ n, L n = cube n
  | 0 => hz
  | n + 1 => by
    rw [hs n, cube_char L C h0 h1 hz hs n, cons_char C false (h0 false) (h1 false), cons_char C true (h0 true) (h1 true)]
    rfl

theorem cnt_char (cnt : (List Bool → Bool) → List (List Bool) → Nat) (g : List Bool → Bool)
    (h0 : cnt g [] = 0) (h1 : ∀ x xs, cnt g (x :: xs) = cnt g xs + bv (g x)) : ∀ l, cnt g l = cntT g l
  | [] => h0
  | x :: xs => by
    rw [h1 x xs, cnt_char cnt g h0 h1 xs]
    show cntT g xs + bv (g x) = cntT g xs + (match g x with | true => 1 | false => 0)
    rfl

/-- **satCnt is the scan's count.** -/
theorem sat_bridge (L : Nat → List (List Bool)) (C : Bool → List (List Bool) → List (List Bool))
    (h0 : ∀ b, C b [] = []) (h1 : ∀ b a l, C b (a :: l) = (b :: a) :: C b l)
    (hz : L 0 = [[]]) (hs : ∀ n, L (n + 1) = C false (L n) ++ C true (L n))
    (cnt : (List Bool → Bool) → List (List Bool) → Nat)
    (c0 : ∀ g, cnt g [] = 0) (c1 : ∀ g x xs, cnt g (x :: xs) = cnt g xs + bv (g x))
    (asgB' : List Bool → Nat → Bool) (ha : ∀ y i, asgB' y i = asgB y i) (n : Nat) (f : AF) :
    cnt (fun y => evA (asgB' y) f) (L n) = cntT (fun y => evA (asgB y) f) (cube n) := by
  rw [cube_char L C h0 h1 hz hs n, cnt_char cnt _ (c0 _) (c1 _)]
  exact LibAccPrgLink.cnt_congr n _ _ (fun y _ => ev_congr (asgB' y) (asgB y) (ha y) f)

end LibAccGapBridge

#print axioms LibAccGapBridge.cons_char
#print axioms LibAccGapBridge.cube_char
#print axioms LibAccGapBridge.cnt_char
#print axioms LibAccGapBridge.sat_bridge
