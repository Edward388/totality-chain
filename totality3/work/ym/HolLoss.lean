/-
  ym/HolLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 46d): the loss of the slice from one condition on the blocks.
  The slice has n + j + m links: the first m form a tree and are set to 1 (ym/GaugeFix), the next j close the periodic directions (j = 3 for
  the slice of a box) and carry the weight (ym/FlatLoss), the n others are the fibre.
    main        the assembly for every gauge invariant polynomial kernel
    SliceFib    **the condition for the slice (open)**: with the tree links 1, the blocks of W^T at two near values of the j links overlap,
                with a constant c
    slice       **SliceFib gives (tr W^T)² ≤ c (48 (M+8)³)^j Σ_p Σ_q W^T(p,q)²**
  The power is 3 j in M, for every number of links.  For Band0 one needs SliceFib with c bounded in the box and M a power of the coupling.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugeFix

namespace HolLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PushPoly PolyLoss GaugeAct
open CellMean (pk)
open BoxLoss (Cw)
open FibLoss (Fib)
open FarWeight (B)
open FlatLoss (join V')
open GaugeFix (Tree)
open TrunStep SliceLoss
open SU2Char (cN)

/-- polynomials in the other links -/
theorem pn_joiny (D n : Nat) : ∀ (m : Nat) (x : Cf ratR m) (F : Cf ratR (n + m) → Q), PN D (n + m) F → PN D n (fun y => F (join n m x y))
  | 0, _, _, h => h
  | m + 1, x, F, h => pn_joiny D n m x.2 (fun z => F (x.1, z)) (h.2 x.1)

/-- the kernel with the tree links 1 -/
def V0 (n m : Nat) (V : Cf ratR (n + m) → Cf ratR (n + m) → Q) (p q : Cf ratR n) : Q := V (join n m (cfG ratR m).on p) (join n m (cfG ratR m).on q)

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w1 : sm ratR w l = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w u))
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : ChiExp.Exa w l D)
  (M E : Nat) (hD : (M + 2) + 3 * E + 9 ≤ D) (a : Nat) (hE : a + a + (a + a) ≤ E) (hE' : M + 11 + (a + a + (a + a)) ≤ E)
variable (v n j m : Nat) (s t : Nat → Nat) (T : Tree v m s t)

include w1 w0 hq hx hD hE hE' T in
/-- **the assembly** -/
theorem main (V : Cf ratR (n + j + m) → Cf ratR (n + j + m) → Q) (hV : TK a (n + j + m) V)
    (H1 : ∀ h x y, V (ga v (n + j + m) s t h x) y = V x y) (H2 : ∀ h x y, V x (ga v (n + j + m) s t h y) = V x y) (c : Q) (c0 : ratO.le ratR.zero c)
    (F : Fib ratR ratO (wn w n) (ln l n) (V' n j (V0 (n + j) m V)) (fun x x' => B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (ratR.mul c (pk (CellPick.pkM (M + 7)) j))) :
    ratO.le (ratR.mul (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => V p p)) (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => V p p)))
      (ratR.mul (ratR.mul c (pk (Cw M) j)) (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun q => ratR.mul (V p q) (V p q))))) := by
  have ED : a + a ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hE) (Nat.le_trans (by lib_nat_le) hD)
  have dV := tk_d a (n + j + m) V hV
  have t1 := GaugeFix.fix v w l w1 D hq (n + j) m s t (fun p => V p p) T (pn_le (a + a) D ED _ _ dV) (fun h z => (H1 h z _).trans (H2 h z z))
  have t2 := GaugeFix.fix2 v w l w1 D hq (n + j) m s t T (fun p q => ratR.mul (V p q) (V p q))
    (fun y => pn_le (a + a) D ED _ _ (pn_mu a a _ _ _ (tk_x a _ V y hV) (tk_x a _ V y hV)))
    (fun x => pn_le (a + a) D ED _ _ (pn_mu a a _ _ _ (tk_y a _ V x hV) (tk_y a _ V x hV)))
    (fun h x y => by rw [H1]) (fun h x y => by rw [H2])
  rw [t1, t2]
  exact FlatLoss.main w l n j (V0 (n + j) m V) D w1 w0 hq hx M E hD (a + a) hE hE' c c0 (pn_joiny (a + a) (n + j) m _ (fun p => V p p) dV) F
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k M : Nat)

/-- the power of the kernel of the slice, k + k + 2 steps -/
def Wp : Cf ratR (n + j + m) → Cf ratR (n + j + m) → Q := pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P N w1 l1) (ln l1 (n + j + m)) (k + k + 1)

/-- **the condition on the blocks of the slice (open: with c uniform in the box and M a power of the coupling)** -/
def SliceFib (c : Q) : Prop :=
  Fib ratR ratO (wn w1 n) (ln l1 n) (V' n j (V0 (n + j) m (Wp v n j m s t a b L P N w1 l1 k)))
    (fun x x' => B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (ratR.mul c (pk (CellPick.pkM (M + 7)) j))

variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
  (hE : M + 11 + 12 * dgr a b L P N ≤ E) (hE' : (n + j + m) * (dgr a b L P N * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)

include hL hP a0 b0 w0 w11 hq hx hE hE' hD T in
/-- **the loss of the slice from the condition on the blocks** -/
theorem slice (c : Q) (c0 : ratO.le ratR.zero c) (F : SliceFib v n j m s t a b L P N w1 l1 k M c) :
    ratO.le (ratR.mul (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P N w1 l1 k p p)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P N w1 l1 k p p)))
      (ratR.mul (ratR.mul c (pk (Cw M) j)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
        ratR.mul (Wp v n j m s t a b L P N w1 l1 k p q) (Wp v n j m s t a b L P N w1 l1 k p q))))) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have H := conf w1 l1 E hqE (n + j + m)
  have Hv := conf w1 l1 E hqE v
  have U := wn_one w1 l1 w11 v
  have h12 : 12 * dgr a b L P N ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have tV : TK (dgr a b L P N) (n + j + m) (Wp v n j m s t a b L P N w1 l1 k) :=
    tk_pow (n + j + m) (wn w1 (n + j + m)) (ln l1 (n + j + m)) (dgr a b L P N) _
      (SliceTK.tk_W (n + j + m) v s t _ _ (SliceTK.tk_po (n + j + m) 4 _ (SliceTK.tk_ax (n + j + m) a b L P) (cof (Mx a b L P) N)) (wn w1 v) (ln l1 v)) (k + k + 1)
  have S := SliceTK.sl (n + j + m) v s t a b L P hL hP (cof (Mx a b L P) N) (fun _ => ratR.one) 0 (pn_c 0 ratR.one _) (wn w1 (n + j + m)) (ln l1 (n + j + m)) E
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) h12) H (wn w1 v) (ln l1 v) E hE' U Hv (k + k + 1)
  have H2 : ∀ h x y, Wp v n j m s t a b L P N w1 l1 k x (ga v (n + j + m) s t h y) = Wp v n j m s t a b L P N w1 l1 k x y := S.2.1
  have sy : ∀ x y, Wp v n j m s t a b L P N w1 l1 k x y = Wp v n j m s t a b L P N w1 l1 k y x :=
    (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 N w1 l1 w0 w11 E hqE h12 hE' (k + k + 1)).1
  have H1 : ∀ h x y, Wp v n j m s t a b L P N w1 l1 k (ga v (n + j + m) s t h x) y = Wp v n j m s t a b L P N w1 l1 k x y := fun h x y =>
    (sy _ _).trans ((H2 h y x).trans (sy _ _))
  exact main w1 l1 D w11 w0 hq hx M E hD (dgr a b L P N) (Nat.le_trans (by lib_nat_le) h12) (Nat.le_trans (by lib_nat_le) hE) v n j m s t T _ tV H1 H2 c c0 F
end

end HolLoss

#print axioms HolLoss.main
#print axioms HolLoss.slice
