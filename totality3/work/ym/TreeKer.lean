/-
  ym/TreeKer — T45, CL1-b3 (Band0, region of BandP, step 47m-12k): the time links and the slice are put into one point.
  A point is a pair (h, x), h the time links and x a slice.  The kernel is V((h,x),(h',y)) = e d φ(x) φ(y) V₀(x, h' y): a polynomial, not symmetric.
    prI      the sum over the pairs is a double sum
    pw_v     the powers of V
    tr_v     **Σ V^n(p,p) = e^(n+1) times the trace of the n-th power of the kernel of the slice, summed with the weight w φ² d**
    back     **a bound (Σ V^k(p,p))² ≤ C Σ V^(2k+1)(p,p) is the hypothesis of ym/KerFix.box with the same C**, for every e ≠ 0
  So ym/OneWay may be used for the pairs, where the time links are not averaged and the weight e^(E) is explicit.  Lean 4 core only, no axioms.
-/
import ym.OneWay
import ym.KerFix
import ym.StepForm

namespace TreeKer

open YMChain UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv
open HaarSum KerSum LibRat
open GaugeProj (W)

section
variable {R : Type} (K : DetChain.CRing R) {A B : Type}

/-- the pairs -/
def prl (la : List A) : List B → List (B × A)
  | [] => []
  | h :: lb => la.map (fun x => (h, x)) ++ prl la lb
def prw (wa : A → R) (wb : B → R) (p : B × A) : R := K.mul (wb p.1) (wa p.2)

/-- **the sum over the pairs** -/
theorem prI (wa : A → R) (la : List A) (wb : B → R) (f : B × A → R) : ∀ lb : List B, I K (prw K wa wb) (prl la lb) f = I K wb lb (fun h => I K wa la (fun x => f (h, x)))
  | [] => rfl
  | h :: lb => by
    show sm K _ (la.map (fun x => (h, x)) ++ prl la lb) = K.add (K.mul (wb h) (I K wa la (fun x => f (h, x)))) (I K wb lb (fun h => I K wa la (fun x => f (h, x))))
    rw [sm_app, ← prI wa la wb f lb, StepForm.sm_map, ← I_c]
    refine congrArg (fun z => K.add z _) (sm_cg K _ _ (fun x => ?_) la)
    show K.mul (K.mul (wb h) (wa x)) (f (h, x)) = K.mul (wa x) (K.mul (wb h) (f (h, x)))
    generalize wb h = a
    generalize wa x = b
    generalize f (h, x) = c
    lib_ring

variable (wa : A → R) (la : List A) (wb : B → R) (lb : List B) (φ : A → R) (V0 : A → A → R) (τ : B → A → A) (d e : R)

/-- the kernel of the pairs -/
def V (p q : B × A) : R := K.mul (K.mul e d) (K.mul (K.mul (φ p.2) (φ q.2)) (V0 p.2 (τ q.1 q.2)))
/-- the weight of the slice -/
def u (x : A) : R := K.mul (wa x) (K.mul (K.mul (φ x) (φ x)) d)
/-- the powers with the last time links kept -/
def Qn : Nat → A → A → B → R
  | 0 => fun x y h => V0 x (τ h y)
  | n + 1 => fun x y h => I K (u K wa φ d) la (fun z => K.mul (W K wb lb V0 τ x z) (Qn n z y h))
/-- the powers of a number -/
def pe : Nat → R
  | 0 => K.one
  | n + 1 => K.mul e (pe n)

theorem qn_av : ∀ n x y, I K wb lb (Qn K wa la wb lb φ V0 τ d n x y) = pow K (u K wa φ d) (W K wb lb V0 τ) la n x y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    show I K wb lb (fun h => I K (u K wa φ d) la (fun z => K.mul (W K wb lb V0 τ x z) (Qn K wa la wb lb φ V0 τ d n z y h))) = I K (u K wa φ d) la (fun z => K.mul (W K wb lb V0 τ x z) (pow K (u K wa φ d) (W K wb lb V0 τ) la n z y))
    refine (two_sw (fun h z => K.mul (W K wb lb V0 τ x z) (Qn K wa la wb lb φ V0 τ d n z y h))).trans (I_cg K _ la _ _ (fun z => ?_))
    rw [I_c, qn_av n z y]
where
  two_sw (H : B → A → R) : I K wb lb (fun h => I K (u K wa φ d) la (fun z => H h z)) = I K (u K wa φ d) la (fun z => I K wb lb (fun h => H h z)) := by
    have g : ∀ l : List B, I K wb l (fun h => I K (u K wa φ d) la (fun z => H h z)) = I K (u K wa φ d) la (fun z => I K wb l (fun h => H h z)) := fun l => by
      induction l with
      | nil =>
        show K.zero = I K (u K wa φ d) la (fun _ => K.zero)
        refine Eq.trans ?_ (I_cg K _ la (fun _ => K.mul K.zero K.zero) _ (fun _ => by lib_ring))
        rw [I_c]
        generalize I K (u K wa φ d) la (fun _ => K.zero) = a
        lib_ring
      | cons h l ih =>
        show K.add (K.mul (wb h) (I K (u K wa φ d) la (fun z => H h z))) (I K wb l (fun h => I K (u K wa φ d) la (fun z => H h z))) = I K (u K wa φ d) la (fun z => K.add (K.mul (wb h) (H h z)) (I K wb l (fun h => H h z)))
        rw [ih, I_ad, I_c]
    exact g lb

/-- **the powers of the kernel of the pairs** -/
theorem pw_v : ∀ n p q, pow K (prw K wa wb) (V K φ V0 τ d e) (prl la lb) n p q = K.mul (K.mul (pe K e (n + 1)) d) (K.mul (K.mul (φ p.2) (φ q.2)) (Qn K wa la wb lb φ V0 τ d n p.2 q.2 q.1))
  | 0, p, q => by
    show K.mul (K.mul e d) _ = K.mul (K.mul (K.mul e K.one) d) _
    show K.mul (K.mul e d) (K.mul (K.mul (φ p.2) (φ q.2)) (V0 p.2 (τ q.1 q.2))) = K.mul (K.mul (K.mul e K.one) d) (K.mul (K.mul (φ p.2) (φ q.2)) (V0 p.2 (τ q.1 q.2)))
    generalize V0 p.2 (τ q.1 q.2) = a
    generalize φ p.2 = b
    generalize φ q.2 = c
    lib_ring
  | n + 1, p, q => by
    show I K (prw K wa wb) (prl la lb) (fun z => K.mul (V K φ V0 τ d e p z) (pow K (prw K wa wb) (V K φ V0 τ d e) (prl la lb) n z q)) = _
    rw [prI]
    have s1 : ∀ h, I K wa la (fun x => K.mul (V K φ V0 τ d e p (h, x)) (pow K (prw K wa wb) (V K φ V0 τ d e) (prl la lb) n (h, x) q)) =
        I K wa la (fun x => K.mul (K.mul (K.mul (pe K e (n + 1 + 1)) d) (K.mul (φ p.2) (φ q.2))) (K.mul (K.mul (K.mul (φ x) (φ x)) d) (K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1)))) := fun h =>
      I_cg K wa la _ _ (fun x => by
        rw [pw_v n (h, x) q]
        show K.mul (K.mul (K.mul e d) (K.mul (K.mul (φ p.2) (φ x)) (V0 p.2 (τ h x)))) (K.mul (K.mul (pe K e (n + 1)) d) (K.mul (K.mul (φ x) (φ q.2)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1))) = K.mul (K.mul (K.mul (K.mul e (pe K e (n + 1))) d) _) _
        generalize V0 p.2 (τ h x) = a
        generalize φ p.2 = b
        generalize φ q.2 = c
        generalize φ x = f
        generalize Qn K wa la wb lb φ V0 τ d n x q.2 q.1 = g
        generalize pe K e (n + 1) = m
        lib_ring)
    rw [I_cg K wb lb _ _ s1]
    rw [I_cg K wb lb _ _ (fun h => I_c K wa la (K.mul (K.mul (pe K e (n + 1 + 1)) d) (K.mul (φ p.2) (φ q.2))) (fun x => K.mul (K.mul (K.mul (φ x) (φ x)) d) (K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1)))), I_c]
    have s2 : I K wb lb (fun h => I K wa la (fun x => K.mul (K.mul (K.mul (φ x) (φ x)) d) (K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1)))) = Qn K wa la wb lb φ V0 τ d (n + 1) p.2 q.2 q.1 := by
      have t : ∀ h, I K wa la (fun x => K.mul (K.mul (K.mul (φ x) (φ x)) d) (K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1))) =
          I K (u K wa φ d) la (fun x => K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1)) := fun h => sm_cg K _ _ (fun x => by
        show K.mul (wa x) (K.mul (K.mul (K.mul (φ x) (φ x)) d) (K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1))) = K.mul (K.mul (wa x) (K.mul (K.mul (φ x) (φ x)) d)) (K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1))
        generalize K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1) = a
        generalize wa x = b
        generalize φ x = c
        lib_ring) la
      rw [I_cg K wb lb _ _ t, qn_av.two_sw K wa la wb lb φ d]
      refine I_cg K _ la _ _ (fun x => ?_)
      show I K wb lb (fun h => K.mul (V0 p.2 (τ h x)) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1)) = K.mul (I K wb lb (fun h => V0 p.2 (τ h x))) (Qn K wa la wb lb φ V0 τ d n x q.2 q.1)
      generalize Qn K wa la wb lb φ V0 τ d n x q.2 q.1 = g
      rw [K.mul_comm, ← I_c]
      exact I_cg K _ _ _ _ (fun h => K.mul_comm _ _)
    rw [s2]
    generalize Qn K wa la wb lb φ V0 τ d (n + 1) p.2 q.2 q.1 = g
    generalize pe K e (n + 1 + 1) = m
    generalize φ p.2 = b
    generalize φ q.2 = c
    lib_ring

/-- the trace of the kernel of the slice -/
def Ts (n : Nat) : R := I K (u K wa φ d) la (fun x => pow K (u K wa φ d) (W K wb lb V0 τ) la n x x)

/-- **the traces** -/
theorem tr_v (n : Nat) : I K (prw K wa wb) (prl la lb) (fun p => pow K (prw K wa wb) (V K φ V0 τ d e) (prl la lb) n p p) = K.mul (pe K e (n + 1)) (Ts K wa la wb lb φ V0 τ d n) := by
  rw [prI]
  have t : ∀ h, I K wa la (fun x => pow K (prw K wa wb) (V K φ V0 τ d e) (prl la lb) n (h, x) (h, x)) = I K (u K wa φ d) la (fun x => K.mul (pe K e (n + 1)) (Qn K wa la wb lb φ V0 τ d n x x h)) := fun h => sm_cg K _ _ (fun x => by
    refine (congrArg (K.mul (wa x)) (pw_v K wa la wb lb φ V0 τ d e n (h, x) (h, x))).trans ?_
    show K.mul (wa x) (K.mul (K.mul (pe K e (n + 1)) d) (K.mul (K.mul (φ x) (φ x)) (Qn K wa la wb lb φ V0 τ d n x x h))) = K.mul (K.mul (wa x) (K.mul (K.mul (φ x) (φ x)) d)) (K.mul (pe K e (n + 1)) (Qn K wa la wb lb φ V0 τ d n x x h))
    generalize Qn K wa la wb lb φ V0 τ d n x x h = a
    generalize pe K e (n + 1) = m
    generalize wa x = b
    generalize φ x = c
    lib_ring) la
  rw [I_cg K wb lb _ _ t, qn_av.two_sw K wa la wb lb φ d]
  unfold Ts
  rw [← I_c]
  refine I_cg K _ la _ _ (fun x => ?_)
  rw [I_c, ← qn_av]

theorem pe_ad (m : Nat) : ∀ n, pe K e (n + m) = K.mul (pe K e n) (pe K e m)
  | 0 => by
    rw [Nat.zero_add]
    exact (K.one_mul _).symm
  | n + 1 => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat]
    show K.mul e (pe K e (n + m)) = K.mul (K.mul e (pe K e n)) _
    rw [pe_ad m n]
    generalize pe K e n = a
    generalize pe K e m = b
    lib_ring
end

section
open LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

/-- the factor e is removed with its inverse -/
theorem pe_iv (e i : Q) (h : ratR.mul e i = ratR.one) : ∀ n, ratR.mul (pe ratR e n) (pe ratR i n) = ratR.one
  | 0 => ratR.one_mul _
  | n + 1 => by
    refine Eq.trans (b := ratR.mul (ratR.mul e i) (ratR.mul (pe ratR e n) (pe ratR i n))) ?_ ?_
    · show ratR.mul (ratR.mul e (pe ratR e n)) (ratR.mul i (pe ratR i n)) = _
      generalize pe ratR e n = a
      generalize pe ratR i n = b
      lib_ring
    · rw [h, pe_iv e i h n, ratR.one_mul]

theorem pe_nn (i : Q) (h : ratO.le ratR.zero i) : ∀ n, ratO.le ratR.zero (pe ratR i n)
  | 0 => GaussPos.one_nn ratR ratO
  | n + 1 => ratO.mul_nonneg _ _ h (pe_nn i h n)

variable {A B : Type} (wa : A → Q) (la : List A) (wb : B → Q) (lb : List B) (φ : A → Q) (V0 : A → A → Q) (τ : B → A → A) (d e i : Q)

/-- **the bound for the pairs is the bound for the slice with the weight φ² d** -/
theorem back (i0 : ratO.le ratR.zero i) (h : ratR.mul e i = ratR.one) (k : Nat) (C : Q)
    (H : ratO.le (ratR.mul (I ratR (prw ratR wa wb) (prl la lb) (fun p => pow ratR (prw ratR wa wb) (V ratR φ V0 τ d e) (prl la lb) k p p)) (I ratR (prw ratR wa wb) (prl la lb) (fun p => pow ratR (prw ratR wa wb) (V ratR φ V0 τ d e) (prl la lb) k p p)))
      (ratR.mul C (I ratR (prw ratR wa wb) (prl la lb) (fun p => pow ratR (prw ratR wa wb) (V ratR φ V0 τ d e) (prl la lb) (k + k + 1) p p)))) :
    ratO.le (ratR.mul (Ts ratR wa la wb lb φ V0 τ d k) (Ts ratR wa la wb lb φ V0 τ d k)) (ratR.mul C (Ts ratR wa la wb lb φ V0 τ d (k + k + 1))) := by
  rw [tr_v, tr_v, show k + k + 1 + 1 = (k + 1) + (k + 1) by lib_nat, pe_ad ratR e (k + 1) (k + 1)] at H
  have j := pe_iv e i h (k + 1)
  have n := pe_nn i i0 (k + 1)
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ n n) (to_sub ratR ratO _ _ H)) ?_
  generalize pe ratR e (k + 1) = a at j ⊢
  generalize pe ratR i (k + 1) = b at j ⊢
  generalize Ts ratR wa la wb lb φ V0 τ d k = x
  generalize Ts ratR wa la wb lb φ V0 τ d (k + k + 1) = y
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul a b) (ratR.mul a b)) (ratR.mul C y)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul a b) (ratR.mul a b)) (ratR.mul x x)))) ?_ (by lib_ring)
  rw [j]
  lib_ring
end

end TreeKer
#print axioms TreeKer.prI
#print axioms TreeKer.qn_av
#print axioms TreeKer.pw_v
#print axioms TreeKer.tr_v
#print axioms TreeKer.pe_ad
#print axioms TreeKer.pe_iv
#print axioms TreeKer.pe_nn
#print axioms TreeKer.back
