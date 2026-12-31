/-
  ym/WeightLow — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 44): the weighted sum of ym/SliceEnd from below.
  The weight be (M+7) has coefficients ≥ 0 in the characters; so against an autocorrelation it is at least its mean.
    pos1      ∫ be X_n ≥ 0 for the characters in the range
    low2      **(∫ be)^n (∫ d)² ≤ Σ_ω β(ω) Σ_u d(ω u) d(u) for every polynomial d on n links**
  With ym/SliceEnd: the square of the trace of W^T against the sum of the squares of its entries.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FarWeight

namespace WeightLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss PushPoly PushProd
open PosCube (ev Rp Ps tx ev_tx cb ev_cb pos sb ev_sb)
open ChiExp (X cj Exa orX δ δ1 δ0')
open CellCube (An ev_An An_ps ev_ap b1)
open CellMean (pk)
open FarWeight (B)

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w1 : sm ratR w l = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w u))
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : Exa w l D)
  (M E : Nat) (hD : (M + 2) + 3 * E + 9 ≤ D)

/-- the integral of the weight -/
def mu1 : Q := I ratR w l (CellPick.be (M + 7))

include hx hD in
/-- **the coefficients of the weight** -/
theorem pos1 (n : Nat) (hn : n ≤ E) : ratO.le ratR.zero (I ratR w l (fun g => ratR.mul (CellPick.be (M + 7) g) (X n g))) := by
  have h := CellPick.dec w l D hx (M + 2) (3 * E + 2) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hD)
  have q := CubChar.cub_ok w l (CellPick.Cm (M + 7)) _ _ h n (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 2)
  exact ratO.le_trans _ _ _ q.1 q.2

include hx in
/-- the constant 1 -/
theorem con (n : Nat) (hn : n ≤ D) : I ratR w l (fun g => ratR.mul ratR.one (X n g)) = δ n 0 := by
  rw [← orX w l D hx 0 n (Nat.le_trans (Nat.le_of_eq (Nat.zero_add n)) hn)]
  refine I_cg ratR w l _ _ (fun g => ?_)
  rw [show X 0 g = ratR.one from ChiExp.ch0 _]

/-- the constant weight with the factor s -/
def c1 (s : Q) : List (Q × Un ratR) := cb (fun g => ratR.mul (w g) ratR.one) (fun g => g) l s
/-- the weight -/
def a1 : List (Q × Un ratR) := cb (b1 w (fun _ => CellPick.be (M + 7)) 0) (fun g => g) l ratR.one

theorem ev_c1 (s : Q) (φ : Un ratR → Q) : ev (c1 w l s) φ = ratR.mul s (I ratR w l φ) := by
  refine (ChiConv.ev_w w l (fun _ => ratR.one) (fun g => g) s φ).trans (congrArg (ratR.mul s) (I_cg ratR w l _ _ (fun g => ratR.one_mul _)))
theorem ev_a1 (φ : Un ratR → Q) : ev (a1 w l M) φ = I ratR w l (fun g => ratR.mul (CellPick.be (M + 7) g) (φ g)) :=
  (ChiConv.ev_w w l (CellPick.be (M + 7)) (fun g => g) ratR.one φ).trans (ratR.one_mul _)

include w1 hq hD in
theorem cl_c (s : Q) (φ : Un ratR → Q) (hφ : Pd E φ) : ev (c1 w l s) φ = ev (c1 w l s) (ChiExp.Av w l φ) :=
  ChiConv.cls w l D w1 hq (fun _ => ratR.one) (fun g => g) s (fun _ _ => rfl) (fun _ _ => rfl) φ (pd_le (0 + E) D (Nat.le_trans (by lib_nat_le) hD) _ (pd_mu 0 E _ _ (pd_c 0 ratR.one) hφ))
include w1 hq hD in
theorem cl_a (φ : Un ratR → Q) (hφ : Pd E φ) : ev (a1 w l M) φ = ev (a1 w l M) (ChiExp.Av w l φ) :=
  ChiConv.cls w l D w1 hq (CellPick.be (M + 7)) (fun g => g) ratR.one (CellPick.be_cj (M + 7)) (fun _ _ => rfl) φ
    (pd_le (M + 11 + E) D (Nat.le_trans (by lib_nat_le) hD) _ (pd_mu (M + 11) E _ _ (FarWeight.pd_b7 M) hφ))

include w0 in
theorem mu_nn : ratO.le ratR.zero (mu1 w l M) := I_nn ratR ratO w l w0 _ (CellPick.be_nn (M + 7))

include w1 w0 hq hx hD in
/-- the two conditions at one link -/
theorem rps : Rp w l E (c1 w l (mu1 w l M)) ∧ Rp w l E (a1 w l M ++ c1 w l (ratR.neg (mu1 w l M))) := by
  have hE : E * 2 ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hE' : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  constructor
  · refine ChiConv.rp_of w l D w1 hq hx E hE _ (cl_c w l D w1 hq M E hD _) (fun n hn => ?_)
    have e : I ratR w l (X n) = δ n 0 := (I_cg ratR w l _ _ (fun g => (ratR.one_mul _).symm)).trans (con w l D hx n (Nat.le_trans hn hE'))
    rw [ev_c1, e]
    exact ratO.mul_nonneg _ _ (mu_nn w l w0 M) (CellPick.cn_nn _)
  · refine ChiConv.rp_of w l D w1 hq hx E hE _ (fun φ hφ => ?_) (fun n hn => ?_)
    · rw [ev_ap, ev_ap, ← cl_a w l D w1 hq M E hD φ hφ, ← cl_c w l D w1 hq M E hD _ φ hφ]
    · have e : I ratR w l (X n) = δ n 0 := (I_cg ratR w l _ _ (fun g => (ratR.one_mul _).symm)).trans (con w l D hx n (Nat.le_trans hn hE'))
      rw [ev_ap, ev_c1, ev_a1, e]
      cases n with
      | zero =>
        have x0 : I ratR w l (fun g => ratR.mul (CellPick.be (M + 7) g) (X 0 g)) = mu1 w l M := I_cg ratR w l _ _ (fun g => by
          rw [show X 0 g = ratR.one from ChiExp.ch0 _, ratR.mul_comm, ratR.one_mul])
        rw [x0, δ1]
        refine TripleE.le_of_eq' ratR ratO _ _ ?_
        generalize mu1 w l M = z
        lib_ring
      | succ m =>
        rw [δ0' (m + 1) 0 (Nat.zero_lt_succ m)]
        refine ratO.le_trans _ _ _ (pos1 w l D hx M E hD (m + 1) hn) (TripleE.le_of_eq' ratR ratO _ _ ?_)
        generalize mu1 w l M = z
        generalize I ratR w l (fun g => ratR.mul (CellPick.be (M + 7) g) (X (m + 1) g)) = y
        lib_ring

/-- n links with the constant weight -/
def Mn : (n : Nat) → List (Q × Cf ratR n)
  | 0 => [(ratR.one, ())]
  | n + 1 => tx (c1 w l (mu1 w l M)) (Mn n)

theorem ev_Mn : ∀ (n : Nat) (f : Cf ratR n → Q), ev (Mn w l M n) f = ratR.mul (pk (mu1 w l M) n) (I ratR (wn w n) (ln l n) f)
  | 0, f => by
    show ratR.add (ratR.mul ratR.one (f ())) ratR.zero = ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (f ())) ratR.zero)
    generalize f () = x
    lib_ring
  | n + 1, f => by
    refine (ev_tx _ _ f).trans ((ev_c1 w l _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (ratR.mul (pk (mu1 w l M) (n + 1))) (I_pr ratR w l (wn w n) (ln l n) f).symm)
    rw [I_cg ratR w l _ (fun x => ratR.mul (pk (mu1 w l M) n) (I ratR (wn w n) (ln l n) (fun y => f (x, y)))) (fun x => ev_Mn n (fun y => f (x, y))), I_c]
    show _ = ratR.mul (ratR.mul (mu1 w l M) (pk (mu1 w l M) n)) _
    exact (ratR.mul_assoc _ _ _).symm

variable (a : Nat) (hE : a + a ≤ E)

include w1 w0 hq hx hD hE in
/-- **n links** -/
theorem df : ∀ n i : Nat, Ps w l a n (An w l (fun _ => CellPick.be (M + 7)) n i ++ sb (Mn w l M n))
  | 0, _ => fun d _ => by
    rw [ev_ap, ev_sb]
    refine TripleE.le_of_eq' ratR ratO _ _ ?_
    show ratR.zero = ratR.add (ev [(ratR.one, ())] _) (ratR.neg (ev [(ratR.one, ())] _))
    generalize ev [(ratR.one, ())] (au ratR (cfG ratR 0) (wn w 0) (ln l 0) d) = x
    lib_ring
  | n + 1, i => fun d hd => by
    have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f := fun f hf => hq f (pd_le E D (Nat.le_trans (by lib_nat_le) hD) f hf)
    have cub : ∀ i, CellCube.OneCub w l (fun _ => CellPick.be (M + 7)) E i := fun i => CellPick.pick w l D w1 hq hx (M + 2) E i hD
    obtain ⟨r1, r2⟩ := rps w l D w1 w0 hq hx M E hD
    have p1 := pos w l a E hE hqE w0 n _ _ r2 (An_ps w l a E hE hqE w0 (fun _ => CellPick.be (M + 7)) cub n (i + 1)) d hd
    have p2 := pos w l a E hE hqE w0 n _ _ r1 (df n (i + 1)) d hd
    rw [ev_tx, ev_ap, ev_c1] at p1
    rw [ev_tx, ev_c1] at p2
    rw [ev_ap, ev_sb]
    show ratO.le ratR.zero (ratR.add (ev (tx (a1 w l M) (An w l (fun _ => CellPick.be (M + 7)) n (i + 1))) _) (ratR.neg (ev (tx (c1 w l (mu1 w l M)) (Mn w l M n)) _)))
    rw [ev_tx, ev_tx, ev_c1]
    have s : I ratR w l (fun x => ev (An w l (fun _ => CellPick.be (M + 7)) n (i + 1) ++ sb (Mn w l M n)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y))) =
        ratR.add (I ratR w l (fun x => ev (An w l (fun _ => CellPick.be (M + 7)) n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y))))
          (ratR.mul (ratR.neg ratR.one) (I ratR w l (fun x => ev (Mn w l M n) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y))))) := by
      rw [← I_c, ← I_ad]
      refine I_cg ratR w l _ _ (fun x => ?_)
      rw [ev_ap, ev_sb]
      generalize ev (An w l (fun _ => CellPick.be (M + 7)) n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y)) = u
      generalize ev (Mn w l M n) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y)) = v
      lib_ring
    rw [s] at p2
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p1 p2) ?_
    generalize I ratR w l (fun x => ev (An w l (fun _ => CellPick.be (M + 7)) n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y))) = u
    generalize I ratR w l (fun x => ev (Mn w l M n) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y))) = v
    generalize ev (a1 w l M) (fun x => ev (An w l (fun _ => CellPick.be (M + 7)) n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y))) = t
    generalize mu1 w l M = m
    lib_ring

include hq hD hE in
/-- the integral of an autocorrelation -/
theorem au_I (n : Nat) (d : Cf ratR n → Q) (hd : PN a n d) :
    I ratR (wn w n) (ln l n) (au ratR (cfG ratR n) (wn w n) (ln l n) d) = ratR.mul (I ratR (wn w n) (ln l n) d) (I ratR (wn w n) (ln l n) d) := by
  have r := (conf w l D hq n d (pn_le a D (Nat.le_trans (Nat.le_trans (Nat.le_add_left a a) hE) (Nat.le_trans (by lib_nat_le) hD)) n d hd)).1
  refine (I_sw ratR (wn w n) (ln l n) (fun g u => ratR.mul (d ((cfG ratR n).mu g u)) (d u))).trans ?_
  rw [← I_c]
  refine I_cg ratR _ _ _ _ (fun u => ?_)
  refine (I_cg ratR (wn w n) (ln l n) _ (fun g => ratR.mul (d u) (d ((cfG ratR n).mu g u))) (fun g => ratR.mul_comm _ _)).trans ((I_c ratR (wn w n) (ln l n) (d u) _).trans ?_)
  rw [r u, ratR.mul_comm]

include w1 w0 hq hx hD hE in
/-- **the weighted sum from below** -/
theorem low2 (n i : Nat) (d : Cf ratR n → Q) (hd : PN a n d) :
    ratO.le (ratR.mul (pk (mu1 w l M) n) (ratR.mul (I ratR (wn w n) (ln l n) d) (I ratR (wn w n) (ln l n) d)))
      (I ratR (wn w n) (ln l n) (fun g => ratR.mul (B M n i g) (au ratR (cfG ratR n) (wn w n) (ln l n) d g))) := by
  have p := df w l D w1 w0 hq hx M E hD a hE n i d hd
  rw [ev_ap, ev_sb, ev_An, ev_Mn, au_I w l D hq M E hD a hE n d hd] at p
  exact of_cert ratR ratO _ _ _ p rfl

end

end WeightLow

#print axioms WeightLow.pos1
#print axioms WeightLow.rps
#print axioms WeightLow.ev_Mn
#print axioms WeightLow.df
#print axioms WeightLow.au_I
#print axioms WeightLow.low2
