/-
  ym/UnNa — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 28): from the additive error of ym/NaProd to the
  factor asked in ym/MeasLoss.
    nr1        Na for g f with e ≤ δ Σ_A g f gives Nr for f, the weight g w on A and the weight c g w' on B, c (1 + δ) = 1, with any factor
               σ' with σ (1 + δ) ≤ σ' (1 − δ)
    pow_lo     v ≤ V and W₀ ≤ Σ_A g give v (v W₀)^k ≤ V^(k)
    Ns         the four families of functions in MeasLoss.Un, multiplied by g, satisfy Na
    un_na      **Ns with an error e ≤ δ (v W₀)^(2 n + 2) gives MeasLoss.Un**
  v may be very small: it does not appear in the factor σ', only in how fine the grid has to be.  Ns is not proved here for the kernel of a slice.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.NaProd
import ym.SmallCo
import ym.BallMass
import ym.ConcHalf

namespace UnNa

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open CellLoss (pow)
open CubeMono (I I_cg I_c I_mo I_nn)
open LargeCut (ws)
open MeasLoss (Nr Un ml)
open NaProd (Na)

section
variable {A B : Type} (w : A → Q) (l : List A) (V : A → A → Q) (g : A → Q) (w' : B → Q) (l' : List B) (φ : B → A)

/-- the weight on B -/
def wc (c : Q) (y : B) : Q := ratR.mul c (ratR.mul (g (φ y)) (w' y))

theorem I_ws (f : A → Q) : I ratR (ws ratR w g) l f = I ratR w l (fun x => ratR.mul (g x) (f x)) := by
  unfold CubeMono.I
  exact CellLoss.sm_cg ratR _ _ (fun x => by
    show ratR.mul (ratR.mul (g x) (w x)) (f x) = ratR.mul (w x) (ratR.mul (g x) (f x))
    lib_ring) l

theorem I_wc (c : Q) (f : A → Q) : I ratR (wc g w' φ c) l' (fun y => f (φ y)) = ratR.mul c (I ratR w' l' (fun y => ratR.mul (g (φ y)) (f (φ y)))) := by
  rw [← I_c]
  unfold CubeMono.I
  exact CellLoss.sm_cg ratR _ _ (fun x => by
    show ratR.mul (ratR.mul c (ratR.mul (g (φ x)) (w' x))) (f (φ x)) = ratR.mul (w' x) (ratR.mul c (ratR.mul (g (φ x)) (f (φ x))))
    lib_ring) l'

/-- **one function** -/
theorem nr1 (σ e δ c σ' : Q) (f : A → Q) (h : Na w l w' l' φ σ e (fun x => ratR.mul (g x) (f x))) (he : ratO.le e (ratR.mul δ (I ratR w l (fun x => ratR.mul (g x) (f x)))))
    (hc : ratR.mul c (ratR.add ratR.one δ) = ratR.one) (c0 : ratO.le ratR.zero c) (d1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ)))
    (hσ : ratO.le (ratR.mul σ (ratR.add ratR.one δ)) (ratR.mul σ' (ratR.add ratR.one (ratR.neg δ)))) (w0' : ∀ y, ratO.le ratR.zero (w' y)) (g0 : ∀ x, ratO.le ratR.zero (g x))
    (f0 : ∀ x, ratO.le ratR.zero (f x)) : Nr (ws ratR w g) l (wc g w' φ c) l' φ σ' f := by
  unfold MeasLoss.Nr
  rw [I_ws, I_wc]
  have b0 := I_nn ratR ratO w' l' w0' (fun y => ratR.mul (g (φ y)) (f (φ y))) (fun y => ratO.mul_nonneg _ _ (g0 _) (f0 _))
  have h1 := to_sub ratR ratO _ _ h.1
  have h2 := to_sub ratR ratO _ _ h.2
  have he' := to_sub ratR ratO _ _ he
  generalize I ratR w l (fun x => ratR.mul (g x) (f x)) = a at h1 h2 he' ⊢
  generalize I ratR w' l' (fun y => ratR.mul (g (φ y)) (f (φ y))) = b at h1 h2 b0 ⊢
  constructor
  · have k := ratO.mul_nonneg _ _ c0 (nn_add ratR ratO _ _ h1 he')
    have e1 : ratR.mul c (ratR.add (ratR.add (ratR.add a e) (ratR.neg b)) (ratR.add (ratR.mul δ a) (ratR.neg e))) =
        ratR.add (ratR.mul (ratR.mul c (ratR.add ratR.one δ)) a) (ratR.neg (ratR.mul c b)) := by lib_ring
    have k' := (show ratO.le ratR.zero (ratR.mul c (ratR.add (ratR.add (ratR.add a e) (ratR.neg b)) (ratR.add (ratR.mul δ a) (ratR.neg e)))) from k)
    rw [e1, hc] at k'
    exact of_cert ratR ratO _ _ _ k' (by lib_ring)
  · refine B3Box.cancelN ratR ratO (ratR.add ratR.one (ratR.neg δ)) _ _ d1 ?_
    have k1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 b0) (to_sub ratR ratO _ _ hσ)
    have e1 : ratR.mul σ b = ratR.mul (ratR.mul (ratR.mul c (ratR.add ratR.one δ)) σ) b := by
      rw [hc]
      lib_ring
    have k2 : ratO.le ratR.zero (ratR.add (ratR.add (ratR.mul σ b) e) (ratR.neg a)) := h2
    rw [e1] at k2
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k1 k2) he') (by lib_ring)

variable (w0 : ∀ z, ratO.le ratR.zero (w z)) (g0 : ∀ z, ratO.le ratR.zero (g z)) (v W0 : Q) (v0 : ratO.le ratR.zero v) (vV : ∀ x y, ratO.le v (V x y)) (nW : ratO.le ratR.zero W0)
  (hW : ratO.le W0 (I ratR w l g))

include w0 g0 hW in
/-- a function which is at least a -/
theorem cst (a : Q) (a0 : ratO.le ratR.zero a) (f : A → Q) (h : ∀ x, ratO.le a (f x)) : ratO.le (ratR.mul a W0) (I ratR (ws ratR w g) l f) := by
  refine ratO.le_trans _ _ _ (ml _ _ _ a0 hW) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ (I ratR (ws ratR w g) l (fun _ => a)) ?_)
    (I_mo ratR ratO _ l (fun z => ratO.mul_nonneg _ _ (g0 z) (w0 z)) _ _ h))
  rw [I_ws, ← I_c]
  exact I_cg ratR w l _ _ (fun x => ratR.mul_comm _ _)

theorem pw0 (u : Q) (u0 : ratO.le ratR.zero u) : ∀ n, ratO.le ratR.zero (PolyCut.pw ratR u n)
  | 0 => LimLe.one_pos.1
  | n + 1 => ratO.mul_nonneg _ _ u0 (pw0 u u0 n)

theorem pw1 (u : Q) (u0 : ratO.le ratR.zero u) (u1 : ratO.le u ratR.one) : ∀ n, ratO.le (PolyCut.pw ratR u n) ratR.one
  | 0 => ratO.le_refl _
  | n + 1 => ratO.le_trans _ _ _ (ml _ _ _ u0 (pw1 u u0 u1 n)) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ u1) (by lib_ring))

theorem pw_an (u : Q) (u0 : ratO.le ratR.zero u) (u1 : ratO.le u ratR.one) (m n : Nat) (h : m ≤ n) : ratO.le (PolyCut.pw ratR u n) (PolyCut.pw ratR u m) := by
  obtain ⟨i, hi⟩ := ConcHalf.le_ex m n h
  rw [hi, BallMass.pw_ad]
  exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (pw0 u u0 m) (to_sub ratR ratO _ _ (pw1 u u0 u1 i))) (by lib_ring)

include w0 g0 hW v0 vV nW in
/-- **the powers from below** -/
theorem pow_lo : ∀ k x y, ratO.le (ratR.mul v (PolyCut.pw ratR (ratR.mul v W0) k)) (pow ratR (ws ratR w g) V l k x y)
  | 0, x, y => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul v ratR.one = v
      lib_ring)) (vV x y)
  | k + 1, x, y => by
    have p0 := ratO.mul_nonneg _ _ v0 (pw0 _ (ratO.mul_nonneg _ _ v0 nW) k)
    have h : ∀ z, ratO.le (ratR.mul v (ratR.mul v (PolyCut.pw ratR (ratR.mul v W0) k))) (ratR.mul (V x z) (pow ratR (ws ratR w g) V l k z y)) := fun z =>
      ratO.le_trans _ _ _ (ml _ _ _ v0 (pow_lo k z y))
        (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ p0 (pow_lo k z y)) (to_sub ratR ratO _ _ (vV x z))) (by lib_ring))
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (cst w l g w0 g0 W0 hW _ (ratO.mul_nonneg _ _ v0 p0) _ h)
    show ratR.mul v (ratR.mul (ratR.mul v W0) (PolyCut.pw ratR (ratR.mul v W0) k)) = _
    lib_ring

/-- the comparison with an additive error for the functions which are used -/
structure Ns (σ e : Q) (n : Nat) : Prop where
  st : ∀ k p q, k < n → Na w l w' l' φ σ e (fun z => ratR.mul (g z) (ratR.mul (V p z) (pow ratR (ws ratR w g) V l k z q)))
  di : Na w l w' l' φ σ e (fun p => ratR.mul (g p) (pow ratR (ws ratR w g) V l n p p))
  sq : ∀ p, Na w l w' l' φ σ e (fun q => ratR.mul (g q) (ratR.mul (pow ratR (ws ratR w g) V l n p q) (pow ratR (ws ratR w g) V l n p q)))
  so : Na w l w' l' φ σ e (fun p => ratR.mul (g p) (I ratR (ws ratR w g) l (fun q => ratR.mul (pow ratR (ws ratR w g) V l n p q) (pow ratR (ws ratR w g) V l n p q))))

include w0 g0 hW v0 vV nW in
/-- **the factor** -/
theorem un_na (σ e δ c σ' : Q) (n : Nat) (h : Ns w l V g w' l' φ σ e n) (uv : ratO.le (ratR.mul v W0) v) (u1 : ratO.le (ratR.mul v W0) ratR.one) (δ0 : ratO.le ratR.zero δ)
    (he : ratO.le e (ratR.mul δ (PolyCut.pw ratR (ratR.mul v W0) ((n + 1) + (n + 1)))))
    (hc : ratR.mul c (ratR.add ratR.one δ) = ratR.one) (c0 : ratO.le ratR.zero c) (d1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ)))
    (hσ : ratO.le (ratR.mul σ (ratR.add ratR.one δ)) (ratR.mul σ' (ratR.add ratR.one (ratR.neg δ)))) (w0' : ∀ y, ratO.le ratR.zero (w' y)) :
    Un (ws ratR w g) l V (wc g w' φ c) l' φ σ' n := by
  have wg0 : ∀ z, ratO.le ratR.zero (ws ratR w g z) := fun z => ratO.mul_nonneg _ _ (g0 z) (w0 z)
  have V0 : ∀ x y, ratO.le ratR.zero (V x y) := fun x y => ratO.le_trans _ _ _ v0 (vV x y)
  have P0 := TruncGo.pow_nn (ws ratR w g) l wg0 V V0
  have u0 := ratO.mul_nonneg _ _ v0 nW
  have p0 := fun k => pw0 _ u0 k
  have lo := pow_lo w l V g w0 g0 v W0 v0 vV nW hW
  have key : ∀ f : A → Q, (∀ x, ratO.le ratR.zero (f x)) → Na w l w' l' φ σ e (fun x => ratR.mul (g x) (f x)) →
      ratO.le (PolyCut.pw ratR (ratR.mul v W0) ((n + 1) + (n + 1))) (I ratR (ws ratR w g) l f) → Nr (ws ratR w g) l (wc g w' φ c) l' φ σ' f := fun f f0 a b => by
    rw [I_ws] at b
    exact nr1 w l g w' l' φ σ e δ c σ' f a (ratO.le_trans _ _ _ he (ml _ _ _ δ0 b)) hc c0 d1 hσ w0' g0 f0
  -- v u^k is at least u^(k+1)
  have st : ∀ k, ratO.le (PolyCut.pw ratR (ratR.mul v W0) (k + 1)) (ratR.mul v (PolyCut.pw ratR (ratR.mul v W0) k)) := fun k =>
    of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (p0 k) (to_sub ratR ratO _ _ uv)) (by
      show ratR.add (ratR.mul v (PolyCut.pw ratR (ratR.mul v W0) k)) (ratR.neg (ratR.mul (ratR.mul v W0) (PolyCut.pw ratR (ratR.mul v W0) k))) = ratR.mul _ _
      lib_ring)
  have a0 := ratO.mul_nonneg _ _ v0 (p0 n)
  have sqr : ∀ p q, ratO.le (ratR.mul (ratR.mul v (PolyCut.pw ratR (ratR.mul v W0) n)) (ratR.mul v (PolyCut.pw ratR (ratR.mul v W0) n)))
      (ratR.mul (pow ratR (ws ratR w g) V l n p q) (pow ratR (ws ratR w g) V l n p q)) := fun p q => MeasLoss.sqm _ _ a0 (lo n p q)
  have dbl : PolyCut.pw ratR (ratR.mul v W0) ((n + 1) + (n + 1)) =
      ratR.mul (ratR.mul (ratR.mul v W0) (PolyCut.pw ratR (ratR.mul v W0) n)) (ratR.mul (ratR.mul v W0) (PolyCut.pw ratR (ratR.mul v W0) n)) := BallMass.pw_ad _ _ _
  refine ⟨fun k p q hk => key _ (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P0 k z q)) (h.st k p q hk) ?_, key _ (fun p => P0 n p p) h.di ?_,
    fun p => key _ (fun q => ratO.mul_nonneg _ _ (P0 n p q) (P0 n p q)) (h.sq p) ?_,
    key _ (fun p => I_nn ratR ratO _ l wg0 _ (fun q => ratO.mul_nonneg _ _ (P0 n p q) (P0 n p q))) h.so ?_⟩
  · have a := lo (k + 1) p q
    have i : k + 1 + 1 ≤ (n + 1) + (n + 1) := Nat.add_le_add (Nat.le_succ_of_le hk) (Nat.succ_le_succ (Nat.zero_le n))
    exact ratO.le_trans _ _ _ (pw_an _ u0 u1 _ _ i) (ratO.le_trans _ _ _ (st (k + 1)) a)
  · refine ratO.le_trans _ _ _ (pw_an _ u0 u1 (n + 1) _ (Nat.le_add_right _ _)) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (cst w l g w0 g0 W0 hW _ a0 _ (fun p => lo n p p)))
    show ratR.mul (ratR.mul v W0) (PolyCut.pw ratR (ratR.mul v W0) n) = _
    lib_ring
  · refine ratO.le_trans _ _ _ ?_ (cst w l g w0 g0 W0 hW _ (ratO.mul_nonneg _ _ a0 a0) _ (fun q => sqr p q))
    rw [dbl]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ u0 (p0 n)) (p0 n)) (to_sub ratR ratO _ _ uv)) ?_
    lib_ring
  · refine ratO.le_trans _ _ _ ?_ (cst w l g w0 g0 W0 hW _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ a0 a0) nW) _ (fun p => cst w l g w0 g0 W0 hW _ (ratO.mul_nonneg _ _ a0 a0) _ (fun q => sqr p q)))
    rw [dbl]
    exact R2aAbs.leq ratR ratO _ _ (by lib_ring)
end

end UnNa
#print axioms UnNa.I_ws
#print axioms UnNa.I_wc
#print axioms UnNa.nr1
#print axioms UnNa.cst
#print axioms UnNa.pw0
#print axioms UnNa.pw1
#print axioms UnNa.pw_an
#print axioms UnNa.pow_lo
#print axioms UnNa.un_na
