/-
  ym/VLrVar — T45, G78m 6f-A′-2c: the variance window V/A ∈ [1/w, 1/w + 1/2] (w = Q⁻² − 1) for A = Σ Q^(c²), V = Σ c² Q^(c²) over |c| ≤ n + 2,
  from the exact Laurent moments of VMomBd and the one-variable certificates of VLrVarC.  s = 1/Q − 1, r = 1 + s, 9s ≤ 1, 10·Q^((n+1)²) ≤ s³:
    up     2w·V ≤ (2 + w)·A
    lo     A ≤ w·V
  Lean 4 core only, no axioms.
-/
import ym.VLrVarC
import ym.VMomBd
import ym.DiagRho

namespace VLrVar

open YMChain LinkIntegral SU2Char VSosP VLrVarC VMomBd
open LibRing hiding P

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def ev (s : R) (p : P) : R := eval K (asg K [K.zero, s]) (toE p)
def rp : P := .add (.c 1) .w
def wp : P := .add (.mul (.c 2) .w) (.mul .w .w)
def a1 : P := .add (.pw rp 2) (.c 1)
def b1 : P := .add (.add (.pw rp 4) (.pw rp 2)) (.c 1)
def W1 : P := .pw wp 2
def W2 : P := .pw (.mul wp a1) 2
def W3 : P := .pw (.mul wp b1) 2
def g9 : P := .add (.c 1) (.mul rp (.add (.c 1) (.mul rp (.add (.c 1) (.mul rp (.add (.c 1) (.mul rp (.add (.c 1) (.mul rp (.add (.c 1)
  (.mul rp (.add (.c 1) (.mul rp (.add (.c 1) (.mul rp (.c 1))))))))))))))))

set_option maxRecDepth 100000 in
theorem kU : RingD.check (toE (.mul (.mul (.c 5) (.mul W1 (.mul W2 W3))) (.add (.c 2) wp)))
    (.add (.mul (toE wp) (.add (.sub (toE (.mul (.mul (.c 30) (.mul (.pw rp 2) (.mul W2 W3))) .w))
        (toE (.mul (.mul (.c 12) (.mul (.pw rp 4) (.mul W1 W3))) (.mul wp a1)))) (toE (.mul (.mul (.c 2) (.mul (.pw rp 6) (.mul W1 W2))) (.mul .w g9)))))
      (.mul (toE (.mul (.pw wp 5) (.pw .w 3))) eF)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem kL : RingD.check (.mul (toE wp) (.sub (toE (.mul (.mul (.c 8) (.mul (.pw rp 2) W2)) .w)) (toE (.mul (.mul (.c 2) (.mul (.pw rp 4) W1)) (.mul wp a1)))))
    (.add (toE (.mul (.c 3) (.mul W1 W2))) (.mul (toE (.mul (.pw wp 3) (.pw .w 2))) eH)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem kB : RingD.check eB (.sub (.const 40) (toE (.mul (.pw rp 8) (.pw b1 2)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA : RingD.check eA (.sub (.const 5) (toE (.pw a1 2))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kC : RingD.check eC (.sub (.const 2) (toE (.pw rp 3))) = true := by decide +kernel

section bounds
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (s : R) (hs : O.le K.zero s) (hs9 : O.le (K.mul (cN K 9) s) K.one)

include h1 hs hs9 in
theorem dom : Dom K O (asg K [K.zero, s]) := by
  refine ⟨h1, O.le_refl _, hs, ?_, hs9⟩
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (B2Box.cN_nn K O h1 5)
  show K.mul (cN K 4) (K.mul K.zero s) = K.zero
  lib_ring

include h1 h10 hs hs9 in
/-- e ≥ c from a certificate -/
theorem ge_of (m c : Nat) (e : E) (p : P) (h : RingD.check (.mul (.const (Int.ofNat (m + 1))) (.sub e (.const (Int.ofNat c)))) (toE p) = true) :
    O.le (cN K c) (eval K (asg K [K.zero, s]) e) := by
  have i := RingD.sound K (asg K [K.zero, s]) _ _ h
  have n := nn K O _ (dom K O h1 s hs hs9) p
  rw [← i] at n
  have n' : O.le K.zero (K.mul (LibRing.castN K (m + 1)) (K.add (eval K (asg K [K.zero, s]) e) (K.neg (LibRing.castN K c)))) := n
  rw [castN_eq, castN_eq] at n'
  exact VThetaLo.le_of_sub_nn K O _ _ (B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 m) n')

include h1 h10 hs hs9 in
theorem nums : O.le (cN K 100) (eval K (asg K [K.zero, s]) eF) ∧ O.le (cN K 20) (eval K (asg K [K.zero, s]) eH)
    ∧ O.le (K.mul (ev K s (.pw rp 8)) (ev K s (.pw b1 2))) (cN K 40) ∧ O.le (ev K s (.pw a1 2)) (cN K 5) ∧ O.le (ev K s (.pw rp 3)) (cN K 2) := by
  have q : ∀ (c : Nat) (e : E) (p : P), RingD.check e (.sub (.const (Int.ofNat c)) (toE p)) = true → O.le (cN K 0) (eval K (asg K [K.zero, s]) e) →
      O.le (ev K s p) (cN K c) := by
    intro c e p h h0
    rw [RingD.sound K (asg K [K.zero, s]) _ _ h] at h0
    have h0' : O.le K.zero (K.add (LibRing.castN K c) (K.neg (ev K s p))) := h0
    rw [castN_eq] at h0'
    exact VThetaLo.le_of_sub_nn K O _ _ h0'
  exact ⟨ge_of K O h1 h10 s hs hs9 _ _ _ _ cF, ge_of K O h1 h10 s hs hs9 _ _ _ _ cH, q 40 _ _ kB (ge_of K O h1 h10 s hs hs9 _ _ _ _ cB),
    q 5 _ _ kA (ge_of K O h1 h10 s hs hs9 _ _ _ _ cA), q 2 _ _ kC (ge_of K O h1 h10 s hs hs9 _ _ _ _ cC)⟩

end bounds

section main
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (s : R) (hs : YMChain.Pos K O s) (hs9 : O.le (K.mul (cN K 9) s) K.one)

theorem ev_add (p q : P) : ev K s (.add p q) = K.add (ev K s p) (ev K s q) := rfl
theorem ev_mul (p q : P) : ev K s (.mul p q) = K.mul (ev K s p) (ev K s q) := rfl
theorem ev_c (k : Nat) : ev K s (.c k) = cN K k := castN_eq K k
theorem ev_w : ev K s .w = s := rfl

include h1 h10 hs hs9 in
theorem pos_rp : YMChain.Pos K O (ev K s rp) := by
  have e : ev K s rp = K.add s K.one := by
    show K.add (K.add K.one K.zero) s = _
    lib_ring
  rw [e]
  exact ⟨HeatGoodL.add_nn K O _ _ hs.1 h1, DiagRho.add_ne K O s K.one hs.1 h1 h10⟩

include h1 h10 hs hs9 in
theorem pos_wp : YMChain.Pos K O (ev K s wp) := by
  have e : ev K s wp = K.add (K.mul s s) (K.mul (cN K 2) s) := by
    show K.add (K.mul (LibRing.castN K 2) s) (K.mul s s) = _
    rw [castN_eq]
    exact K.add_comm _ _
  have p2 := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 1) hs
  have s2 := O.mul_nonneg _ _ hs.1 hs.1
  rw [e]
  exact ⟨HeatGoodL.add_nn K O _ _ s2 p2.1, DiagRho.add_ne K O _ _ s2 p2.1 p2.2⟩

include h1 h10 hs hs9 in
theorem pos_a1 : YMChain.Pos K O (ev K s a1) := by
  have n := nn K O _ (dom K O h1 s hs.1 hs9) (.pw rp 2)
  have e : ev K s a1 = K.add (ev K s (.pw rp 2)) K.one := by
    show K.add _ (K.add K.one K.zero) = _
    rw [DetChain.add_zero']
    rfl
  rw [e]
  exact ⟨HeatGoodL.add_nn K O _ _ n h1, DiagRho.add_ne K O _ _ n h1 h10⟩

include h1 h10 hs hs9 in
theorem pos_b1 : YMChain.Pos K O (ev K s b1) := by
  have n := nn K O _ (dom K O h1 s hs.1 hs9) (.add (.pw rp 4) (.pw rp 2))
  have e : ev K s b1 = K.add (ev K s (.add (.pw rp 4) (.pw rp 2))) K.one := by
    show K.add _ (K.add K.one K.zero) = _
    rw [DetChain.add_zero']
    rfl
  rw [e]
  exact ⟨HeatGoodL.add_nn K O _ _ n h1, DiagRho.add_ne K O _ _ n h1 h10⟩

theorem pw2 (p : P) : ev K s (.pw p 2) = K.mul (ev K s p) (ev K s p) := by
  show K.mul (K.mul K.one (ev K s p)) (ev K s p) = _
  rw [K.one_mul]

include h1 h10 hs hs9 in
/-- **2w·V ≤ (2 + w)·A** from the moment inequality -/
theorem up_core (A V e1 e2 e3 g : R) (hA : O.le K.one A) (hg : O.le (K.mul (cN K 10) g) (K.mul (K.mul s s) s))
    (he1 : O.le e1 K.zero) (he2 : O.le (K.neg (K.mul (cN K 2) g)) e2) (he3 : O.le e3 K.zero) (hg0 : O.le K.zero g)
    (H : O.le (K.mul (K.mul (cN K 10) (K.mul (ev K s W1) (K.mul (ev K s W2) (ev K s W3)))) V)
      (K.add (K.add (K.mul (K.mul (cN K 30) (K.mul (ev K s (.pw rp 2)) (K.mul (ev K s W2) (ev K s W3)))) (K.add (K.mul s A) (K.mul (ev K s rp) e1)))
        (K.neg (K.mul (K.mul (cN K 12) (K.mul (ev K s (.pw rp 4)) (K.mul (ev K s W1) (ev K s W3)))) (K.add (K.mul (K.mul (ev K s wp) (ev K s a1)) A) (K.mul (ev K s (.pw rp 4)) e2)))))
        (K.mul (K.mul (cN K 2) (K.mul (ev K s (.pw rp 6)) (K.mul (ev K s W1) (ev K s W2)))) (K.add (K.mul (K.mul s (ev K s g9)) A) (K.mul (ev K s (.pw rp 9)) e3))))) :
    O.le (K.mul (cN K 2) (K.mul (ev K s wp) V)) (K.mul (K.add (cN K 2) (ev K s wp)) A) := by
  have n : ∀ p : P, O.le K.zero (ev K s p) := fun p => nn K O _ (dom K O h1 s hs.1 hs9) p
  have nu := nums K O h1 h10 s hs.1 hs9
  have pw0 := pos_wp K O h1 h10 s hs hs9
  have pa := pos_a1 K O h1 h10 s hs hs9
  have pb := pos_b1 K O h1 h10 s hs hs9
  have e1' : ev K s W1 = K.mul (ev K s wp) (ev K s wp) := pw2 K s wp
  have e2' : ev K s W2 = K.mul (K.mul (ev K s wp) (ev K s a1)) (K.mul (ev K s wp) (ev K s a1)) := pw2 K s (.mul wp a1)
  have e3' : ev K s W3 = K.mul (K.mul (ev K s wp) (ev K s b1)) (K.mul (ev K s wp) (ev K s b1)) := pw2 K s (.mul wp b1)
  have i : K.mul (K.mul (cN K 5) (K.mul (ev K s W1) (K.mul (ev K s W2) (ev K s W3)))) (K.add (cN K 2) (ev K s wp))
      = K.add (K.mul (ev K s wp) (K.add (K.add (K.mul (K.mul (cN K 30) (K.mul (ev K s (.pw rp 2)) (K.mul (ev K s W2) (ev K s W3)))) s)
          (K.neg (K.mul (K.mul (cN K 12) (K.mul (ev K s (.pw rp 4)) (K.mul (ev K s W1) (ev K s W3)))) (K.mul (ev K s wp) (ev K s a1)))))
          (K.mul (K.mul (cN K 2) (K.mul (ev K s (.pw rp 6)) (K.mul (ev K s W1) (ev K s W2)))) (K.mul s (ev K s g9)))))
        (K.mul (K.mul (ev K s (.pw wp 5)) (ev K s (.pw .w 3))) (eval K (asg K [K.zero, s]) eF)) := by
    rw [← castN_eq K 5, ← castN_eq K 2, ← castN_eq K 30, ← castN_eq K 12]
    exact RingD.sound K (asg K [K.zero, s]) _ _ kU
  have s3 : ev K s (.pw .w 3) = K.mul (K.mul s s) s := by
    show K.mul (K.mul (K.mul K.one s) s) s = _
    rw [K.one_mul]
  have w5 : ev K s (.pw wp 5) = K.mul (K.mul (K.mul (K.mul (ev K s wp) (ev K s wp)) (ev K s wp)) (ev K s wp)) (ev K s wp) := by
    show K.mul (K.mul (K.mul (K.mul (K.mul K.one _) _) _) _) _ = _
    rw [K.one_mul]
    rfl
  have b2 : ev K s (.pw b1 2) = K.mul (ev K s b1) (ev K s b1) := pw2 K s b1
  have r8 : ev K s (.pw rp 8) = K.mul (ev K s (.pw rp 4)) (ev K s (.pw rp 4)) := by
    show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one _) _) _) _) _) _) _) _ = K.mul (K.mul (K.mul (K.mul (K.mul K.one _) _) _) _) (K.mul (K.mul (K.mul (K.mul K.one _) _) _) _)
    generalize eval K (asg K [K.zero, s]) (toE rp) = r
    lib_ring
  have pW := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ pw0 pw0) (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ pw0 pa) (B2Box.pos_mul K O _ _ pw0 pa)) (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ pw0 pb) (B2Box.pos_mul K O _ _ pw0 pb)))
  rw [← e1', ← e2', ← e3'] at pW
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 4) pW)
  show O.le K.zero (K.mul (K.mul (cN K 5) _) _)
  -- pieces
  have q1 := O.mul_nonneg _ _ pw0.1 (VHPart.le_sub K O _ _ H)
  have q2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pw0.1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 30) (O.mul_nonneg _ _ (n (.pw rp 2)) (O.mul_nonneg _ _ (n W2) (n W3)))) (n rp))) (VOneCut.nn_of_np K O _ he1)
  have q3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pw0.1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 12) (O.mul_nonneg _ _ (n (.pw rp 4)) (O.mul_nonneg _ _ (n W1) (n W3)))) (n (.pw rp 4)))) (VHPart.le_sub K O _ _ he2)
  have q4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pw0.1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (O.mul_nonneg _ _ (n (.pw rp 6)) (O.mul_nonneg _ _ (n W1) (n W2)))) (n (.pw rp 9)))) (VOneCut.nn_of_np K O _ he3)
  have F0 := O.le_trans _ _ _ (B2Box.cN_nn K O h1 100) nu.1
  have s30 : O.le K.zero (K.mul (K.mul s s) s) := O.mul_nonneg _ _ (O.mul_nonneg _ _ hs.1 hs.1) hs.1
  have w50 : O.le K.zero (ev K s (.pw wp 5)) := n (.pw wp 5)
  have q5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w50 s30) (O.mul_nonneg _ _ F0 (VHPart.le_sub K O _ _ hA))
  have q6 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w50 s30) (VHPart.le_sub K O _ _ nu.1)
  have q7 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ w50 (B2Box.cN_nn K O h1 24)) hg0) (VHPart.le_sub K O _ _ nu.2.2.1)
  have q8 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w50 (B2Box.cN_nn K O h1 96)) (VHPart.le_sub K O _ _ hg)
  have q9 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w50 (B2Box.cN_nn K O h1 4)) s30
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q1 q2) (HeatGoodL.add_nn K O _ _ q3 q4))
    (HeatGoodL.add_nn K O _ _ q5 q6)) (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q7 q8) q9)) (R2aAbs.leq K O _ _ ?_)
  have split : K.mul (K.mul (cN K 5) (K.mul (ev K s W1) (K.mul (ev K s W2) (ev K s W3)))) (K.add (K.mul (K.add (cN K 2) (ev K s wp)) A) (K.neg (K.mul (cN K 2) (K.mul (ev K s wp) V))))
      = K.add (K.mul (K.mul (K.mul (cN K 5) (K.mul (ev K s W1) (K.mul (ev K s W2) (ev K s W3)))) (K.add (cN K 2) (ev K s wp))) A)
        (K.neg (K.mul (ev K s wp) (K.mul (K.mul (K.mul (cN K 5) (cN K 2)) (K.mul (ev K s W1) (K.mul (ev K s W2) (ev K s W3)))) V))) := by
    generalize K.mul (ev K s W1) (K.mul (ev K s W2) (ev K s W3)) = W
    generalize cN K 5 = c5
    generalize cN K 2 = c2
    generalize ev K s wp = w
    lib_ring
  have c10 : K.mul (cN K 5) (cN K 2) = cN K 10 := (SU2CharExp.cN_mul K 5 2).symm
  rw [split, i, c10]
  have c24 : cN K 24 = K.mul (cN K 12) (cN K 2) := SU2CharExp.cN_mul K 12 2
  have c960 : K.mul (cN K 96) (cN K 10) = K.mul (K.mul (cN K 12) (cN K 2)) (cN K 40) := by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
  have c100 : cN K 100 = K.add (cN K 96) (cN K 4) := SU2Char.cN_add K 96 4
  -- the two g terms and the numeric terms, with atoms
  rw [s3, c24, c100, r8, b2]
  have m8 : K.mul (K.mul (ev K s (.pw wp 5)) (cN K 96)) (K.add (K.mul (K.mul s s) s) (K.neg (K.mul (cN K 10) g)))
      = K.add (K.mul (K.mul (ev K s (.pw wp 5)) (cN K 96)) (K.mul (K.mul s s) s)) (K.neg (K.mul (ev K s (.pw wp 5)) (K.mul (K.mul (K.mul (cN K 12) (cN K 2)) (cN K 40)) g))) := by
    rw [← c960]
    generalize ev K s (.pw wp 5) = x
    generalize cN K 96 = y
    generalize cN K 10 = z
    lib_ring
  rw [m8, w5, e1', e2', e3']
  generalize ev K s (.pw rp 2) = r2
  generalize ev K s (.pw rp 4) = r4
  generalize ev K s (.pw rp 6) = r6
  generalize ev K s (.pw rp 9) = r9
  generalize ev K s rp = r
  generalize ev K s wp = w
  generalize ev K s a1 = a
  generalize ev K s b1 = b
  generalize ev K s g9 = g9'
  generalize eval K (asg K [K.zero, s]) eF = F
  generalize cN K 30 = k30
  generalize cN K 12 = k12
  generalize cN K 2 = k2
  generalize cN K 40 = k40
  generalize cN K 96 = k96
  generalize cN K 4 = k4
  generalize cN K 10 = k10
  ring_z

include h1 h10 hs hs9 in
/-- **A ≤ w·V** -/
theorem lo_core (A V e1 e2 g : R) (hA : O.le K.one A) (hg : O.le (K.mul (cN K 10) g) (K.mul (K.mul s s) s))
    (he1 : O.le (K.neg g) e1) (he2 : O.le e2 K.zero) (hg0 : O.le K.zero g)
    (H : O.le (K.add (K.mul (K.mul (cN K 8) (K.mul (ev K s (.pw rp 2)) (ev K s W2))) (K.add (K.mul s A) (K.mul (ev K s rp) e1)))
        (K.neg (K.mul (K.mul (cN K 2) (K.mul (ev K s (.pw rp 4)) (ev K s W1))) (K.add (K.mul (K.mul (ev K s wp) (ev K s a1)) A) (K.mul (ev K s (.pw rp 4)) e2)))))
      (K.mul (K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2))) V)) :
    O.le A (K.mul (ev K s wp) V) := by
  have n : ∀ p : P, O.le K.zero (ev K s p) := fun p => nn K O _ (dom K O h1 s hs.1 hs9) p
  have nu := nums K O h1 h10 s hs.1 hs9
  have pw0 := pos_wp K O h1 h10 s hs hs9
  have pa := pos_a1 K O h1 h10 s hs hs9
  have e1' : ev K s W1 = K.mul (ev K s wp) (ev K s wp) := pw2 K s wp
  have e2' : ev K s W2 = K.mul (K.mul (ev K s wp) (ev K s a1)) (K.mul (ev K s wp) (ev K s a1)) := pw2 K s (.mul wp a1)
  have i : K.mul (ev K s wp) (K.add (K.mul (K.mul (cN K 8) (K.mul (ev K s (.pw rp 2)) (ev K s W2))) s)
        (K.neg (K.mul (K.mul (cN K 2) (K.mul (ev K s (.pw rp 4)) (ev K s W1))) (K.mul (ev K s wp) (ev K s a1)))))
      = K.add (K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2))) (K.mul (K.mul (ev K s (.pw wp 3)) (ev K s (.pw .w 2))) (eval K (asg K [K.zero, s]) eH)) := by
    rw [← castN_eq K 8, ← castN_eq K 2, ← castN_eq K 3]
    exact RingD.sound K (asg K [K.zero, s]) _ _ kL
  have s2 : ev K s (.pw .w 2) = K.mul s s := pw2 K s .w
  have w3 : ev K s (.pw wp 3) = K.mul (K.mul (ev K s wp) (ev K s wp)) (ev K s wp) := by
    show K.mul (K.mul (K.mul K.one _) _) _ = _
    rw [K.one_mul]
    rfl
  have a2 : ev K s (.pw a1 2) = K.mul (ev K s a1) (ev K s a1) := pw2 K s a1
  have r3 : ev K s (.pw rp 3) = K.mul (ev K s (.pw rp 2)) (ev K s rp) := rfl
  have pW := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ pw0 pw0) (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ pw0 pa) (B2Box.pos_mul K O _ _ pw0 pa))
  rw [← e1', ← e2'] at pW
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 2) pW)
  show O.le K.zero (K.mul (K.mul (cN K 3) _) _)
  have q1 := O.mul_nonneg _ _ pw0.1 (VHPart.le_sub K O _ _ H)
  have q2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pw0.1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (O.mul_nonneg _ _ (n (.pw rp 4)) (n W1))) (n (.pw rp 4)))) (VOneCut.nn_of_np K O _ he2)
  have q3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pw0.1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 8) (O.mul_nonneg _ _ (n (.pw rp 2)) (n W2))) (n rp))) (VHPart.le_sub K O _ _ he1)
  have H0 := O.le_trans _ _ _ (B2Box.cN_nn K O h1 20) nu.2.1
  have s20 := O.mul_nonneg _ _ hs.1 hs.1
  have w30 : O.le K.zero (ev K s (.pw wp 3)) := n (.pw wp 3)
  have q5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w30 s20) (O.mul_nonneg _ _ H0 (VHPart.le_sub K O _ _ hA))
  have q6 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w30 s20) (VHPart.le_sub K O _ _ nu.2.1)
  -- 8 r³ a² g ≤ 80 g ≤ 8 s³ ≤ 20 s²
  have ra : O.le (K.mul (ev K s (.pw rp 3)) (ev K s (.pw a1 2))) (K.mul (cN K 2) (cN K 5)) := by
    have x := O.mul_le_mul_right _ _ _ nu.2.2.2.2 (n (.pw a1 2))
    have y := O.mul_le_mul_right _ _ _ nu.2.2.2.1 (B2Box.cN_nn K O h1 2)
    rw [K.mul_comm (cN K 5)] at y
    exact O.le_trans _ _ _ x (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm _ _)) y)
  have q7 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ w30 (B2Box.cN_nn K O h1 8)) hg0) (VHPart.le_sub K O _ _ ra)
  have q8 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w30 (B2Box.cN_nn K O h1 8)) (VHPart.le_sub K O _ _ hg)
  have sl : O.le (K.mul s (K.mul s s)) (K.mul s s) := by
    have x1 : O.le s K.one := by
      refine O.le_trans _ _ _ ?_ hs9
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 8) hs.1) (R2aAbs.leq K O _ _ ?_)
      show _ = K.add (K.mul (K.add K.one (cN K 8)) s) (K.neg s)
      generalize cN K 8 = c
      lib_ring
    have x2 := O.mul_le_mul_right _ _ _ x1 s20
    rw [K.one_mul] at x2
    exact x2
  have q9 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w30 (B2Box.cN_nn K O h1 8)) (VHPart.le_sub K O _ _ sl)
  have q10 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w30 (B2Box.cN_nn K O h1 12)) s20
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q1 q2) q3)
    (HeatGoodL.add_nn K O _ _ q5 q6)) (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q7 q8) (HeatGoodL.add_nn K O _ _ q9 q10))) (R2aAbs.leq K O _ _ ?_)
  -- eliminate 3W₁W₂ through i
  have i' : K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2)) = K.add (K.mul (ev K s wp) (K.add (K.mul (K.mul (cN K 8) (K.mul (ev K s (.pw rp 2)) (ev K s W2))) s)
        (K.neg (K.mul (K.mul (cN K 2) (K.mul (ev K s (.pw rp 4)) (ev K s W1))) (K.mul (ev K s wp) (ev K s a1))))))
      (K.neg (K.mul (K.mul (ev K s (.pw wp 3)) (ev K s (.pw .w 2))) (eval K (asg K [K.zero, s]) eH))) := by
    rw [i]
    generalize K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2)) = x
    generalize K.mul (K.mul (ev K s (.pw wp 3)) (ev K s (.pw .w 2))) (eval K (asg K [K.zero, s]) eH) = y
    lib_ring
  have sp : K.mul (K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2))) (K.add (K.mul (ev K s wp) V) (K.neg A))
      = K.add (K.mul (ev K s wp) (K.mul (K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2))) V)) (K.neg (K.mul (K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2))) A)) := by
    generalize K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2)) = x
    generalize ev K s wp = w
    lib_ring
  rw [sp]
  have key : ∀ X, K.neg (K.mul (K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2))) X) = K.neg (K.mul (K.add (K.mul (ev K s wp) (K.add (K.mul (K.mul (cN K 8) (K.mul (ev K s (.pw rp 2)) (ev K s W2))) s)
        (K.neg (K.mul (K.mul (cN K 2) (K.mul (ev K s (.pw rp 4)) (ev K s W1))) (K.mul (ev K s wp) (ev K s a1))))))
      (K.neg (K.mul (K.mul (ev K s (.pw wp 3)) (ev K s (.pw .w 2))) (eval K (asg K [K.zero, s]) eH)))) X) := fun X => by rw [← i']
  rw [key A]
  generalize K.mul (K.mul (cN K 3) (K.mul (ev K s W1) (ev K s W2))) V = VV
  have c20 : cN K 20 = K.add (cN K 8) (cN K 12) := SU2Char.cN_add K 8 12
  have c25 : K.mul (cN K 2) (cN K 5) = cN K 10 := (SU2CharExp.cN_mul K 2 5).symm
  rw [c20, c25, s2, r3, a2, w3, e1', e2']
  generalize ev K s (.pw rp 2) = r2
  generalize ev K s (.pw rp 4) = r4
  generalize ev K s rp = r
  generalize ev K s wp = w
  generalize ev K s a1 = a
  generalize eval K (asg K [K.zero, s]) eH = F
  generalize cN K 8 = k8
  generalize cN K 2 = k2
  generalize cN K 12 = k12
  generalize cN K 10 = k10
  ring_z

end main

end VLrVar

#print axioms VLrVar.nums
#print axioms VLrVar.up_core
#print axioms VLrVar.lo_core
