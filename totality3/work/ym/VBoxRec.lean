/-
  ym/VBoxRec — T45, G78m 6f-A′-2c: the two-step recursion of the heat-product coefficients in a box of length L.
  With hq j s = (s² − j²)·Q^(s²):
    CE L p = Σ_{c ≤ p} μ_{2c} Σ_{t < L−(p+c)} wgt(2p+2+2t, 2c)           (4q² c_{2p}, HeatAsmG.cgc_evenG)
    CO L p = Σ_{c ≤ p} μ_{2c+1} Σ_{t < L−(p+c+1)} wgt(2p+3+2t, 2c+1)     (4q² c_{2p+1})
    GE L i = Σ_{|k| ≤ L−i} hq (2i) (2k),    GO L i = 2 Σ_{k < L−i} hq (2i+1) (2k+1)
    recE, recO    **C(n+2) = C(n) + Q^((n+2)²)·G(n+2)**,   n + 2 ≤ L     (the window s ↔ d antisymmetry, one layer at a time)
    cc, gg, rec   the same for one index n, scaled to the form VLrRec.Rec
    e0, e1        cc 0 = gg 0,  cc 1 = 2Q·gg 1
    cc_nn         0 ≤ cc n
    boxE_tt, boxO_tt   TT(cc)(n) = 4·Box(n, L)
  Lean 4 core only, no axioms.
-/
import ym.VLrRec
import ym.DiagBox
import ym.DiagOddBox
import ym.GaussMom
import ym.HeatLRPair

namespace VBoxRec

open YMChain LinkIntegral SU2Char HeatR HeatCg VLrRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def hq (Q : R) (j s : Nat) : R := K.mul (K.add (cN K (s * s)) (K.neg (cN K (j * j)))) (pwR K Q (s * s))

theorem wgt1 (Q : R) (M d : Nat) : wgt K Q M d = K.mul (pwR K Q (d * d)) (hq K Q d M) := by
  unfold HeatR.wgt hq
  rw [GKS.pwR_add]
  generalize pwR K Q (M * M) = a
  generalize pwR K Q (d * d) = b
  generalize cN K (M * M) = x
  generalize cN K (d * d) = y
  lib_ring

theorem wgt2 (Q : R) (M d : Nat) : wgt K Q M d = K.neg (K.mul (pwR K Q (M * M)) (hq K Q M d)) := by
  unfold HeatR.wgt hq
  rw [GKS.pwR_add]
  generalize pwR K Q (M * M) = a
  generalize pwR K Q (d * d) = b
  generalize cN K (M * M) = x
  generalize cN K (d * d) = y
  lib_ring

theorem hq_self (Q : R) (j : Nat) : hq K Q j j = K.zero := by
  unfold hq
  generalize cN K (j * j) = x
  generalize pwR K Q (j * j) = a
  lib_ring

theorem two_mul (x : R) : K.mul (AltDiff.two K) x = K.add x x := by
  show K.mul (K.add K.one K.one) x = _
  lib_ring

theorem tU_split (f : Nat → R) (a : Nat) : ∀ r, AltDiff.tU K f (a + r)
    = K.add (AltDiff.tU K f a) (K.mul (AltDiff.two K) (QBinom.sumN K (fun t => f (a + 1 + t)) r))
  | 0 => by
    show AltDiff.tU K f a = K.add (AltDiff.tU K f a) (K.mul (AltDiff.two K) K.zero)
    lib_ring
  | r + 1 => by
    have ih := tU_split f a r
    show K.add (AltDiff.tU K f (a + r)) (K.mul (AltDiff.two K) (f (a + r + 1)))
      = K.add (AltDiff.tU K f a) (K.mul (AltDiff.two K) (K.add (QBinom.sumN K (fun t => f (a + 1 + t)) r) (f (a + 1 + r))))
    rw [ih, show a + r + 1 = a + 1 + r by lib_nat]
    generalize f (a + 1 + r) = x
    generalize AltDiff.tU K f a = u
    generalize QBinom.sumN K (fun t => f (a + 1 + t)) r = s
    generalize AltDiff.two K = t
    lib_ring

theorem tU_mulS (f : Nat → R) : ∀ p, QBinom.sumN K (fun c => mulS K (2 * c) (f c)) (p + 1) = AltDiff.tU K f p
  | 0 => K.zero_add _
  | p + 1 => by
    have ih := tU_mulS f p
    show K.add (QBinom.sumN K (fun c => mulS K (2 * c) (f c)) (p + 1)) (K.add (f (p + 1)) (f (p + 1)))
      = K.add (AltDiff.tU K f p) (K.mul (AltDiff.two K) (f (p + 1)))
    rw [ih, two_mul]

theorem odd_mulS (f : Nat → R) : ∀ n, QBinom.sumN K (fun c => mulS K (2 * c + 1) (f c)) n = K.mul (AltDiff.two K) (QBinom.sumN K f n)
  | 0 => by
    show K.zero = K.mul (AltDiff.two K) K.zero
    lib_ring
  | n + 1 => by
    have ih := odd_mulS f n
    show K.add (QBinom.sumN K (fun c => mulS K (2 * c + 1) (f c)) n) (K.add (f n) (f n)) = K.mul (AltDiff.two K) (K.add (QBinom.sumN K f n) (f n))
    rw [ih, two_mul, two_mul]
    generalize QBinom.sumN K f n = s
    generalize f n = x
    lib_ring

theorem sum_neg (f : Nat → R) (a : R) : ∀ n, QBinom.sumN K (fun c => K.neg (K.mul a (f c))) n = K.neg (K.mul a (QBinom.sumN K f n))
  | 0 => by
    show K.zero = K.neg (K.mul a K.zero)
    lib_ring
  | n + 1 => by
    have ih := sum_neg f a n
    show K.add (QBinom.sumN K (fun c => K.neg (K.mul a (f c))) n) (K.neg (K.mul a (f n))) = K.neg (K.mul a (K.add (QBinom.sumN K f n) (f n)))
    rw [ih]
    generalize QBinom.sumN K f n = s
    generalize f n = x
    lib_ring

theorem mulS_neg (a x : R) : ∀ d, mulS K d (K.neg (K.mul a x)) = K.neg (K.mul a (mulS K d x))
  | 0 => rfl
  | d + 1 => by
    show K.add (K.neg (K.mul a x)) (K.neg (K.mul a x)) = K.neg (K.mul a (K.add x x))
    lib_ring

def CE (Q : R) (L p : Nat) : R := QBinom.sumN K (fun c => mulS K (2 * c)
  (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) (p + 1)
def CO (Q : R) (L p : Nat) : R := QBinom.sumN K (fun c => mulS K (2 * c + 1)
  (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))) (p + 1)
def GE (Q : R) (L i : Nat) : R := AltDiff.tU K (fun k => hq K Q (2 * i) (2 * k)) (L - i)
def GO (Q : R) (L i : Nat) : R := K.mul (AltDiff.two K) (QBinom.sumN K (fun k => hq K Q (2 * i + 1) (2 * k + 1)) (L - i))

theorem recE (Q : R) (p r : Nat) : CE K Q (2 * (p + 1) + r) (p + 1)
    = K.add (CE K Q (2 * (p + 1) + r) p) (K.mul (pwR K Q (2 * (p + 1) * (2 * (p + 1)))) (GE K Q (2 * (p + 1) + r) (p + 1))) := by
  have s1 : CE K Q (2 * (p + 1) + r) p = K.add (K.neg (K.mul (pwR K Q (2 * (p + 1) * (2 * (p + 1)))) (AltDiff.tU K (fun k => hq K Q (2 * (p + 1)) (2 * k)) p)))
      (QBinom.sumN K (fun c => mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c)) (2 * (p + 1) + r - (p + 1 + c)))) (p + 1)) := by
    unfold CE
    rw [← tU_mulS, ← sum_neg, ← QBinom.sumN_add]
    apply ThetaDup3.sumN_ext_lt
    intro c hc
    have he := LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)
    generalize p - c = e at he
    have r0 : 2 * (p + 1) + r - (p + c) = e + 1 + r + 1 := by
      rw [show 2 * (p + 1) + r = p + c + (e + 1 + r + 1) by rw [← he]; lib_nat]
      exact LibNatSub.add_sub_l _ _
    have r1 : 2 * (p + 1) + r - (p + 1 + c) = e + 1 + r := by
      rw [show 2 * (p + 1) + r = p + 1 + c + (e + 1 + r) by rw [← he]; lib_nat]
      exact LibNatSub.add_sub_l _ _
    rw [r0, r1, QBinom.sumN_shift, HeatLRPair.mulS_add, ← mulS_neg]
    have a : wgt K Q (2 * p + 2 + 2 * 0) (2 * c) = K.neg (K.mul (pwR K Q (2 * (p + 1) * (2 * (p + 1)))) (hq K Q (2 * (p + 1)) (2 * c))) := wgt2 K Q (2 * (p + 1)) (2 * c)
    rw [a, QBinom.sumN_ext K (fun k => wgt K Q (2 * p + 2 + 2 * (k + 1)) (2 * c)) (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c))
      (fun k => by rw [show 2 * p + 2 + 2 * (k + 1) = 2 * (p + 1) + 2 + 2 * k by lib_nat])]
  have s2 : CE K Q (2 * (p + 1) + r) (p + 1)
      = K.add (QBinom.sumN K (fun c => mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c)) (2 * (p + 1) + r - (p + 1 + c)))) (p + 1))
          (K.mul (AltDiff.two K) (K.mul (pwR K Q (2 * (p + 1) * (2 * (p + 1)))) (QBinom.sumN K (fun t => hq K Q (2 * (p + 1)) (2 * (p + 1 + 1 + t))) r))) := by
    have l : 2 * (p + 1) + r - (p + 1 + (p + 1)) = r := by
      rw [show 2 * (p + 1) + r = p + 1 + (p + 1) + r by lib_nat]
      exact LibNatSub.add_sub_l _ _
    have b : ∀ t, wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1)) = K.mul (pwR K Q (2 * (p + 1) * (2 * (p + 1)))) (hq K Q (2 * (p + 1)) (2 * (p + 1 + 1 + t))) := fun t => by
      rw [wgt1, show 2 * (p + 1) + 2 + 2 * t = 2 * (p + 1 + 1 + t) by lib_nat]
    show K.add _ (mulS K (2 * (p + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1))) (2 * (p + 1) + r - (p + 1 + (p + 1))))) = _
    rw [l, QBinom.sumN_ext K _ _ b r, QBinom.sumN_mul, two_mul]
    rfl
  have g : GE K Q (2 * (p + 1) + r) (p + 1) = K.add (AltDiff.tU K (fun k => hq K Q (2 * (p + 1)) (2 * k)) p)
      (K.mul (AltDiff.two K) (QBinom.sumN K (fun t => hq K Q (2 * (p + 1)) (2 * (p + 1 + 1 + t))) r)) := by
    unfold GE
    have l : 2 * (p + 1) + r - (p + 1) = p + 1 + r := by
      rw [show 2 * (p + 1) + r = p + 1 + (p + 1 + r) by lib_nat]
      exact LibNatSub.add_sub_l _ _
    rw [l, tU_split K _ (p + 1) r]
    have z : AltDiff.tU K (fun k => hq K Q (2 * (p + 1)) (2 * k)) (p + 1) = AltDiff.tU K (fun k => hq K Q (2 * (p + 1)) (2 * k)) p := by
      show K.add (AltDiff.tU K (fun k => hq K Q (2 * (p + 1)) (2 * k)) p) (K.mul (AltDiff.two K) (hq K Q (2 * (p + 1)) (2 * (p + 1)))) = _
      rw [hq_self]
      lib_ring
    rw [z]
  rw [s2, s1, g]
  generalize AltDiff.tU K (fun k => hq K Q (2 * (p + 1)) (2 * k)) p = a
  generalize QBinom.sumN K (fun t => hq K Q (2 * (p + 1)) (2 * (p + 1 + 1 + t))) r = b
  generalize pwR K Q (2 * (p + 1) * (2 * (p + 1))) = B
  generalize AltDiff.two K = t
  generalize QBinom.sumN K (fun c => mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c)) (2 * (p + 1) + r - (p + 1 + c)))) (p + 1) = u
  lib_ring

theorem recO (Q : R) (p r : Nat) : CO K Q (2 * (p + 1) + 1 + r) (p + 1)
    = K.add (CO K Q (2 * (p + 1) + 1 + r) p) (K.mul (pwR K Q ((2 * (p + 1) + 1) * (2 * (p + 1) + 1))) (GO K Q (2 * (p + 1) + 1 + r) (p + 1))) := by
  have s1 : CO K Q (2 * (p + 1) + 1 + r) p = K.add (K.neg (K.mul (pwR K Q ((2 * (p + 1) + 1) * (2 * (p + 1) + 1)))
        (K.mul (AltDiff.two K) (QBinom.sumN K (fun k => hq K Q (2 * (p + 1) + 1) (2 * k + 1)) (p + 1)))))
      (QBinom.sumN K (fun c => mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 3 + 2 * t) (2 * c + 1)) (2 * (p + 1) + 1 + r - (p + 1 + c + 1)))) (p + 1)) := by
    unfold CO
    rw [← odd_mulS, ← sum_neg, ← QBinom.sumN_add]
    apply ThetaDup3.sumN_ext_lt
    intro c hc
    have he := LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)
    generalize p - c = e at he
    have r0 : 2 * (p + 1) + 1 + r - (p + c + 1) = e + 1 + r + 1 := by
      rw [show 2 * (p + 1) + 1 + r = p + c + 1 + (e + 1 + r + 1) by rw [← he]; lib_nat]
      exact LibNatSub.add_sub_l _ _
    have r1 : 2 * (p + 1) + 1 + r - (p + 1 + c + 1) = e + 1 + r := by
      rw [show 2 * (p + 1) + 1 + r = p + 1 + c + 1 + (e + 1 + r) by rw [← he]; lib_nat]
      exact LibNatSub.add_sub_l _ _
    rw [r0, r1, QBinom.sumN_shift, HeatLRPair.mulS_add, ← mulS_neg]
    have a : wgt K Q (2 * p + 3 + 2 * 0) (2 * c + 1) = K.neg (K.mul (pwR K Q ((2 * (p + 1) + 1) * (2 * (p + 1) + 1))) (hq K Q (2 * (p + 1) + 1) (2 * c + 1))) :=
      wgt2 K Q (2 * (p + 1) + 1) (2 * c + 1)
    rw [a, QBinom.sumN_ext K (fun k => wgt K Q (2 * p + 3 + 2 * (k + 1)) (2 * c + 1)) (fun t => wgt K Q (2 * (p + 1) + 3 + 2 * t) (2 * c + 1))
      (fun k => by rw [show 2 * p + 3 + 2 * (k + 1) = 2 * (p + 1) + 3 + 2 * k by lib_nat])]
  have s2 : CO K Q (2 * (p + 1) + 1 + r) (p + 1)
      = K.add (QBinom.sumN K (fun c => mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 3 + 2 * t) (2 * c + 1)) (2 * (p + 1) + 1 + r - (p + 1 + c + 1)))) (p + 1))
          (K.mul (AltDiff.two K) (K.mul (pwR K Q ((2 * (p + 1) + 1) * (2 * (p + 1) + 1))) (QBinom.sumN K (fun t => hq K Q (2 * (p + 1) + 1) (2 * (p + 1 + 1 + t) + 1)) r))) := by
    have l : 2 * (p + 1) + 1 + r - (p + 1 + (p + 1) + 1) = r := by
      rw [show 2 * (p + 1) + 1 + r = p + 1 + (p + 1) + 1 + r by lib_nat]
      exact LibNatSub.add_sub_l _ _
    have b : ∀ t, wgt K Q (2 * (p + 1) + 3 + 2 * t) (2 * (p + 1) + 1)
        = K.mul (pwR K Q ((2 * (p + 1) + 1) * (2 * (p + 1) + 1))) (hq K Q (2 * (p + 1) + 1) (2 * (p + 1 + 1 + t) + 1)) := fun t => by
      rw [wgt1, show 2 * (p + 1) + 3 + 2 * t = 2 * (p + 1 + 1 + t) + 1 by lib_nat]
    show K.add _ (mulS K (2 * (p + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 3 + 2 * t) (2 * (p + 1) + 1)) (2 * (p + 1) + 1 + r - (p + 1 + (p + 1) + 1)))) = _
    rw [l, QBinom.sumN_ext K _ _ b r, QBinom.sumN_mul, two_mul]
    rfl
  have g : GO K Q (2 * (p + 1) + 1 + r) (p + 1) = K.add (K.mul (AltDiff.two K) (QBinom.sumN K (fun k => hq K Q (2 * (p + 1) + 1) (2 * k + 1)) (p + 1)))
      (K.mul (AltDiff.two K) (QBinom.sumN K (fun t => hq K Q (2 * (p + 1) + 1) (2 * (p + 1 + 1 + t) + 1)) r)) := by
    unfold GO
    have l : 2 * (p + 1) + 1 + r - (p + 1) = p + 1 + 1 + r := by
      rw [show 2 * (p + 1) + 1 + r = p + 1 + (p + 1 + 1 + r) by lib_nat]
      exact LibNatSub.add_sub_l _ _
    rw [l, TripleA.sumN_split]
    have z : QBinom.sumN K (fun k => hq K Q (2 * (p + 1) + 1) (2 * k + 1)) (p + 1 + 1) = QBinom.sumN K (fun k => hq K Q (2 * (p + 1) + 1) (2 * k + 1)) (p + 1) := by
      show K.add (QBinom.sumN K (fun k => hq K Q (2 * (p + 1) + 1) (2 * k + 1)) (p + 1)) (hq K Q (2 * (p + 1) + 1) (2 * (p + 1) + 1)) = _
      rw [hq_self]
      lib_ring
    rw [z]
    generalize AltDiff.two K = t
    generalize QBinom.sumN K (fun k => hq K Q (2 * (p + 1) + 1) (2 * k + 1)) (p + 1) = a
    generalize QBinom.sumN K (fun t => hq K Q (2 * (p + 1) + 1) (2 * (p + 1 + 1 + t) + 1)) r = b
    lib_ring
  rw [s2, s1, g]
  generalize QBinom.sumN K (fun k => hq K Q (2 * (p + 1) + 1) (2 * k + 1)) (p + 1) = a
  generalize QBinom.sumN K (fun t => hq K Q (2 * (p + 1) + 1) (2 * (p + 1 + 1 + t) + 1)) r = b
  generalize pwR K Q ((2 * (p + 1) + 1) * (2 * (p + 1) + 1)) = B
  generalize AltDiff.two K = t
  generalize QBinom.sumN K (fun c => mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 3 + 2 * t) (2 * c + 1)) (2 * (p + 1) + 1 + r - (p + 1 + c + 1)))) (p + 1) = u
  lib_ring

/-! ## one index -/

/-- parity and half -/
def pr : Nat → Bool × Nat
  | 0 => (false, 0)
  | n + 1 => cond (pr n).1 (false, (pr n).2 + 1) (true, (pr n).2)

theorem pr_two (n : Nat) : pr (n + 2) = ((pr n).1, (pr n).2 + 1) := by
  show cond (cond (pr n).1 (false, (pr n).2 + 1) (true, (pr n).2)).1 (false, (cond (pr n).1 (false, (pr n).2 + 1) (true, (pr n).2)).2 + 1)
    (true, (cond (pr n).1 (false, (pr n).2 + 1) (true, (pr n).2)).2) = _
  generalize pr n = x
  obtain ⟨b, i⟩ := x
  cases b with
  | true => rfl
  | false => rfl

theorem pr_even : ∀ i, pr (2 * i) = (false, i)
  | 0 => rfl
  | i + 1 => by
    show pr (2 * i + 2) = _
    rw [pr_two, pr_even i]

theorem pr_odd (i : Nat) : pr (2 * i + 1) = (true, i) := by
  show cond (pr (2 * i)).1 (false, (pr (2 * i)).2 + 1) (true, (pr (2 * i)).2) = _
  rw [pr_even]
  rfl

theorem halves : ∀ n : Nat, (∃ i, n = 2 * i) ∨ (∃ i, n = 2 * i + 1)
  | 0 => .inl ⟨0, rfl⟩
  | n + 1 => by
    cases halves n with
    | inl h => obtain ⟨i, hi⟩ := h; exact .inr ⟨i, by rw [hi]⟩
    | inr h => obtain ⟨i, hi⟩ := h; exact .inl ⟨i + 1, by rw [hi]; rfl⟩

def four (x : R) : R := K.mul (cN K 4) x
def cc (Q : R) (L n : Nat) : R := four K (cond (pr n).1 (CO K Q L (pr n).2) (CE K Q L (pr n).2))
def gg (Q : R) (L n : Nat) : R := K.mul (AltDiff.two K) (cond (pr n).1 (GO K Q L (pr n).2) (GE K Q L (pr n).2))

theorem cc_even (Q : R) (L i : Nat) : cc K Q L (2 * i) = four K (CE K Q L i) := by unfold cc; rw [pr_even]; rfl
theorem cc_odd (Q : R) (L i : Nat) : cc K Q L (2 * i + 1) = four K (CO K Q L i) := by unfold cc; rw [pr_odd]; rfl
theorem gg_even (Q : R) (L i : Nat) : gg K Q L (2 * i) = K.mul (AltDiff.two K) (GE K Q L i) := by unfold gg; rw [pr_even]; rfl
theorem gg_odd (Q : R) (L i : Nat) : gg K Q L (2 * i + 1) = K.mul (AltDiff.two K) (GO K Q L i) := by unfold gg; rw [pr_odd]; rfl

theorem four_add (a B g : R) : four K (K.add a (K.mul B g)) = K.add (four K a) (K.mul (K.mul (cN K 2) B) (K.mul (AltDiff.two K) g)) := by
  show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.add a (K.mul B g))
    = K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) a)
      (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) B) (K.mul (K.add K.one K.one) g))
  lib_ring

/-- **the recursion in a box** -/
theorem rec (Q : R) (L n : Nat) (h : n + 2 ≤ L) : Rec K Q (gg K Q L) (cc K Q L) n := by
  have hl := LibNatSub.add_sub_of_le h
  generalize L - (n + 2) = r at hl
  unfold VLrRec.Rec
  cases halves n with
  | inl hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    have e : 2 * p + 2 = 2 * (p + 1) := rfl
    rw [e] at hl ⊢
    rw [cc_even, cc_even, gg_even, ← hl, recE, four_add]
  | inr hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    have e : 2 * p + 1 + 2 = 2 * (p + 1) + 1 := rfl
    rw [e] at hl ⊢
    rw [cc_odd, cc_odd, gg_odd, ← hl, recO, four_add]

theorem e0 (Q : R) (M : Nat) : cc K Q (M + 1) 0 = gg K Q (M + 1) 0 := by
  have c : cc K Q (M + 1) 0 = four K (CE K Q (M + 1) 0) := cc_even K Q (M + 1) 0
  have g : gg K Q (M + 1) 0 = K.mul (AltDiff.two K) (GE K Q (M + 1) 0) := gg_even K Q (M + 1) 0
  have a : CE K Q (M + 1) 0 = QBinom.sumN K (fun t => hq K Q 0 (2 * (0 + 1 + t))) (M + 1) := by
    show K.add K.zero (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 2 + 2 * t) (2 * 0)) (M + 1)) = _
    rw [K.zero_add]
    apply QBinom.sumN_ext
    intro t
    rw [wgt1, show 2 * 0 + 2 + 2 * t = 2 * (0 + 1 + t) by lib_nat]
    exact K.one_mul _
  have b : GE K Q (M + 1) 0 = K.mul (AltDiff.two K) (QBinom.sumN K (fun t => hq K Q 0 (2 * (0 + 1 + t))) (M + 1)) := by
    show AltDiff.tU K (fun k => hq K Q 0 (2 * k)) (M + 1) = _
    have s := tU_split K (fun k => hq K Q 0 (2 * k)) 0 (M + 1)
    rw [Nat.zero_add] at s
    rw [s]
    have z : AltDiff.tU K (fun k => hq K Q 0 (2 * k)) 0 = K.zero := hq_self K Q 0
    rw [z, K.zero_add]
  rw [c, g, a, b]
  generalize QBinom.sumN K (fun t => hq K Q 0 (2 * (0 + 1 + t))) (M + 1) = s
  show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) s = K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) s)
  lib_ring

theorem e1 (Q : R) (M : Nat) : cc K Q (M + 1) 1 = K.mul (K.mul (cN K 2) Q) (gg K Q (M + 1) 1) := by
  have c : cc K Q (M + 1) 1 = four K (CO K Q (M + 1) 0) := cc_odd K Q (M + 1) 0
  have g : gg K Q (M + 1) 1 = K.mul (AltDiff.two K) (GO K Q (M + 1) 0) := gg_odd K Q (M + 1) 0
  have m : M + 1 - (0 + 0 + 1) = M := by
    rw [show M + 1 = 0 + 0 + 1 + M by lib_nat]
    exact LibNatSub.add_sub_l _ _
  have a : CO K Q (M + 1) 0 = K.mul (AltDiff.two K) (K.mul Q (QBinom.sumN K (fun t => hq K Q 1 (2 * (t + 1) + 1)) M)) := by
    show K.add K.zero (K.add (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1)) (M + 1 - (0 + 0 + 1)))
      (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1)) (M + 1 - (0 + 0 + 1)))) = _
    rw [m, K.zero_add, ← two_mul, ← QBinom.sumN_mul K Q]
    rw [QBinom.sumN_ext K (fun t => wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1)) (fun t => K.mul Q (hq K Q 1 (2 * (t + 1) + 1))) (fun t => by
      rw [wgt1, show 2 * 0 + 3 + 2 * t = 2 * (t + 1) + 1 by lib_nat]
      show K.mul (K.mul K.one Q) _ = _
      rw [K.one_mul])]
  have b : GO K Q (M + 1) 0 = K.mul (AltDiff.two K) (QBinom.sumN K (fun t => hq K Q 1 (2 * (t + 1) + 1)) M) := by
    show K.mul (AltDiff.two K) (QBinom.sumN K (fun k => hq K Q 1 (2 * k + 1)) (M + 1)) = _
    rw [QBinom.sumN_shift]
    have z : hq K Q 1 (2 * 0 + 1) = K.zero := hq_self K Q 1
    rw [z, K.zero_add]
  rw [c, g, a, b]
  generalize QBinom.sumN K (fun t => hq K Q 1 (2 * (t + 1) + 1)) M = s
  show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.mul (K.add K.one K.one) (K.mul Q s))
    = K.mul (K.mul (K.add K.one (K.add K.one K.zero)) Q) (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) s))
  lib_ring

section sgn
variable (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q)

include h1 hQ in
theorem wgt_nn (M d : Nat) (h : d ≤ M) : O.le K.zero (wgt K Q M d) :=
  O.mul_nonneg _ _ (VHPart.le_sub K O _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.mul_le_mul h h))) (ThetaDup5.pw_nn K O Q hQ h1 _)

theorem mulS_nn (x : R) (hx : O.le K.zero x) : ∀ d, O.le K.zero (mulS K d x)
  | 0 => hx
  | _ + 1 => HeatGoodL.add_nn K O _ _ hx hx

include h1 hQ in
theorem cc_nn (L n : Nat) : O.le K.zero (cc K Q L n) := by
  have f4 := B2Box.cN_nn K O h1 4
  cases halves n with
  | inl hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    rw [cc_even]
    refine O.mul_nonneg _ _ f4 (HeatLRPair.sumN_nn_lt K O _ _ (fun c hc => mulS_nn K O _ (HeatLRPair.sumN_nn_lt K O _ _ (fun t _ => ?_)) _))
    refine wgt_nn K O h1 Q hQ _ _ (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_of_lt_succ hc)) ?_)
    rw [show 2 * p + 2 + 2 * t = 2 * p + (2 + 2 * t) by lib_nat]
    exact Nat.le_add_right _ _
  | inr hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    rw [cc_odd]
    refine O.mul_nonneg _ _ f4 (HeatLRPair.sumN_nn_lt K O _ _ (fun c hc => mulS_nn K O _ (HeatLRPair.sumN_nn_lt K O _ _ (fun t _ => ?_)) _))
    refine wgt_nn K O h1 Q hQ _ _ (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_of_lt_succ hc))) ?_)
    rw [show 2 * p + 3 + 2 * t = 2 * p + 1 + (2 + 2 * t) by lib_nat]
    exact Nat.le_add_right _ _
end sgn

/-! ## the box inequalities -/

theorem boxE_tt (Q : R) (q L : Nat) : TT K Q (cc K Q L) (2 * (q + 1)) = four K (DiagBox.BoxE K Q q L) := by
  unfold VLrRec.TT
  rw [cc_even, cc_odd]
  have b : DiagBox.BoxE K Q q L = K.add (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3)) (CE K Q L (q + 1))))
      (K.neg (K.mul (cN K (2 * (q + 1) + 1)) (CO K Q L (q + 1)))) := rfl
  rw [b, show 2 * (2 * (q + 1)) + 3 = 4 * (q + 1) + 3 by lib_nat]
  unfold four
  generalize cN K 4 = f
  generalize pwR K Q (4 * (q + 1) + 3) = B
  generalize cN K (2 * (q + 1) + 2) = x
  generalize cN K (2 * (q + 1) + 1) = y
  generalize CE K Q L (q + 1) = c
  generalize CO K Q L (q + 1) = d
  lib_ring

theorem boxO_tt (Q : R) (p L : Nat) : TT K Q (cc K Q L) (2 * p + 1) = four K (DiagOddBox.BoxO K Q p L) := by
  unfold VLrRec.TT
  have e : 2 * p + 1 + 1 = 2 * (p + 1) := rfl
  rw [cc_odd, e, cc_even]
  have b : DiagOddBox.BoxO K Q p L = K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (CO K Q L p)))
      (K.neg (K.mul (cN K (2 * p + 2)) (CE K Q L (p + 1)))) := rfl
  have e2 : 2 * p + 1 + 2 = 2 * p + 3 := rfl
  have e3 : 2 * (p + 1) = 2 * p + 2 := rfl
  rw [b, show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat, e2, e3]
  unfold four
  generalize cN K 4 = f
  generalize pwR K Q (4 * p + 5) = B
  generalize cN K (2 * p + 3) = x
  generalize cN K (2 * p + 2) = y
  generalize CE K Q L (p + 1) = c
  generalize CO K Q L p = d
  lib_ring

end VBoxRec

#print axioms VBoxRec.recE
#print axioms VBoxRec.recO
#print axioms VBoxRec.rec
#print axioms VBoxRec.e0
#print axioms VBoxRec.e1
#print axioms VBoxRec.cc_nn
#print axioms VBoxRec.boxE_tt
#print axioms VBoxRec.boxO_tt
