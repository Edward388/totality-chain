/-
  ns/CNZero.lean — T37 goal NS-CN1c-8 (b) (the midpoint field): a Crank–Nicolson step is a zero of the midpoint
  field. For data a and a midpoint s, both zero off box R, put
      mfield R ν h a s k = s_k − a_k − (h/2)(nonlin R s k − ν|k|² s_k),     aNext a s = 2s − a.
  If mfield vanishes on box R then aNext a s is a CN step from a (ns/GalerkinCN.CNStep), its midpoint being s.
  So the existence of a CN step (NS-CN1) is reduced to a zero of mfield, which the lattice argument
  (ns/GridStepA, through the coordinates of ns/FlatV) provides approximately.
    v_ext              equality of vectors of V by the six coordinates
    vsum_congr         the chain's vsum is unchanged by a pointwise equal summand
    nonlin_congr       nonlin R u k depends only on the values of u (no funext)
    two_half           2 · (1/2) = 1
    mid_next           mid a (aNext a s) k = s k
    cn_of_zero         the statement
  Lean 4 core plus ns/GalerkinCN, lib/RatField. Proofs by hand.
-/
import ns.GalerkinCN
import lib.RatField

namespace CNZero
open LibRat LibRing GalerkinQ GalerkinCN

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The midpoint field. -/
def mfield (R : Nat) (ν h : Q) (a s : K3 → V) : K3 → V := fun k =>
  vadd (vadd (s k) (vneg (a k))) (vneg (vsc (mulQ halfQ h) (vadd (nonlin R s k) (vneg (vsc (mulQ ν (k2 k)) (s k))))))

/-- The step from the midpoint: 2s − a. -/
def aNext (a s : K3 → V) : K3 → V := fun k => vadd (vsc (qI 2) (s k)) (vneg (a k))

theorem v_ext : ∀ a b : V, a.x.re = b.x.re → a.x.im = b.x.im → a.y.re = b.y.re → a.y.im = b.y.im →
    a.z.re = b.z.re → a.z.im = b.z.im → a = b
  | ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl => rfl

theorem foldl_congr (f g : K3 → V) (h : ∀ p, f p = g p) : ∀ (l : List K3) (acc : V),
    l.foldl (fun s p => vadd s (f p)) acc = l.foldl (fun s p => vadd s (g p)) acc
  | [], _ => rfl
  | p :: l, acc => by
    show l.foldl (fun s p => vadd s (f p)) (vadd acc (f p)) = l.foldl (fun s p => vadd s (g p)) (vadd acc (g p))
    rw [h p]
    exact foldl_congr f g h l (vadd acc (g p))

theorem vsum_congr (l : List K3) (f g : K3 → V) (h : ∀ p, f p = g p) : vsum l f = vsum l g :=
  foldl_congr f g h l vz

/-- **nonlin R u k depends only on the values of u.** -/
theorem nonlin_congr (R : Nat) (u w : K3 → V) (hu : ∀ p, u p = w p) (k : K3) : nonlin R u k = nonlin R w k := by
  show vneg (proj k (vsum (box R) (fun p =>
      if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz)))
    = vneg (proj k (vsum (box R) (fun p =>
      if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (w p))) (w (ksub k p)) else vz)))
  rw [vsum_congr (box R) _ (fun p =>
      if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (w p))) (w (ksub k p)) else vz)
    (fun p => by rw [hu p, hu (ksub k p)])]

theorem two_ne : qI 2 ≠ zeroQ := by
  intro h
  have e : (qI 2).num = zeroQ.num := congrArg Q.num h
  have e1 : Int.ofNat 2 = Int.ofNat 0 := e
  exact Int.noConfusion e1 (fun h2 => Nat.noConfusion h2)

/-- 2 = 1 + 1 (a small concrete computation). -/
theorem two_eq : qI 2 = A ratR.one ratR.one := rfl

/-- 2 · (1/2) = 1. -/
theorem two_half : M (qI 2) halfQ = ratR.one := mul_invQ (qI 2) two_ne

/-- One coordinate of (1/2)(x + (2y − x)) = y. -/
theorem mid_c (x y : Q) : mulQ halfQ (addQ x (addQ (mulQ (qI 2) y) (mulQ (negQ oneQ) x))) = y := by
  show M halfQ (A x (A (M (qI 2) y) (M (N ratR.one) x))) = y
  have e : M halfQ (A x (A (M (qI 2) y) (M (N ratR.one) x))) = M (M (qI 2) halfQ) y := by lib_ring
  rw [e, two_half]
  lib_ring

theorem mid_next (a s : K3 → V) (k : K3) : mid a (aNext a s) k = s k :=
  v_ext _ _ (mid_c _ _) (mid_c _ _) (mid_c _ _) (mid_c _ _) (mid_c _ _) (mid_c _ _)

/-- The step identity on atoms (t = 2, q = 1/2 kept symbolic). -/
theorem step_id (t q s0 a0 F h : Q) :
    A (M t s0) (M (N ratR.one) a0)
      = A (A (A a0 (M h F)) (A (M t (A (A s0 (M (N ratR.one) a0)) (M (N ratR.one) (M (M q h) F))))
        (M (A (M t q) (N ratR.one)) (M h F))))
        (M (A t (N (A ratR.one ratR.one))) a0) := by
  lib_ring

/-- One coordinate of the step: s − a − (h/2)F = 0 ⇒ 2s − a = a + hF. -/
theorem step_c (s0 a0 F h : Q) (hz : addQ (addQ s0 (mulQ (negQ oneQ) a0)) (mulQ (negQ oneQ) (mulQ (mulQ halfQ h) F)) = zeroQ) :
    addQ (mulQ (qI 2) s0) (mulQ (negQ oneQ) a0) = addQ a0 (mulQ h F) := by
  have hz' : A (A s0 (M (N ratR.one) a0)) (M (N ratR.one) (M (M halfQ h) F)) = ratR.zero := hz
  show A (M (qI 2) s0) (M (N ratR.one) a0) = A a0 (M h F)
  rw [step_id (qI 2) halfQ s0 a0 F h, hz', two_half, two_eq]
  lib_ring

/-- One coordinate off the box: 2·0 − 0 = 0. -/
theorem zero_c : addQ (mulQ (qI 2) zeroQ) (mulQ (negQ oneQ) zeroQ) = zeroQ := by
  show A (M (qI 2) ratR.zero) (M (N ratR.one) ratR.zero) = ratR.zero
  lib_ring

/-- **A zero of the midpoint field on the box gives a Crank–Nicolson step.** -/
theorem cn_of_zero (R : Nat) (ν h : Q) (a s : K3 → V) (ha : ∀ k, inBox R k = false → a k = vz)
    (hs : ∀ k, inBox R k = false → s k = vz) (hz : ∀ k, inBox R k = true → mfield R ν h a s k = vz) :
    CNStep R ν h a (aNext a s) := by
  intro k
  have hm : ∀ p, mid a (aNext a s) p = s p := mid_next a s
  cases hb : inBox R k with
  | false =>
    show aNext a s k = vz
    show vadd (vsc (qI 2) (s k)) (vneg (a k)) = vz
    rw [ha k hb, hs k hb]
    exact v_ext _ _ zero_c zero_c zero_c zero_c zero_c zero_c
  | true =>
    show aNext a s k =
      vadd (a k) (vsc h (vadd (nonlin R (mid a (aNext a s)) k) (vneg (vsc (mulQ ν (k2 k)) (mid a (aNext a s) k)))))
    rw [nonlin_congr R _ s hm k, hm k]
    have z := hz k hb
    show vadd (vsc (qI 2) (s k)) (vneg (a k)) =
      vadd (a k) (vsc h (vadd (nonlin R s k) (vneg (vsc (mulQ ν (k2 k)) (s k)))))
    exact v_ext _ _
      (step_c _ _ _ h (congrArg (fun v => v.x.re) z))
      (step_c _ _ _ h (congrArg (fun v => v.x.im) z))
      (step_c _ _ _ h (congrArg (fun v => v.y.re) z))
      (step_c _ _ _ h (congrArg (fun v => v.y.im) z))
      (step_c _ _ _ h (congrArg (fun v => v.z.re) z))
      (step_c _ _ _ h (congrArg (fun v => v.z.im) z))

end CNZero

#print axioms CNZero.mfield
#print axioms CNZero.aNext
#print axioms CNZero.v_ext
#print axioms CNZero.foldl_congr
#print axioms CNZero.vsum_congr
#print axioms CNZero.nonlin_congr
#print axioms CNZero.two_ne
#print axioms CNZero.two_eq
#print axioms CNZero.two_half
#print axioms CNZero.mid_c
#print axioms CNZero.mid_next
#print axioms CNZero.step_id
#print axioms CNZero.step_c
#print axioms CNZero.zero_c
#print axioms CNZero.cn_of_zero
