/-
  ns/PicardNext.lean — T37 goal G795cnB-S6c3a (the Picard iterates of the implicit step): with c_k = 1 + h nu |k|^2
  (invertible since h, nu >= 0) the next iterate
      picNext a b k = c_k^(-1) (a_k + h N(b)_k)   on the box,   0 off the box
  solves c_k picNext_k = a_k + h N(b)_k on the box (the relation of ns/PicardBall, ns/PicardDiff, ns/PicardRes) and
  vanishes off the box; the iterates picIt 0 = 0, picIt (j+1) = picNext a (picIt j) inherit both.
    one_add_ne     1 + w /= 0 for w >= 0
    cK, cK_inv     c_k and c_k c_k^(-1) = 1
    sc_inv, vsc_inv   c (c^(-1) x) = x, componentwise and for mode vectors
    picNext, next_rel, next_supp
    picIt, it_rel, it_supp
  Lean 4 core plus ns/PicardRes, ns/CNParam. Proofs by hand.
-/
import ns.PicardRes
import ns.CNParam

namespace PicardNext
open LibRat LibRing NSChain RatModel GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp PicardBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **1 + w is not zero for w >= 0.** -/
theorem one_add_ne (w : Q) (hw : ratPos.nn w) : A ratR.one w ≠ zeroQ := fun h => by
  have h' : A ratR.one w = ratR.zero := h
  have e : N ratR.one = w := by
    calc N ratR.one = A (N ratR.one) (A ratR.one w) := by rw [h']; lib_ring
      _ = w := by lib_ring
  have hn : ratPos.nn (N ratR.one) := by rw [e]; exact hw
  have h1 := rat_antisymm ratR.one ex_one_nn hn
  have e1 : (ratR.one).num = 1 := rfl
  have e0 : (ratR.zero).num = 0 := rfl
  have h2 := congrArg Q.num h1
  rw [e1, e0] at h2
  exact Int.noConfusion h2 (fun h3 => Nat.noConfusion h3)

/-- c_k = 1 + h nu |k|^2. -/
def cK (h nu : Q) (k : K3) : Q := A ratR.one (M (M h nu) (k2 k))

theorem cK_inv (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (k : K3) :
    M (cK h nu k) (invQ (cK h nu k)) = ratR.one :=
  mul_invQ _ (one_add_ne _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) (GridCoer.k2_nn k)))

/-- **c (i x) = x when c i = 1.** -/
theorem sc_inv (c i x : Q) (e : M c i = ratR.one) : M c (M i x) = x := by
  calc M c (M i x) = M (M c i) x := by lib_ring
    _ = M ratR.one x := by rw [e]
    _ = x := by lib_ring

/-- **The vector form.** -/
theorem vsc_inv (c i : Q) (v : V) (e : M c i = ratR.one) : vsc c (vsc i v) = v := by
  show (⟨⟨M c (M i v.x.re), M c (M i v.x.im)⟩, ⟨M c (M i v.y.re), M c (M i v.y.im)⟩,
      ⟨M c (M i v.z.re), M c (M i v.z.im)⟩⟩ : V) = ⟨⟨v.x.re, v.x.im⟩, ⟨v.y.re, v.y.im⟩, ⟨v.z.re, v.z.im⟩⟩
  rw [sc_inv c i v.x.re e, sc_inv c i v.x.im e, sc_inv c i v.y.re e, sc_inv c i v.y.im e, sc_inv c i v.z.re e, sc_inv c i v.z.im e]

/-- The next Picard iterate. -/
def picNext (R : Nat) (h nu : Q) (a b : K3 → V) (k : K3) : V :=
  if inBox R k then vsc (invQ (cK h nu k)) (vadd (a k) (vsc h (nonlin R b k))) else vz

/-- **c_k picNext_k = a_k + h N(b)_k on the box.** -/
theorem next_rel (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) :
    ∀ k, k ∈ box R → vsc (A ratR.one (M (M h nu) (k2 k))) (picNext R h nu a b k) = vadd (a k) (vsc h (nonlin R b k)) := by
  intro k hk
  have hb := box_in R k hk
  show vsc (cK h nu k) (if inBox R k then vsc (invQ (cK h nu k)) (vadd (a k) (vsc h (nonlin R b k))) else vz) = _
  rw [hb]
  exact vsc_inv _ _ _ (cK_inv h nu hh hnu k)

theorem vabs_vz : vabs vz = ratR.zero := rfl

/-- **picNext vanishes off the box.** -/
theorem next_supp (R : Nat) (h nu : Q) (a b : K3 → V) :
    ∀ q, inBox R q = false → vabs (picNext R h nu a b q) = ratR.zero := by
  intro q hq
  show vabs (if inBox R q then vsc (invQ (cK h nu q)) (vadd (a q) (vsc h (nonlin R b q))) else vz) = _
  rw [hq]
  exact vabs_vz

/-- The Picard iterates: picIt 0 = 0, picIt (j+1) = picNext a (picIt j). -/
def picIt (R : Nat) (h nu : Q) (a : K3 → V) : Nat → K3 → V
  | 0 => fun _ => vz
  | j + 1 => picNext R h nu a (picIt R h nu a j)

theorem it_rel (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (j : Nat) :
    ∀ k, k ∈ box R → vsc (A ratR.one (M (M h nu) (k2 k))) (picIt R h nu a (j + 1) k)
      = vadd (a k) (vsc h (nonlin R (picIt R h nu a j) k)) :=
  next_rel R h nu hh hnu a (picIt R h nu a j)

theorem it_supp (R : Nat) (h nu : Q) (a : K3 → V) :
    ∀ j q, inBox R q = false → vabs (picIt R h nu a j q) = ratR.zero
  | 0, _, _ => vabs_vz
  | j + 1, q, hq => next_supp R h nu a (picIt R h nu a j) q hq

end PicardNext

#print axioms PicardNext.one_add_ne
#print axioms PicardNext.cK
#print axioms PicardNext.cK_inv
#print axioms PicardNext.sc_inv
#print axioms PicardNext.vsc_inv
#print axioms PicardNext.picNext
#print axioms PicardNext.next_rel
#print axioms PicardNext.vabs_vz
#print axioms PicardNext.next_supp
#print axioms PicardNext.picIt
#print axioms PicardNext.it_rel
#print axioms PicardNext.it_supp
