/-
  ym/DblForm — T45, CL1-b3 (Band0, region of BandP, step 47m-15a): the quadratic form of the box doubled in time is a periodic part plus an antiperiodic part.
  E x y is the form of one time step (and of the slice x), a function on pairs of slices with the parallelogram law
    E (u + v) (u' + v') + E (u − v) (u' − v') = 2 E u u' + 2 E v v'.
  A closed path z of 2 T slices is written z_t = u_t + v_t, z_{T+t} = u_t − v_t.  It closes after 2 T steps if u closes after T steps and v after T steps with a sign.
    Pl       the parallelogram law; pl_add, pl_mul: sums and multiples of forms with the law have it
    pl_qn    **the square of the norm of a linear map to the quaternions has the law**
    ch       the form of a path of n steps;  ch_app: the form of two paths one after the other
    dbl      **Ch (2T) z = 2 Ch T u + 2 Ch T v**, u periodic, v antiperiodic
  So the Gaussian weight of the doubled box is a product of the periodic and the antiperiodic one, and the loss of the Gaussian part is the ratio of two
  determinants which differ only by the sign round the chain (ym/TwBox).  The comparison of the lattice action with its form is not made here; BandP is open.
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.StepForm

namespace DblForm

open LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem
open TwistGap (V3 H4 qn)

section
variable {R : Type} (K : DetChain.CRing R) {X : Type} (ad sb : X → X → X)

/-- twice a number -/
def tw (a : R) : R := K.add a a

/-- **the parallelogram law for a step** -/
def Pl (E : X → X → R) : Prop := ∀ u v u' v', K.add (E (ad u v) (ad u' v')) (E (sb u v) (sb u' v')) = K.add (tw K (E u u')) (tw K (E v v'))

theorem pl_add (E F : X → X → R) (hE : Pl K ad sb E) (hF : Pl K ad sb F) : Pl K ad sb (fun x y => K.add (E x y) (F x y)) := fun u v u' v' => by
  have a := hE u v u' v'
  have b := hF u v u' v'
  show K.add (K.add (E (ad u v) (ad u' v')) (F (ad u v) (ad u' v'))) (K.add (E (sb u v) (sb u' v')) (F (sb u v) (sb u' v'))) =
    K.add (tw K (K.add (E u u') (F u u'))) (tw K (K.add (E v v') (F v v')))
  refine Eq.trans (b := K.add (K.add (E (ad u v) (ad u' v')) (E (sb u v) (sb u' v'))) (K.add (F (ad u v) (ad u' v')) (F (sb u v) (sb u' v')))) (by lib_ring) ?_
  rw [a, b]
  unfold tw
  lib_ring

theorem pl_mul (c : R) (E : X → X → R) (hE : Pl K ad sb E) : Pl K ad sb (fun x y => K.mul c (E x y)) := fun u v u' v' => by
  have a := hE u v u' v'
  show K.add (K.mul c (E (ad u v) (ad u' v'))) (K.mul c (E (sb u v) (sb u' v'))) = K.add (tw K (K.mul c (E u u'))) (tw K (K.mul c (E v v')))
  refine Eq.trans (b := K.mul c (K.add (E (ad u v) (ad u' v')) (E (sb u v) (sb u' v')))) (by lib_ring) ?_
  rw [a]
  unfold tw
  lib_ring

/-- the zero form -/
theorem pl_zero : Pl K ad sb (fun _ _ => K.zero) := fun _ _ _ _ => by
  show K.add K.zero K.zero = K.add (K.add K.zero K.zero) (K.add K.zero K.zero)
  lib_ring

/-- the sum over a list of forms -/
theorem pl_sm {A : Type} (E : A → X → X → R) (h : ∀ a, Pl K ad sb (E a)) : ∀ l : List A, Pl K ad sb (fun x y => GaussSum.sm K (fun a => E a x y) l)
  | [] => pl_zero K ad sb
  | a :: l => pl_add K ad sb (E a) (fun x y => GaussSum.sm K (fun a => E a x y) l) (h a) (pl_sm E h l)

/-- componentwise sum and difference of quaternions -/
def qp (x y : H4 R) : H4 R := ⟨K.add x.w y.w, ⟨K.add x.v.x y.v.x, K.add x.v.y y.v.y, K.add x.v.z y.v.z⟩⟩
def qs (x y : H4 R) : H4 R := ⟨K.add x.w (K.neg y.w), ⟨K.add x.v.x (K.neg y.v.x), K.add x.v.y (K.neg y.v.y), K.add x.v.z (K.neg y.v.z)⟩⟩

theorem qn_pl (x y : H4 R) : K.add (qn K (qp K x y)) (qn K (qs K x y)) = K.add (tw K (qn K x)) (tw K (qn K y)) := by
  dsimp only [qn, qp, qs, tw, TwistGap.nr, TwistGap.dot]
  lib_ring

/-- **the square of the norm of a linear map** -/
theorem pl_qn (l : X → X → H4 R) (h1 : ∀ u v u' v', l (ad u v) (ad u' v') = qp K (l u u') (l v v')) (h2 : ∀ u v u' v', l (sb u v) (sb u' v') = qs K (l u u') (l v v')) :
    Pl K ad sb (fun x y => qn K (l x y)) := fun u v u' v' => by
  show K.add (qn K (l (ad u v) (ad u' v'))) (qn K (l (sb u v) (sb u' v'))) = _
  rw [h1, h2]
  exact qn_pl K _ _

variable (E : X → X → R)

/-- the form of a path of n steps -/
def ch (z : Nat → X) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ch z n) (E (z n) (z (n + 1)))

theorem ch_cg (z w : Nat → X) : ∀ n, (∀ t, t ≤ n → z t = w t) → ch K E z n = ch K E w n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (ch K E z n) (E (z n) (z (n + 1))) = K.add (ch K E w n) (E (w n) (w (n + 1)))
    rw [ch_cg z w n (fun t g => h t (Nat.le_succ_of_le g)), h n (Nat.le_succ n), h (n + 1) (Nat.le_refl _)]

/-- **two paths one after the other** -/
theorem ch_app (z : Nat → X) (n : Nat) : ∀ k, ch K E z (n + k) = K.add (ch K E z n) (ch K E (fun t => z (n + t)) k)
  | 0 => by
    show ch K E z n = K.add (ch K E z n) K.zero
    lib_ring
  | k + 1 => by
    show K.add (ch K E z (n + k)) (E (z (n + k)) (z (n + k + 1))) = K.add (ch K E z n) (K.add (ch K E (fun t => z (n + t)) k) (E (z (n + k)) (z (n + (k + 1)))))
    rw [ch_app z n k, Nat.add_assoc n k 1]
    generalize ch K E z n = a
    generalize ch K E (fun t => z (n + t)) k = b
    generalize E (z (n + k)) (z (n + (k + 1))) = c
    lib_ring

variable (hE : Pl K ad sb E)

include hE in
theorem pair (u v : Nat → X) : ∀ n, K.add (ch K E (fun t => ad (u t) (v t)) n) (ch K E (fun t => sb (u t) (v t)) n) = K.add (tw K (ch K E u n)) (tw K (ch K E v n))
  | 0 => by
    show K.add K.zero K.zero = K.add (K.add K.zero K.zero) (K.add K.zero K.zero)
    lib_ring
  | n + 1 => by
    have a := pair u v n
    have b := hE (u n) (v n) (u (n + 1)) (v (n + 1))
    show K.add (K.add (ch K E (fun t => ad (u t) (v t)) n) (E (ad (u n) (v n)) (ad (u (n + 1)) (v (n + 1))))) (K.add (ch K E (fun t => sb (u t) (v t)) n) (E (sb (u n) (v n)) (sb (u (n + 1)) (v (n + 1))))) =
      K.add (tw K (K.add (ch K E u n) (E (u n) (u (n + 1))))) (tw K (K.add (ch K E v n) (E (v n) (v (n + 1)))))
    refine Eq.trans (b := K.add (K.add (ch K E (fun t => ad (u t) (v t)) n) (ch K E (fun t => sb (u t) (v t)) n)) (K.add (E (ad (u n) (v n)) (ad (u (n + 1)) (v (n + 1)))) (E (sb (u n) (v n)) (sb (u (n + 1)) (v (n + 1)))))) (by lib_ring) ?_
    rw [a, b]
    unfold tw
    lib_ring

/-- the path of 2 T slices: u + v, then u − v -/
def Dp (z u v : Nat → X) (T : Nat) : Prop := (∀ t, t ≤ T → z t = ad (u t) (v t)) ∧ (∀ t, t ≤ T → z (T + t) = sb (u t) (v t))

include hE in
/-- **the form of the doubled box** -/
theorem dbl (z u v : Nat → X) (T : Nat) (h : Dp ad sb z u v T) : ch K E z (T + T) = K.add (tw K (ch K E u T)) (tw K (ch K E v T)) := by
  rw [ch_app K E z T T, ch_cg K E z (fun t => ad (u t) (v t)) T h.1, ch_cg K E (fun t => z (T + t)) (fun t => sb (u t) (v t)) T h.2]
  exact pair K ad sb E hE u v T

/-- **the closing conditions**: if u is periodic and v changes its sign after T steps, the two formulas agree at the time T and the path closes after 2 T steps -/
theorem close (ng : X → X) (e1 : ∀ x y, ad x (ng y) = sb x y) (e2 : ∀ x y, sb x (ng y) = ad x y) (u v : Nat → X) (T : Nat) (hu : u T = u 0) (hv : v T = ng (v 0)) :
    ad (u T) (v T) = sb (u 0) (v 0) ∧ sb (u T) (v T) = ad (u 0) (v 0) := by
  rw [hu, hv]
  exact ⟨e1 _ _, e2 _ _⟩
end

end DblForm
#print axioms DblForm.pl_add
#print axioms DblForm.pl_mul
#print axioms DblForm.pl_zero
#print axioms DblForm.pl_sm
#print axioms DblForm.qn_pl
#print axioms DblForm.pl_qn
#print axioms DblForm.ch_cg
#print axioms DblForm.ch_app
#print axioms DblForm.pair
#print axioms DblForm.dbl
#print axioms DblForm.close
