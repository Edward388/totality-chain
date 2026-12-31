/-
  ym/FormPow — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47l-1): the trace of a power of a kernel from below by a
  trial vector, for finite weighted sums.
  V ≥ 0 is a kernel with symmetric powers, u ≥ 0 a trial vector with Σ u² ≤ 1, q(M) = Σ_x Σ_y u(x) M(x,y) u(y), i_0 = 0, i_(j+1) = 2 i_j + 1.
    law      V^(b+a+2) = V^(a+1) V^(b+1) (the index counts from 0)
    dbl      q(M)² ≤ q(M M)
    last     q(M)² ≤ tr (M M)
    main     **q(V)^(2^(j+1)) ≤ tr V^(2^(j+1))**
  The form of the same statement for polynomial codes is in ym/OpPow.  Finite sums over an ordered commutative ring with Rt.
  Lean 4 core only, no axioms.
-/
import ym.BlockCS

namespace FormPow

open YMChain UVRec GaussSum CellLoss PathShift CubeMono
open BlockCS (cs1)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (l : List A) (V : A → A → R)

/-- **the semigroup law** -/
theorem law (b : Nat) : ∀ a x y, pow K w V l (b + a + 1) x y = I K w l (fun z => K.mul (pow K w V l a x z) (pow K w V l b z y))
  | 0, _, _ => rfl
  | a + 1, x, y => by
    show I K w l (fun z => K.mul (V x z) (pow K w V l (b + a + 1) z y)) = I K w l (fun z => K.mul (I K w l (fun t => K.mul (V x t) (pow K w V l a t z))) (pow K w V l b z y))
    have e1 : ∀ z, K.mul (V x z) (pow K w V l (b + a + 1) z y) = I K w l (fun t => K.mul (V x z) (K.mul (pow K w V l a z t) (pow K w V l b t y))) := fun z => by
      rw [law b a z y, I_c]
    have e2 : ∀ z, K.mul (I K w l (fun t => K.mul (V x t) (pow K w V l a t z))) (pow K w V l b z y) = I K w l (fun t => K.mul (V x t) (K.mul (pow K w V l a t z) (pow K w V l b z y))) := fun z => by
      rw [K.mul_comm, ← I_c]
      exact I_cg K w l _ _ (fun t => by
        generalize pow K w V l b z y = p
        generalize pow K w V l a t z = q
        generalize V x t = r
        lib_ring)
    rw [I_cg K w l _ _ e1, I_cg K w l _ _ e2]
    exact I_sw K w l (fun z t => K.mul (V x z) (K.mul (pow K w V l a z t) (pow K w V l b t y)))

variable (u : A → R)
/-- the kernel applied to the vector -/
def ap (M : A → A → R) (x : A) : R := I K w l (fun y => K.mul (M x y) (u y))
/-- the quadratic form -/
def qf (M : A → A → R) : R := I K w l (fun x => K.mul (u x) (ap K w l u M x))
/-- the product of a kernel with itself -/
def sqm (M : A → A → R) (x y : A) : R := I K w l (fun z => K.mul (M x z) (M z y))

theorem ap_sq (M : A → A → R) (hs : ∀ x y, M x y = M y x) : qf K w l u (sqm K w l M) = I K w l (fun z => K.mul (ap K w l u M z) (ap K w l u M z)) := by
  let H : A → A → A → R := fun z x y => K.mul (K.mul (M z x) (u x)) (K.mul (M z y) (u y))
  have r : I K w l (fun z => K.mul (ap K w l u M z) (ap K w l u M z)) = I K w l (fun z => I K w l (fun x => I K w l (fun y => H z x y))) :=
    I_cg K w l _ _ (fun z => BlockCS.sq K w l _ _)
  have s : ∀ x, K.mul (u x) (ap K w l u (sqm K w l M) x) = I K w l (fun z => I K w l (fun y => H z x y)) := fun x => by
    have p : ∀ y, K.mul (u x) (K.mul (sqm K w l M x y) (u y)) = I K w l (fun z => H z x y) := fun y => by
      have c : K.mul (u x) (K.mul (sqm K w l M x y) (u y)) = K.mul (K.mul (u x) (u y)) (sqm K w l M x y) := by
        generalize sqm K w l M x y = q
        lib_ring
      rw [c]
      unfold sqm
      rw [← I_c]
      refine I_cg K w l _ _ (fun z => ?_)
      rw [hs x z]
      show _ = K.mul (K.mul (M z x) (u x)) (K.mul (M z y) (u y))
      generalize M z x = p1
      generalize M z y = p2
      lib_ring
    unfold ap
    rw [← I_c, I_cg K w l _ _ p]
    exact I_sw K w l (fun y z => H z x y)
  rw [r]
  unfold qf
  rw [I_cg K w l _ _ s]
  exact I_sw K w l (fun x z => I K w l (fun y => H z x y))

variable (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (u0 : ∀ z, O.le K.zero (u z)) (e1 : O.le (I K w l (fun x => K.mul (u x) (u x))) K.one)

include w0 u0 in
theorem ap_nn (M : A → A → R) (M0 : ∀ x y, O.le K.zero (M x y)) (x : A) : O.le K.zero (ap K w l u M x) :=
  I_nn K O w l w0 _ (fun y => O.mul_nonneg _ _ (M0 x y) (u0 y))

include rt h1 w0 u0 e1 in
/-- **one doubling** -/
theorem dbl (M : A → A → R) (M0 : ∀ x y, O.le K.zero (M x y)) (hs : ∀ x y, M x y = M y x) : O.le (K.mul (qf K w l u M) (qf K w l u M)) (qf K w l u (sqm K w l M)) := by
  have a0 := ap_nn K O w l u w0 u0 M M0
  have c := cs1 K O w l rt h1 w0 (fun x => K.mul (u x) (ap K w l u M x)) (fun x => K.mul (u x) (u x)) (fun x => K.mul (ap K w l u M x) (ap K w l u M x))
    (fun x => O.mul_nonneg _ _ (u0 x) (a0 x)) (fun x => TwistGap.sq0 K O _) (fun x => TwistGap.sq0 K O _) (fun x => TripleE.le_of_eq' K O _ _ (by
      generalize ap K w l u M x = p
      lib_ring))
  rw [ap_sq K w l u M hs]
  have n := I_nn K O w l w0 (fun x => K.mul (ap K w l u M x) (ap K w l u M x)) (fun x => TwistGap.sq0 K O _)
  refine O.le_trans _ _ _ c ?_
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ n (to_sub K O _ _ e1)) ?_
  lib_ring

include rt h1 w0 u0 e1 in
/-- **the last doubling** -/
theorem last (M : A → A → R) (M0 : ∀ x y, O.le K.zero (M x y)) (hs : ∀ x y, M x y = M y x) :
    O.le (K.mul (qf K w l u M) (qf K w l u M)) (I K w l (fun x => sqm K w l M x x)) := by
  refine O.le_trans _ _ _ (dbl K O w l u rt h1 w0 u0 e1 M M0 hs) ?_
  rw [ap_sq K w l u M hs]
  refine I_mo K O w l w0 _ _ (fun x => ?_)
  have c := cs1 K O w l rt h1 w0 (fun y => K.mul (M x y) (u y)) (fun y => K.mul (M x y) (M x y)) (fun y => K.mul (u y) (u y))
    (fun y => O.mul_nonneg _ _ (M0 x y) (u0 y)) (fun y => TwistGap.sq0 K O _) (fun y => TwistGap.sq0 K O _) (fun y => TripleE.le_of_eq' K O _ _ (by
      generalize M x y = p
      lib_ring))
  have n := I_nn K O w l w0 (fun y => K.mul (M x y) (M x y)) (fun y => TwistGap.sq0 K O _)
  have e : sqm K w l M x x = I K w l (fun y => K.mul (M x y) (M x y)) := I_cg K w l _ _ (fun y => by rw [hs y x])
  rw [e]
  refine O.le_trans _ _ _ c ?_
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ n (to_sub K O _ _ e1)) ?_
  lib_ring

/-- the indices of the powers 2^j -/
def ix : Nat → Nat
  | 0 => 0
  | j + 1 => ix j + ix j + 1
/-- x to the power 2^j -/
def sqn (x : R) : Nat → R
  | 0 => x
  | j + 1 => K.mul (sqn x j) (sqn x j)

theorem sqn_nn (x : R) (h : O.le K.zero x) : ∀ j, O.le K.zero (sqn K x j)
  | 0 => h
  | _ + 1 => TwistGap.sq0 K O _

theorem pow_dbl (j : Nat) (x y : A) : pow K w V l (ix (j + 1)) x y = sqm K w l (pow K w V l (ix j)) x y := law K w l V (ix j) (ix j) x y

theorem qf_cg (M M' : A → A → R) (h : ∀ x y, M x y = M' x y) : qf K w l u M = qf K w l u M' :=
  I_cg K w l _ _ (fun x => congrArg (K.mul (u x)) (I_cg K w l _ _ (fun y => by rw [h x y])))

variable (V0 : ∀ x y, O.le K.zero (V x y)) (sy : ∀ n x y, pow K w V l n x y = pow K w V l n y x)

include rt h1 w0 u0 e1 V0 sy in
theorem chain : ∀ j, O.le (sqn K (qf K w l u V) j) (qf K w l u (pow K w V l (ix j)))
  | 0 => O.le_refl _
  | j + 1 => by
    have p0 := pow_nn K O w V l w0 V0 (ix j)
    have q0 : O.le K.zero (sqn K (qf K w l u V) j) := sqn_nn K O _ (I_nn K O w l w0 _ (fun x => O.mul_nonneg _ _ (u0 x) (ap_nn K O w l u w0 u0 V V0 x))) j
    have i := chain j
    rw [qf_cg K w l u _ _ (pow_dbl K w l V j)]
    exact O.le_trans _ _ _ (PlaqMove.mul_sq K O _ _ _ _ q0 (O.le_trans _ _ _ q0 i) i i) (dbl K O w l u rt h1 w0 u0 e1 _ p0 (sy (ix j)))

include rt h1 w0 u0 e1 V0 sy in
/-- **the trace of a power from below** -/
theorem main (j : Nat) : O.le (sqn K (qf K w l u V) (j + 1)) (I K w l (fun x => pow K w V l (ix (j + 1)) x x)) := by
  have p0 := pow_nn K O w V l w0 V0 (ix j)
  have q0 : O.le K.zero (sqn K (qf K w l u V) j) := sqn_nn K O _ (I_nn K O w l w0 _ (fun x => O.mul_nonneg _ _ (u0 x) (ap_nn K O w l u w0 u0 V V0 x))) j
  have i := chain K O w l V u rt h1 w0 u0 e1 V0 sy j
  rw [I_cg K w l _ _ (fun x => pow_dbl K w l V j x x)]
  exact O.le_trans _ _ _ (PlaqMove.mul_sq K O _ _ _ _ q0 (O.le_trans _ _ _ q0 i) i i) (last K O w l u rt h1 w0 u0 e1 _ p0 (sy (ix j)))

end FormPow

#print axioms FormPow.law
#print axioms FormPow.dbl
#print axioms FormPow.last
#print axioms FormPow.main
