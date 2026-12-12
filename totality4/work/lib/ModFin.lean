/-
  lib/ModFin.lean — T46 shared library: finite free modules R^n over a commutative ring (vectors Nat → R read on [0, n)),
  linear maps given by matrices, kernels, images, submodules, quotients as congruences (no Quot), exactness.
    VEq n x y               x = y on [0, n)
    vadd, vsmul, vneg, vzero
    Sub n W                 W is a submodule of R^n: 0, +, scalar multiples, respects VEq
    sub_neg, sub_sub        submodules are closed under negation and difference
    mvec_zero/add/smul/congr   A·0 = 0, A(x + y) = Ax + Ay, A(cx) = c·Ax, VEq n x y ⇒ Ax = Ay
    Ker m n A, ker_sub      the kernel of A : R^n → R^m is a submodule of R^n
    Img m n A, img_sub      the image is a submodule of R^m
    Cong n W x y            x ≡ y mod W  (x − y ∈ W); cong_refl/symm/trans, cong_add, cong_smul  (R^n / W as a congruence)
    ker_cong                x ≡ y mod ker A ↔ Ax = Ay on [0, m)  (A is well defined and injective on R^n / ker A)
    mvec_comp               A (B v) = (AB) v   (A m × n, B n × p)
    comp_zero_img_ker       AB = 0 ⇒ im B ⊆ ker A;  Exact m n p A B: ker A = im B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Matrix

namespace LibModFin
open DetChain LibSemi LibSum LibLegSum LibMat

variable {R : Type} (K : CRing R)

def VEq (n : Nat) (x y : Nat → R) : Prop := ∀ i, i < n → x i = y i

def vadd (x y : Nat → R) : Nat → R := fun i => K.add (x i) (y i)
def vsmul (c : R) (x : Nat → R) : Nat → R := fun i => K.mul c (x i)
def vneg (x : Nat → R) : Nat → R := fun i => K.neg (x i)
def vzero : Nat → R := fun _ => K.zero

/-- W is a submodule of R^n. -/
structure Sub (n : Nat) (W : (Nat → R) → Prop) : Prop where
  zero : W (vzero K)
  add : ∀ x y, W x → W y → W (vadd K x y)
  smul : ∀ c x, W x → W (vsmul K c x)
  congr : ∀ x y, VEq n x y → W x → W y

theorem veq_refl (n : Nat) (x : Nat → R) : VEq n x x := fun _ _ => rfl

theorem sub_neg {n : Nat} {W : (Nat → R) → Prop} (hW : Sub K n W) (x : Nat → R) (hx : W x) : W (vneg K x) :=
  hW.congr _ _ (fun i _ => by show K.mul (K.neg K.one) (x i) = K.neg (x i); lib_ring) (hW.smul (K.neg K.one) x hx)

theorem sub_sub {n : Nat} {W : (Nat → R) → Prop} (hW : Sub K n W) (x y : Nat → R) (hx : W x) (hy : W y) :
    W (vadd K x (vneg K y)) := hW.add _ _ hx (sub_neg K hW y hy)

/-! ## Matrices as linear maps -/

theorem mvec_zero (n : Nat) (A : Nat → Nat → R) (i : Nat) : mvec (toSemi K) n A (vzero K) i = K.zero := by
  show sum (toSemi K) (fun k => K.mul (A i k) K.zero) (rng n) = K.zero
  rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun k => by lib_ring)]
  exact sum_zero (toSemi K) _

theorem mvec_add (n : Nat) (A : Nat → Nat → R) (x y : Nat → R) (i : Nat) :
    mvec (toSemi K) n A (vadd K x y) i = K.add (mvec (toSemi K) n A x i) (mvec (toSemi K) n A y i) := by
  show sum (toSemi K) (fun k => K.mul (A i k) (K.add (x k) (y k))) (rng n)
    = K.add (sum (toSemi K) (fun k => K.mul (A i k) (x k)) (rng n)) (sum (toSemi K) (fun k => K.mul (A i k) (y k)) (rng n))
  exact (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (A i k) (K.add (x k) (y k)) = K.add (K.mul (A i k) (x k)) (K.mul (A i k) (y k)); lib_ring) (rng n)).trans
    (sum_add (toSemi K) (fun k => K.mul (A i k) (x k)) (fun k => K.mul (A i k) (y k)) (rng n))

theorem mvec_smul (n : Nat) (A : Nat → Nat → R) (c : R) (x : Nat → R) (i : Nat) :
    mvec (toSemi K) n A (vsmul K c x) i = K.mul c (mvec (toSemi K) n A x i) := by
  show sum (toSemi K) (fun k => K.mul (A i k) (K.mul c (x k))) (rng n)
    = K.mul c (sum (toSemi K) (fun k => K.mul (A i k) (x k)) (rng n))
  exact (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (A i k) (K.mul c (x k)) = K.mul c (K.mul (A i k) (x k)); lib_ring) (rng n)).trans
    (mul_sum (toSemi K) c (fun k => K.mul (A i k) (x k)) (rng n)).symm

theorem mvec_neg (n : Nat) (A : Nat → Nat → R) (x : Nat → R) (i : Nat) :
    mvec (toSemi K) n A (vneg K x) i = K.neg (mvec (toSemi K) n A x i) := by
  show sum (toSemi K) (fun k => K.mul (A i k) (K.neg (x k))) (rng n)
    = K.neg (sum (toSemi K) (fun k => K.mul (A i k) (x k)) (rng n))
  rw [← sum_neg K]
  apply sum_ext (toSemi K); intro k; lib_ring

theorem mvec_congr (n : Nat) (A : Nat → Nat → R) (x y : Nat → R) (h : VEq n x y) (i : Nat) :
    mvec (toSemi K) n A x i = mvec (toSemi K) n A y i :=
  sum_ext_mem (toSemi K) _ _ (rng n) (fun k hk => by
    show K.mul (A i k) (x k) = K.mul (A i k) (y k); rw [h k (LibBinom.mem_rng hk)])

/-- The kernel of A : R^n → R^m. -/
def Ker (m n : Nat) (A : Nat → Nat → R) (x : Nat → R) : Prop := ∀ i, i < m → mvec (toSemi K) n A x i = K.zero

/-- The image of A : R^n → R^m. -/
def Img (m n : Nat) (A : Nat → Nat → R) (y : Nat → R) : Prop := ∃ x, ∀ i, i < m → mvec (toSemi K) n A x i = y i

theorem ker_sub (m n : Nat) (A : Nat → Nat → R) : Sub K n (Ker K m n A) where
  zero := fun i _ => mvec_zero K n A i
  add := fun x y hx hy i hi => by rw [mvec_add, hx i hi, hy i hi]; lib_ring
  smul := fun c x hx i hi => by rw [mvec_smul, hx i hi]; lib_ring
  congr := fun x y h hx i hi => by rw [← mvec_congr K n A x y h i]; exact hx i hi

theorem img_sub (m n : Nat) (A : Nat → Nat → R) : Sub K m (Img K m n A) where
  zero := ⟨vzero K, fun i _ => mvec_zero K n A i⟩
  add := fun y y' ⟨x, hx⟩ ⟨x', hx'⟩ => ⟨vadd K x x', fun i hi => by
    rw [mvec_add, hx i hi, hx' i hi]; rfl⟩
  smul := fun c y ⟨x, hx⟩ => ⟨vsmul K c x, fun i hi => by rw [mvec_smul, hx i hi]; rfl⟩
  congr := fun y y' h ⟨x, hx⟩ => ⟨x, fun i hi => by rw [hx i hi]; exact h i hi⟩

/-! ## Quotients as congruences -/

/-- x ≡ y mod W. -/
def Cong (W : (Nat → R) → Prop) (x y : Nat → R) : Prop := W (vadd K x (vneg K y))

theorem cong_refl {n : Nat} {W : (Nat → R) → Prop} (hW : Sub K n W) (x : Nat → R) : Cong K W x x :=
  hW.congr _ _ (fun i _ => by show K.zero = K.add (x i) (K.neg (x i)); lib_ring) hW.zero

theorem cong_symm {n : Nat} {W : (Nat → R) → Prop} (hW : Sub K n W) {x y : Nat → R} (h : Cong K W x y) : Cong K W y x :=
  hW.congr _ _ (fun i _ => by show K.neg (K.add (x i) (K.neg (y i))) = K.add (y i) (K.neg (x i)); lib_ring) (sub_neg K hW _ h)

theorem cong_trans {n : Nat} {W : (Nat → R) → Prop} (hW : Sub K n W) {x y z : Nat → R}
    (h1 : Cong K W x y) (h2 : Cong K W y z) : Cong K W x z :=
  hW.congr _ _ (fun i _ => by
    show K.add (K.add (x i) (K.neg (y i))) (K.add (y i) (K.neg (z i))) = K.add (x i) (K.neg (z i)); lib_ring)
    (hW.add _ _ h1 h2)

theorem cong_add {n : Nat} {W : (Nat → R) → Prop} (hW : Sub K n W) {x y x' y' : Nat → R}
    (h1 : Cong K W x y) (h2 : Cong K W x' y') : Cong K W (vadd K x x') (vadd K y y') :=
  hW.congr _ _ (fun i _ => by
    show K.add (K.add (x i) (K.neg (y i))) (K.add (x' i) (K.neg (y' i)))
      = K.add (K.add (x i) (x' i)) (K.neg (K.add (y i) (y' i))); lib_ring)
    (hW.add _ _ h1 h2)

theorem cong_smul {n : Nat} {W : (Nat → R) → Prop} (hW : Sub K n W) (c : R) {x y : Nat → R}
    (h : Cong K W x y) : Cong K W (vsmul K c x) (vsmul K c y) :=
  hW.congr _ _ (fun i _ => by
    show K.mul c (K.add (x i) (K.neg (y i))) = K.add (K.mul c (x i)) (K.neg (K.mul c (y i))); lib_ring)
    (hW.smul c _ h)

/-- **x ≡ y mod ker A iff Ax = Ay**: A is well defined and injective on R^n / ker A. -/
theorem ker_cong (m n : Nat) (A : Nat → Nat → R) (x y : Nat → R) :
    Cong K (Ker K m n A) x y ↔ VEq m (mvec (toSemi K) n A x) (mvec (toSemi K) n A y) := by
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have t := h i hi
    rw [mvec_add, mvec_neg] at t
    have q : mvec (toSemi K) n A x i
        = K.add (K.add (mvec (toSemi K) n A x i) (K.neg (mvec (toSemi K) n A y i))) (mvec (toSemi K) n A y i) := by lib_ring
    rw [q, t]; lib_ring
  · rw [mvec_add, mvec_neg, h i hi]; lib_ring

/-! ## Composition and exactness -/

theorem mvec_comp (n p : Nat) (A B : Nat → Nat → R) (v : Nat → R) (i : Nat) :
    mvec (toSemi K) n A (mvec (toSemi K) p B v) i
      = sum (toSemi K) (fun l => K.mul (sum (toSemi K) (fun k => K.mul (A i k) (B k l)) (rng n)) (v l)) (rng p) := by
  show sum (toSemi K) (fun k => K.mul (A i k) (sum (toSemi K) (fun l => K.mul (B k l) (v l)) (rng p))) (rng n) = _
  refine (sum_ext (toSemi K) (fun k => K.mul (A i k) (sum (toSemi K) (fun l => K.mul (B k l) (v l)) (rng p)))
    (fun k => sum (toSemi K) (fun l => K.mul (A i k) (K.mul (B k l) (v l))) (rng p))
    (fun k => mul_sum (toSemi K) _ _ _) (rng n)).trans ?_
  refine (sum_swap (toSemi K) (fun k l => K.mul (A i k) (K.mul (B k l) (v l))) (rng p) (rng n)).trans ?_
  apply sum_ext (toSemi K); intro l
  exact (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (A i k) (K.mul (B k l) (v l)) = K.mul (K.mul (A i k) (B k l)) (v l); lib_ring) (rng n)).trans
    (sum_mul (toSemi K) (v l) (fun k => K.mul (A i k) (B k l)) (rng n)).symm

/-- **AB = 0 ⇒ im B ⊆ ker A.** -/
theorem comp_zero_img_ker (m n p : Nat) (A B : Nat → Nat → R)
    (hAB : ∀ i l, i < m → l < p → sum (toSemi K) (fun k => K.mul (A i k) (B k l)) (rng n) = K.zero)
    (y : Nat → R) (hy : Img K n p B y) : Ker K m n A y := by
  obtain ⟨v, hv⟩ := hy
  intro i hi
  rw [← mvec_congr K n A _ _ hv i, mvec_comp]
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng p) (fun l hl => by
    show K.mul _ (v l) = K.zero
    rw [hAB i l hi (LibBinom.mem_rng hl)]; lib_ring)]
  exact sum_zero (toSemi K) _

/-- R^p →B R^n →A R^m is exact at R^n. -/
def Exact (m n p : Nat) (A B : Nat → Nat → R) : Prop := ∀ y, Ker K m n A y ↔ Img K n p B y

theorem exact_comp_zero (m n p : Nat) (A B : Nat → Nat → R) (h : Exact K m n p A B) (v : Nat → R) (i : Nat) (hi : i < m) :
    mvec (toSemi K) n A (mvec (toSemi K) p B v) i = K.zero :=
  ((h _).2 ⟨v, fun _ _ => rfl⟩) i hi

end LibModFin

#print axioms LibModFin.veq_refl
#print axioms LibModFin.sub_neg
#print axioms LibModFin.sub_sub
#print axioms LibModFin.mvec_zero
#print axioms LibModFin.mvec_add
#print axioms LibModFin.mvec_smul
#print axioms LibModFin.mvec_neg
#print axioms LibModFin.mvec_congr
#print axioms LibModFin.ker_sub
#print axioms LibModFin.img_sub
#print axioms LibModFin.cong_refl
#print axioms LibModFin.cong_symm
#print axioms LibModFin.cong_trans
#print axioms LibModFin.cong_add
#print axioms LibModFin.cong_smul
#print axioms LibModFin.ker_cong
#print axioms LibModFin.mvec_comp
#print axioms LibModFin.comp_zero_img_ker
#print axioms LibModFin.exact_comp_zero
