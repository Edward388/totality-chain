/-
  ym/GramOp — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l9a): the operator T = B* B of a finite matrix B, for the field of ym/NeuField.
    op       T is linear and symmetric (NeuField.Op)
    quad     x · T x = Σ_p (B_p · x)²
    top      **if (B_p · x)² ≤ Σ_i C_pi x_i² and Σ_p C_pi ≤ M, then 1 − h T ≥ 0 for h M ≤ 1**
    Xm, ev_X, v_X, d_X   **when B and g are polynomials in the coordinates of a link of degree ≤ b and ≤ a, so is the field X_N, of degree ≤ a + N (b + b)**
  For the action of the box B is the covariant curl of the displacements at a fixed configuration; it is not written here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.NeuField
import ym.LinkAt

namespace GramOp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono NeuField
open CubLink (DegLe)
open LinkInv (dg_app dg_sc dg_mul)

variable {A B : Type} (L : List A) (R : List B)

theorem sm_sw (F : A → B → Q) : ∀ L : List A, sm ratR (fun i => sm ratR (fun p => F i p) R) L = sm ratR (fun p => sm ratR (fun i => F i p) L) R
  | [] => by
    have z : ∀ R : List B, sm ratR (fun _ => ratR.zero) R = ratR.zero := fun R => by
      induction R with
      | nil => rfl
      | cons p R ih =>
        show ratR.add ratR.zero (sm ratR (fun _ => ratR.zero) R) = ratR.zero
        rw [ih]
        lib_ring
    exact (z R).symm
  | i :: L => by
    show ratR.add (sm ratR (fun p => F i p) R) (sm ratR (fun i => sm ratR (fun p => F i p) R) L) = _
    rw [sm_sw F L, ← sm_ad]
    rfl

theorem sm_mono (f g : A → Q) (h : ∀ i, ratO.le (f i) (g i)) : ∀ L : List A, ratO.le (sm ratR f L) (sm ratR g L)
  | [] => ratO.le_refl _
  | i :: L => ratO.add_le_add _ _ _ _ (h i) (sm_mono f g h L)

section
variable (m : B → A → Q)

/-- **B* B** -/
def T (x : A → Q) (i : A) : Q := sm ratR (fun p => ratR.mul (m p i) (ip L (m p) x)) R

theorem ip_T (x y : A → Q) : ip L x (T L R m y) = sm ratR (fun p => ratR.mul (ip L (m p) x) (ip L (m p) y)) R := by
  have a : ip L x (T L R m y) = sm ratR (fun i => sm ratR (fun p => ratR.mul (ratR.mul (m p i) (x i)) (ip L (m p) y)) R) L := sm_cg ratR _ _ (fun i => by
    unfold T
    rw [← sm_sc]
    refine sm_cg ratR _ _ (fun p => ?_) R
    generalize ip L (m p) y = z
    lib_ring) L
  rw [a, sm_sw]
  refine sm_cg ratR _ _ (fun p => ?_) R
  have b : ratR.mul (ip L (m p) x) (ip L (m p) y) = ratR.mul (ip L (m p) y) (sm ratR (fun i => ratR.mul (m p i) (x i)) L) := ratR.mul_comm _ _
  rw [b, ← sm_sc]
  exact sm_cg ratR _ _ (fun i => ratR.mul_comm _ _) L

theorem op : Op L (T L R m) where
  cg := fun x y h i => sm_cg ratR _ _ (fun p => by rw [ip_cg L (m p) (m p) x y (fun _ => rfl) h]) R
  ad := fun x y i => by
    unfold T
    rw [← sm_ad]
    refine sm_cg ratR _ _ (fun p => ?_) R
    rw [ip_ad]
    generalize ip L (m p) x = u
    generalize ip L (m p) y = v
    lib_ring
  sc := fun c x i => by
    unfold T
    rw [← sm_sc]
    refine sm_cg ratR _ _ (fun p => ?_) R
    rw [ip_c]
    generalize ip L (m p) x = u
    lib_ring
  sa := fun x y => by
    rw [ip_sy, ip_T, ip_T]
    exact sm_cg ratR _ _ (fun p => ratR.mul_comm _ _) R

theorem quad (x : A → Q) : ip L x (T L R m x) = sm ratR (fun p => ratR.mul (ip L (m p) x) (ip L (m p) x)) R := ip_T L R m x x

/-- **1 − h T ≥ 0** -/
theorem top (C : B → A → Q) (M h : Q) (h0 : ratO.le ratR.zero h) (hM : ratO.le (ratR.mul h M) ratR.one)
    (hC : ∀ p x, ratO.le (ratR.mul (ip L (m p) x) (ip L (m p) x)) (sm ratR (fun i => ratR.mul (C p i) (ratR.mul (x i) (x i))) L))
    (hS : ∀ i, ratO.le (sm ratR (fun p => C p i) R) M) (x : A → Q) : ratO.le ratR.zero (ip L x (S1 (T L R m) h x)) := by
  have e : ip L x (S1 (T L R m) h x) = ratR.add (ip L x x) (ratR.mul (ratR.neg h) (ip L x (T L R m x))) := by
    show ip L x (fun i => ratR.add (x i) (ratR.mul (ratR.neg h) (T L R m x i))) = _
    rw [ip_ad, ip_c]
  have a : ratO.le (ip L x (T L R m x)) (ratR.mul M (ip L x x)) := by
    rw [quad]
    refine ratO.le_trans _ _ _ (sm_mono _ _ (fun p => hC p x) R) ?_
    rw [← sm_sw R (fun i p => ratR.mul (C p i) (ratR.mul (x i) (x i))) L]
    unfold ip I
    rw [← sm_sc]
    refine sm_mono _ _ (fun i => ?_) L
    have q : sm ratR (fun p => ratR.mul (C p i) (ratR.mul (x i) (x i))) R = ratR.mul (ratR.mul (x i) (x i)) (sm ratR (fun p => C p i) R) := by
      rw [← sm_sc]
      exact sm_cg ratR _ _ (fun p => ratR.mul_comm _ _) R
    rw [q]
    have s := ratO.mul_nonneg _ _ (SphPos.sq0 (x i)) (UVRec.to_sub ratR ratO _ _ (hS i))
    refine of_cert ratR ratO _ _ _ s ?_
    generalize sm ratR (fun p => C p i) R = z
    lib_ring
  rw [e]
  have b := ratO.mul_nonneg _ _ h0 (UVRec.to_sub ratR ratO _ _ a)
  have c := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hM) (ip_nn x L)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b c) ?_
  generalize ip L x (T L R m x) = z
  generalize ip L x x = y
  lib_ring
end

/-! ## polynomials in the coordinates of a link -/

def sP {K : Type} (f : K → MP) : List K → MP
  | [] => []
  | k :: l => mpAdd (f k) (sP f l)

section
variable (ρ : Nat → Q)

theorem ev_s {K : Type} (f : K → MP) : ∀ l : List K, evP ρ (sP f l) = sm ratR (fun k => evP ρ (f k)) l
  | [] => rfl
  | k :: l => by
    show evP ρ (mpAdd (f k) (sP f l)) = ratR.add (evP ρ (f k)) (sm ratR (fun k => evP ρ (f k)) l)
    rw [evP_add, ev_s f l]
    rfl

theorem v_s {K : Type} (f : K → MP) (h : ∀ k, MPIdent.VarsLt 4 (f k)) : ∀ l : List K, MPIdent.VarsLt 4 (sP f l)
  | [] => fun _ k => nomatch k
  | k :: l => MPIdent.vl_app (h k) (v_s f h l)

theorem d_s {K : Type} (f : K → MP) (D : Nat) (h : ∀ k, DegLe D (f k)) : ∀ l : List K, DegLe D (sP f l)
  | [] => fun _ k => nomatch k
  | k :: l => dg_app D _ _ (h k) (d_s f D h l)

theorem ev_k (c : Q) (P : MP) : evP ρ (mpMul (mpC c) P) = ratR.mul c (evP ρ P) := by
  rw [evP_mul]
  show ratR.mul (ratR.add (ratR.mul c ratR.one) ratR.zero) (evP ρ P) = _
  generalize evP ρ P = x
  lib_ring

variable (M : B → A → MP) (g : A → MP) (h : Q)

/-- T on polynomials -/
def Tm (x : A → MP) (i : A) : MP := sP (fun p => mpMul (M p i) (sP (fun j => mpMul (M p j) (x j)) L)) R
def pm : Nat → A → MP
  | 0 => g
  | n + 1 => fun i => mpAdd (pm n i) (mpMul (mpC (ratR.neg h)) (Tm L R M (pm n) i))
/-- **the field as a polynomial** -/
def Xm : Nat → A → MP
  | 0 => fun _ => []
  | n + 1 => fun i => mpAdd (Xm n i) (mpMul (mpC h) (pm L R M g h n i))

theorem ev_T (x : A → MP) (y : A → Q) (e : ∀ i, evP ρ (x i) = y i) (i : A) : evP ρ (Tm L R M x i) = T L R (fun p i => evP ρ (M p i)) y i := by
  unfold Tm T
  rw [ev_s]
  refine sm_cg ratR _ _ (fun p => ?_) R
  rw [evP_mul, ev_s]
  refine congrArg (ratR.mul (evP ρ (M p i))) (sm_cg ratR _ _ (fun j => ?_) L)
  rw [evP_mul, e]
  rfl

theorem ev_p : ∀ n i, evP ρ (pm L R M g h n i) = pw (T L R (fun p i => evP ρ (M p i))) h (fun i => evP ρ (g i)) n i
  | 0, _ => rfl
  | n + 1, i => by
    show evP ρ (mpAdd (pm L R M g h n i) (mpMul (mpC (ratR.neg h)) (Tm L R M (pm L R M g h n) i))) = ratR.add _ (ratR.mul (ratR.neg h) _)
    rw [evP_add, ev_k, ev_T L R ρ M _ _ (ev_p n), ev_p n i]
    rfl

/-- **its value** -/
theorem ev_X : ∀ n i, evP ρ (Xm L R M g h n i) = Xn (T L R (fun p i => evP ρ (M p i))) h (fun i => evP ρ (g i)) n i
  | 0, _ => rfl
  | n + 1, i => by
    show evP ρ (mpAdd (Xm L R M g h n i) (mpMul (mpC h) (pm L R M g h n i))) = ratR.add _ (ratR.mul h _)
    rw [evP_add, ev_k, ev_X n i, ev_p]
    rfl
end

section
variable (M : B → A → MP) (g : A → MP) (h : Q) (hM : ∀ p i, MPIdent.VarsLt 4 (M p i)) (hg : ∀ i, MPIdent.VarsLt 4 (g i))

include hM hg in
theorem v_p : ∀ n i, MPIdent.VarsLt 4 (pm L R M g h n i)
  | 0, i => hg i
  | n + 1, i => MPIdent.vl_app (v_p n i) (MPIdent.vl_mul (v_s _ (fun p => MPIdent.vl_mul (v_s _ (fun j => MPIdent.vl_mul (v_p n j) (hM p j)) L) (hM p i)) R) (MPIdent.vl_C 4 _))

include hM hg in
theorem v_X : ∀ n i, MPIdent.VarsLt 4 (Xm L R M g h n i)
  | 0, _ => fun _ k => nomatch k
  | n + 1, i => MPIdent.vl_app (v_X n i) (MPIdent.vl_mul (v_p L R M g h hM hg n i) (MPIdent.vl_C 4 _))
end

section
variable (M : B → A → MP) (g : A → MP) (h : Q) (a b : Nat) (hM : ∀ p i, DegLe b (M p i)) (hg : ∀ i, DegLe a (g i))

include hM hg in
theorem d_p : ∀ n i, DegLe (a + n * (b + b)) (pm L R M g h n i)
  | 0, i => PolyMap.dg_le _ _ (Nat.le_add_right a _) _ (hg i)
  | n + 1, i => by
    have e : a + (n + 1) * (b + b) = 0 + (b + (b + (a + n * (b + b)))) := by lib_nat
    have k : a + n * (b + b) ≤ a + (n + 1) * (b + b) := Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_refl _)) a
    refine dg_app _ _ _ (PolyMap.dg_le _ _ k _ (d_p n i)) ?_
    rw [e]
    exact dg_mul 0 _ _ (d_s _ _ (fun p => dg_mul b _ _ (d_s _ _ (fun j => dg_mul b _ _ (d_p n j) _ (hM p j)) L) _ (hM p i)) R) _ (PolyMap.dg_c 0 _)

include hM hg in
/-- **its degree** -/
theorem d_X : ∀ n i, DegLe (a + n * (b + b)) (Xm L R M g h n i)
  | 0, _ => fun _ k => nomatch k
  | n + 1, i => by
    have k : a + n * (b + b) ≤ a + (n + 1) * (b + b) := Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_refl _)) a
    refine dg_app _ _ _ (PolyMap.dg_le _ _ k _ (d_X n i)) (PolyMap.dg_le _ _ k _ ?_)
    have q := dg_mul 0 _ _ (d_p L R M g h a b hM hg n i) (mpC h) (PolyMap.dg_c 0 _)
    rw [Nat.zero_add] at q
    exact q
end

end GramOp
#print axioms GramOp.sm_sw
#print axioms GramOp.sm_mono
#print axioms GramOp.ip_T
#print axioms GramOp.op
#print axioms GramOp.quad
#print axioms GramOp.top
#print axioms GramOp.ev_s
#print axioms GramOp.v_s
#print axioms GramOp.d_s
#print axioms GramOp.ev_k
#print axioms GramOp.ev_T
#print axioms GramOp.ev_p
#print axioms GramOp.ev_X
#print axioms GramOp.v_p
#print axioms GramOp.v_X
#print axioms GramOp.d_p
#print axioms GramOp.d_X
