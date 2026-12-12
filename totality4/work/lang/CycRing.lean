/-
  lang/CycRing — T49 (general ℓ = m + 1): **the cyclotomic quotient R[C_ℓ]/(N), N = Σ_a σ^a**, as a ring of normal forms.
  For any commutative ring R (e.g. 𝔽_q) this is R[x]/(Φ_ℓ) when ℓ is prime; no field extension is needed.
    NN, tot, top, red      N, Σ_a v(a), the top index ℓ − 1, the normal form red u = u − u(top)·N
    gt_red, red_top        coordinates of red u; red u has top coordinate 0
    red_shift              vectors differing by a constant have the same normal form
    gt_mul_red             (red u)·v = u·v − u(top)·(Σv)·N coordinatewise (N·v = (Σv)·N)
    red_mul_left, red_mul_right, red_add, red_fix
    cyc                    the ring: {u // u(top) = 0}, u ⊕ v = u + v, u ⊗ v = red(u v), 1 = red(δ₀)
    qmap, qmap_add, qmap_mul, qmap_one, qmap_zero    u ↦ red u is a ring map R[C_ℓ] → cyc
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GroupRing
import lib.RingTac

namespace CycRing

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

variable {R : Type} (K : CRing R) (m : Nat)

/-- N = Σ_a σ^a. -/
def NN : V R (m + 1) := tb m (fun _ => K.one)
/-- Σ_a v(a). -/
def tot (v : V R (m + 1)) : R := sumK K (gt K m v) (L m)
/-- the top index ℓ − 1. -/
def top : Zp m := mk m m
/-- **normal form**: red u = u − u(top)·N. -/
def red (u : V R (m + 1)) : V R (m + 1) := tb m (fun a => K.add (gt K m u a) (K.neg (gt K m u (top m))))

theorem gt_red (u : V R (m + 1)) (a : Zp m) : gt K m (red K m u) a = K.add (gt K m u a) (K.neg (gt K m u (top m))) :=
  gt_tb K m _ a

theorem red_top (u : V R (m + 1)) : gt K m (red K m u) (top m) = K.zero := by
  rw [gt_red]; lib_ring

/-- vectors differing by a constant have the same normal form. -/
theorem red_shift (w w' : V R (m + 1)) (d : R) (h : ∀ a, gt K m w a = K.add (gt K m w' a) d) : red K m w = red K m w' :=
  ext K m _ _ (fun a => by rw [gt_red, gt_red, h a, h (top m)]; lib_ring)

theorem red_fix (u : V R (m + 1)) (hu : gt K m u (top m) = K.zero) : red K m u = u :=
  ext K m _ _ (fun a => by rw [gt_red, hu]; lib_ring)

theorem red_red (u : V R (m + 1)) : red K m (red K m u) = red K m u :=
  red_fix K m _ (red_top K m u)

/-- **(red u)·v = u·v − u(top)·(Σ v)** coordinatewise. -/
theorem gt_mul_red (u v : V R (m + 1)) (c : Zp m) :
    gt K m (gmul K m (red K m u) v) c = K.add (gt K m (gmul K m u v) c) (K.mul (K.neg (gt K m u (top m))) (tot K m v)) := by
  rw [gt_mul, gt_mul]
  have e1 : sumK K (fun a => K.mul (gt K m (red K m u) a) (gt K m v ((ring m).add c ((ring m).neg a)))) (L m) =
      sumK K (fun a => K.add (K.mul (gt K m u a) (gt K m v ((ring m).add c ((ring m).neg a))))
        (K.mul (K.neg (gt K m u (top m))) (gt K m v ((ring m).add c ((ring m).neg a))))) (L m) :=
    sumK_ext K _ _ (fun a => by rw [gt_red]; lib_ring) (L m)
  have e2 : sumK K (fun a => K.mul (K.neg (gt K m u (top m))) (gt K m v ((ring m).add c ((ring m).neg a)))) (L m) =
      K.mul (K.neg (gt K m u (top m))) (tot K m v) :=
    (mul_sumK K (K.neg (gt K m u (top m))) (fun a => gt K m v ((ring m).add c ((ring m).neg a))) (L m)).symm.trans
      (congrArg (K.mul (K.neg (gt K m u (top m)))) (flip K m (gt K m v) c))
  rw [e1, sumK_add, e2]

theorem red_mul_left (u v : V R (m + 1)) : red K m (gmul K m (red K m u) v) = red K m (gmul K m u v) :=
  red_shift K m _ _ _ (gt_mul_red K m u v)

theorem red_mul_right (u v : V R (m + 1)) : red K m (gmul K m u (red K m v)) = red K m (gmul K m u v) := by
  rw [gm_comm K m u (red K m v), red_mul_left, gm_comm]

theorem red_add (u v : V R (m + 1)) : red K m (gadd K m u v) = gadd K m (red K m u) (red K m v) :=
  ext K m _ _ (fun a => by
    unfold gadd
    rw [gt_red, gt_tb, gt_tb, gt_tb, gt_red, gt_red]
    lib_ring)

theorem top_add (u v : V R (m + 1)) (hu : gt K m u (top m) = K.zero) (hv : gt K m v (top m) = K.zero) :
    gt K m (gadd K m u v) (top m) = K.zero := by
  unfold gadd; rw [gt_tb, hu, hv]; lib_ring

theorem top_neg (u : V R (m + 1)) (hu : gt K m u (top m) = K.zero) : gt K m (gneg K m u) (top m) = K.zero := by
  unfold gneg; rw [gt_tb, hu]; lib_ring

theorem top_zero : gt K m (gzero K m) (top m) = K.zero := by
  unfold gzero; rw [gt_tb]

/-- the carrier: group-ring elements in normal form. -/
abbrev C : Type := {u : V R (m + 1) // gt K m u (top m) = K.zero}

def cadd (x y : C K m) : C K m := ⟨gadd K m x.val y.val, top_add K m _ _ x.property y.property⟩
def cneg (x : C K m) : C K m := ⟨gneg K m x.val, top_neg K m _ x.property⟩
def czero : C K m := ⟨gzero K m, top_zero K m⟩
def cone : C K m := ⟨red K m (gone K m), red_top K m _⟩
def cmul (x y : C K m) : C K m := ⟨red K m (gmul K m x.val y.val), red_top K m _⟩

theorem cext (x y : C K m) (h : x.val = y.val) : x = y := Subtype.ext h

/-- **the ring R[C_ℓ]/(N)**. -/
def cyc : CRing (C K m) where
  add := cadd K m
  mul := cmul K m
  neg := cneg K m
  zero := czero K m
  one := cone K m
  add_assoc := fun a b c => cext K m _ _ ((gring K m).add_assoc a.val b.val c.val)
  add_comm := fun a b => cext K m _ _ ((gring K m).add_comm a.val b.val)
  zero_add := fun a => cext K m _ _ ((gring K m).zero_add a.val)
  add_neg := fun a => cext K m _ _ ((gring K m).add_neg a.val)
  mul_assoc := fun a b c => cext K m _ _ (by
    show red K m (gmul K m (red K m (gmul K m a.val b.val)) c.val) = red K m (gmul K m a.val (red K m (gmul K m b.val c.val)))
    rw [red_mul_left, red_mul_right, gm_assoc])
  mul_comm := fun a b => cext K m _ _ (by
    show red K m (gmul K m a.val b.val) = red K m (gmul K m b.val a.val)
    rw [gm_comm])
  one_mul := fun a => cext K m _ _ (by
    show red K m (gmul K m (red K m (gone K m)) a.val) = a.val
    rw [red_mul_left, gm_one, red_fix K m _ a.property])
  distrib := fun a b c => cext K m _ _ (by
    show red K m (gmul K m a.val (gadd K m b.val c.val)) = gadd K m (red K m (gmul K m a.val b.val)) (red K m (gmul K m a.val c.val))
    rw [gm_dist, red_add])

/-- the quotient map R[C_ℓ] → R[C_ℓ]/(N). -/
def qmap (u : V R (m + 1)) : C K m := ⟨red K m u, red_top K m u⟩

theorem qmap_add (u v : V R (m + 1)) : qmap K m (gadd K m u v) = (cyc K m).add (qmap K m u) (qmap K m v) :=
  cext K m _ _ (red_add K m u v)

theorem qmap_mul (u v : V R (m + 1)) : qmap K m (gmul K m u v) = (cyc K m).mul (qmap K m u) (qmap K m v) :=
  cext K m _ _ (by
    show red K m (gmul K m u v) = red K m (gmul K m (red K m u) (red K m v))
    rw [red_mul_left, red_mul_right])

theorem qmap_one : qmap K m (gone K m) = (cyc K m).one := rfl

theorem qmap_zero : qmap K m (gzero K m) = (cyc K m).zero :=
  cext K m _ _ (red_fix K m _ (top_zero K m))

/-- **N maps to 0**. -/
theorem qmap_NN : qmap K m (NN K m) = (cyc K m).zero :=
  cext K m _ _ (ext K m _ _ (fun a => by
    show gt K m (red K m (NN K m)) a = gt K m (gzero K m) a
    unfold gzero NN
    rw [gt_red, gt_tb, gt_tb, gt_tb]
    lib_ring))

end CycRing

#print axioms CycRing.gt_red
#print axioms CycRing.red_top
#print axioms CycRing.red_shift
#print axioms CycRing.red_fix
#print axioms CycRing.red_red
#print axioms CycRing.gt_mul_red
#print axioms CycRing.red_mul_left
#print axioms CycRing.red_mul_right
#print axioms CycRing.red_add
#print axioms CycRing.top_add
#print axioms CycRing.top_neg
#print axioms CycRing.top_zero
#print axioms CycRing.cext
#print axioms CycRing.cyc
#print axioms CycRing.qmap_add
#print axioms CycRing.qmap_mul
#print axioms CycRing.qmap_one
#print axioms CycRing.qmap_zero
#print axioms CycRing.qmap_NN
