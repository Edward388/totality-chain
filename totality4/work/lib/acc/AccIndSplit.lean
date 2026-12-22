import lib.acc.AccDepGen
import lib.acc.AccZsBlk
/-
  lib/acc/AccIndSplit.lean — T46 shared library, P vs NP cell 5' (round 424, wall W60: indicator normal form). Every
  bottom gate t with map hb t is replaced by six indicator gates 6t+v (v < 6) with the same weights (ab6) and the
  0/1 map [y ≡ v mod 6] (hb6); the first layer gets weights w i t * hb t v on gate 6t+v (w6) and fan-in range 6R.
  The first-layer sums are unchanged exactly (sel6: for y < 6 only v = y survives; gsum6: a sum over 6R is a sum
  of blocks of six), so split_lay holds, and split_circ: a circuit computing MOD_q stays one with indicator bottom
  gates (same depth, same bottom fan-ins).
    gsum6, sel6, dm6, split_lay, split_circ
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccIndSplit
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccZsBlk (gsum_shift)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay lay up outT up_congr)

def ab6 (ab : Nat → Nat → Nat) : Nat → Nat → Nat := fun s => ab (dv 6 s)
def hb6 : Nat → Nat → Nat := fun s y => cond (Nat.beq (md 6 y) (md 6 s)) 1 0
def w6 (w hb : Nat → Nat → Nat) : Nat → Nat → Nat := fun i s => w i (dv 6 s) * hb (dv 6 s) (md 6 s)

theorem gsum6 (f : Nat → Nat) : ∀ R, gsum f (6 * R) = gsum (fun t => gsum (fun v => f (6 * t + v)) 6) R
  | 0 => rfl
  | R + 1 => by
    show gsum f (6 * R + 6) = gsum (fun t => gsum (fun v => f (6 * t + v)) 6) R + gsum (fun v => f (6 * R + v)) 6
    rw [gsum_shift f (6 * R) 6, gsum6 f R]

theorem sel6 (A : Nat → Nat) (y : Nat) (hy : y < 6) : gsum (fun v => A v * cond (Nat.beq y v) 1 0) 6 = A y :=
  match y, hy with
  | 0, _ => by
    show 0 + A 0 * 1 + A 1 * 0 + A 2 * 0 + A 3 * 0 + A 4 * 0 + A 5 * 0 = A 0
    lib_nat
  | 1, _ => by
    show 0 + A 0 * 0 + A 1 * 1 + A 2 * 0 + A 3 * 0 + A 4 * 0 + A 5 * 0 = A 1
    lib_nat
  | 2, _ => by
    show 0 + A 0 * 0 + A 1 * 0 + A 2 * 1 + A 3 * 0 + A 4 * 0 + A 5 * 0 = A 2
    lib_nat
  | 3, _ => by
    show 0 + A 0 * 0 + A 1 * 0 + A 2 * 0 + A 3 * 1 + A 4 * 0 + A 5 * 0 = A 3
    lib_nat
  | 4, _ => by
    show 0 + A 0 * 0 + A 1 * 0 + A 2 * 0 + A 3 * 0 + A 4 * 1 + A 5 * 0 = A 4
    lib_nat
  | 5, _ => by
    show 0 + A 0 * 0 + A 1 * 0 + A 2 * 0 + A 3 * 0 + A 4 * 0 + A 5 * 1 = A 5
    lib_nat
  | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

theorem dm6 (t v : Nat) (hv : v < 6) : md 6 (6 * t + v) = v ∧ dv 6 (6 * t + v) = t := md_unique hv rfl

/-- **The first layer over indicator gates equals the original layer.** -/
theorem split_lay (n R : Nat) (ab hb w h : Nat → Nat → Nat) (x : Nat → Bool) (i : Nat) :
    lay (6 * R) (w6 w hb) h (fun s => bv n (ab6 ab) hb6 s x) i = lay R w h (fun t => bv n ab hb t x) i := by
  show h i (md 6 (gsum (fun s => w6 w hb i s * bv n (ab6 ab) hb6 s x) (6 * R)))
    = h i (md 6 (gsum (fun t => w i t * hb t (md 6 (sw (ab t) x n))) R))
  rw [gsum6, gsum_congr _ (fun t => w i t * hb t (md 6 (sw (ab t) x n))) R (fun t _ => by
    rw [gsum_congr _ (fun v => (w i t * hb t v) * cond (Nat.beq (md 6 (sw (ab t) x n)) v) 1 0) 6 (fun v hv => by
      have d := dm6 t v hv
      show w i (dv 6 (6 * t + v)) * hb (dv 6 (6 * t + v)) (md 6 (6 * t + v))
          * cond (Nat.beq (md 6 (md 6 (sw (fun j => ab (dv 6 (6 * t + v)) j) x n))) (md 6 (6 * t + v))) 1 0 = _
      rw [d.1, d.2, md_md (by decide : 0 < 6)])]
    exact sel6 (fun v => w i t * hb t v) _ (md_lt (by decide : 0 < 6) _))]

/-- **Indicator normal form of a circuit.** -/
theorem split_circ (Q n R r : Nat) (ab hb w h : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool)
    (hc : ∀ x, outT T r ((R, w, h) :: L) (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∀ x, outT T r ((6 * R, w6 w hb, h) :: L) (fun s => bv n (ab6 ab) hb6 s x)
      = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0 := by
  intro x
  have e : gsum (up L (lay (6 * R) (w6 w hb) h (fun s => bv n (ab6 ab) hb6 s x))) r
      = gsum (up L (lay R w h (fun t => bv n ab hb t x))) r :=
    gsum_congr _ _ r (fun i _ => up_congr L _ _ (split_lay n R ab hb w h x) i)
  show T (md 6 (gsum (up L (lay (6 * R) (w6 w hb) h (fun s => bv n (ab6 ab) hb6 s x))) r)) = _
  rw [e]
  exact hc x

end LibAccIndSplit

#print axioms LibAccIndSplit.gsum6
#print axioms LibAccIndSplit.sel6
#print axioms LibAccIndSplit.dm6
#print axioms LibAccIndSplit.split_lay
#print axioms LibAccIndSplit.split_circ
