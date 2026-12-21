/-
  T330 piece 2239. found/Pnp2239 -- sums of natural numbers over els^m (gap reduction, window 5 side:
  combining the Schwartz-Zippel count over the weights with the sum-check count over the random points).

  tsum els m g sums g over the m-tuples of els (first coordinate outermost). It is monotone under a
  pointwise bound on tuples of length m (tsum_mono_len), additive (tsum_add), multiplies through a constant
  on the right (tsum_mul_r), and sums a constant to |els|^m times it (tsum_const). The zero count zc and the
  acceptance count acnt are tsums of 0/1 values (zc_tsum, acnt_tsum).
    * tsum, tsum_mono_len, tsum_add, tsum_mul_r, ar_p, tsum_const, zc_tsum, acnt_tsum.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2238

namespace Found.Pnp2239

set_option autoImplicit false

open Found.Pnp2228 (sumN cnt zc sumN_congr)
open Found.Pnp2229 (sumN_mul_r sumN_mono sumN_add sumN_const)
open Found.Pnp2231 (acnt)

variable {R : Type}

/-- The sum of g over the m-tuples of els. -/
def tsum (els : List R) : Nat -> (List R -> Nat) -> Nat
  | 0, g => g []
  | m + 1, g => sumN (fun a => tsum els m (fun xs => g (a :: xs))) els

theorem tsum_mono_len (els : List R) : forall (m : Nat) (g h : List R -> Nat),
    (forall x : List R, x.length = m -> g x <= h x) -> tsum els m g <= tsum els m h
  | 0, _, _, hl => hl [] rfl
  | m + 1, _, _, hl => sumN_mono _ _ (fun a => tsum_mono_len els m _ _ (fun xs hx => hl (a :: xs) (congrArg Nat.succ hx))) els

theorem tsum_add (els : List R) : forall (m : Nat) (g h : List R -> Nat),
    tsum els m (fun x => g x + h x) = tsum els m g + tsum els m h
  | 0, _, _ => rfl
  | m + 1, g, h => by
    show sumN (fun a => tsum els m (fun xs => g (a :: xs) + h (a :: xs))) els =
      sumN (fun a => tsum els m (fun xs => g (a :: xs))) els + sumN (fun a => tsum els m (fun xs => h (a :: xs))) els
    rw [sumN_congr _ _ (fun a => tsum_add els m (fun xs => g (a :: xs)) (fun xs => h (a :: xs))) els, sumN_add]

theorem tsum_mul_r (els : List R) (c : Nat) : forall (m : Nat) (g : List R -> Nat),
    tsum els m g * c = tsum els m (fun x => g x * c)
  | 0, _ => rfl
  | m + 1, g => by
    show sumN (fun a => tsum els m (fun xs => g (a :: xs))) els * c =
      sumN (fun a => tsum els m (fun xs => g (a :: xs) * c)) els
    rw [sumN_mul_r, sumN_congr _ _ (fun a => tsum_mul_r els c m (fun xs => g (a :: xs))) els]

theorem ar_p (N P c : Nat) : N * (P * c) = P * N * c := by lib_nat

theorem tsum_const (els : List R) (c : Nat) : forall m : Nat, tsum els m (fun _ => c) = els.length ^ m * c
  | 0 => (Nat.one_mul c).symm
  | m + 1 => by
    show sumN (fun _ => tsum els m (fun _ => c)) els = els.length ^ (m + 1) * c
    rw [sumN_congr _ _ (fun _ => tsum_const els c m) els, sumN_const, Nat.pow_succ, ar_p]

theorem zc_tsum (deq : R -> Bool) (els : List R) : forall (m : Nat) (P : List R -> R),
    zc deq els m P = tsum els m (fun x => cnt (deq (P x)))
  | 0, _ => rfl
  | m + 1, P => sumN_congr _ _ (fun a => zc_tsum deq els m (fun xs => P (a :: xs))) els

theorem acnt_tsum (els : List R) : forall (m : Nat) (Q : List R -> Bool), acnt els m Q = tsum els m (fun x => cnt (Q x))
  | 0, _ => rfl
  | m + 1, Q => sumN_congr _ _ (fun a => acnt_tsum els m (fun xs => Q (a :: xs))) els

end Found.Pnp2239

#print axioms Found.Pnp2239.tsum
#print axioms Found.Pnp2239.tsum_mono_len
#print axioms Found.Pnp2239.tsum_add
#print axioms Found.Pnp2239.tsum_mul_r
#print axioms Found.Pnp2239.ar_p
#print axioms Found.Pnp2239.tsum_const
#print axioms Found.Pnp2239.zc_tsum
#print axioms Found.Pnp2239.acnt_tsum
