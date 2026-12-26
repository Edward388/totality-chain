/-
  T330 piece 2852. found/Pnp2852 -- W53s attack (b1b), step b1b-5b: parity filters on r masks.
  For a mask mu, zpm mu x m says that the number of zeros of x inside mu (below m) is even. Over F_3 it is the
  two-term polynomial t + t pmm_mu chi_mu (zpm_bit), so the conjunction over a list of r masks is a product with
  2^r terms (QP, ev_QP, len_QP), equal to 1 at the all-ones input (QP_one) and nonzero only where every mask has an
  even number of zeros (QP_ne). With w53_sp3 (Pnp2848): if every input with a zero and an even number of zeros in
  each of r masks is cut mod 3, then 2^m <= 2^r (1 + K + K^2) (w53_par). Pnp2846 is the case of one mask; parity
  colourings of the zero sets with r = o(m) masks are covered.
    * zpm, pmm, zpm_bit, zpmP, ev_zpmP, QP, ev_QP, len_QP, QP_one, bit_ne, mul_ne, QP_ne, w53_par.
  CIC dependence: none.
-/
import found.Pnp2851
import found.Pnp2848
namespace Found.Pnp2852
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2587 (F3 add mul bit chi evalL sgn)
open Found.Pnp2587.F3
open Found.Pnp2579 (Gate)
open Found.Pnp2588 (Poly zm chi_zm mulP ev_mulP len_mulP)

/-- zpm mu x m: the number of zeros of x inside mu, below m, is even. -/
def zpm (mu x : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | m + 1 => cond (mu m) (cond (x m) (zpm mu x m) (!zpm mu x m)) (zpm mu x m)

def pmm (mu : Nat -> Bool) : Nat -> F3
  | 0 => o
  | m + 1 => cond (mu m) (mul (pmm mu m) t) (pmm mu m)

theorem zpm_bit (mu x : Nat -> Bool) : forall m, bit (zpm mu x m) = add t (mul t (mul (pmm mu m) (chi mu x m)))
  | 0 => rfl
  | m + 1 => by
    show bit (cond (mu m) (cond (x m) (zpm mu x m) (!zpm mu x m)) (zpm mu x m)) =
      add t (mul t (mul (cond (mu m) (mul (pmm mu m) t) (pmm mu m)) (mul (chi mu x m) (sgn (mu m && x m)))))
    have ih := zpm_bit mu x m
    generalize pmm mu m = A at ih ⊢
    generalize chi mu x m = B at ih ⊢
    generalize zpm mu x m = b at ih ⊢
    generalize mu m = u
    generalize x m = c
    cases u <;> cases c <;> cases A <;> cases B <;> cases b <;> first | rfl | exact nomatch ih

def zpmP (m : Nat) (mu : Nat -> Bool) : Poly := [(t, zm), (mul t (pmm mu m), mu)]

theorem ev_zpmP (m : Nat) (mu x : Nat -> Bool) : evalL m (zpmP m mu) x = bit (zpm mu x m) := by
  show add (mul t (chi zm x m)) (add (mul (mul t (pmm mu m)) (chi mu x m)) z) = _
  rw [chi_zm, Found.Pnp2587.mul_one, Found.Pnp2587.add_zero, Found.Pnp2587.mul_assoc, zpm_bit]

def QP (m : Nat) : List (Nat -> Bool) -> Poly
  | [] => [(o, zm)]
  | mu :: mus => mulP (zpmP m mu) (QP m mus)

def allZ (m : Nat) (x : Nat -> Bool) : List (Nat -> Bool) -> Bool
  | [] => true
  | mu :: mus => zpm mu x m && allZ m x mus

theorem ev_QP (m : Nat) (x : Nat -> Bool) : forall mus : List (Nat -> Bool), evalL m (QP m mus) x = bit (allZ m x mus)
  | [] => by
    show add (mul o (chi zm x m)) z = o
    rw [chi_zm]
    rfl
  | mu :: mus => by
    show evalL m (mulP (zpmP m mu) (QP m mus)) x = bit (zpm mu x m && allZ m x mus)
    rw [ev_mulP, ev_zpmP, ev_QP m x mus]
    cases zpm mu x m <;> cases allZ m x mus <;> rfl

theorem len_QP (m : Nat) : forall mus : List (Nat -> Bool), (QP m mus).length = 2 ^ mus.length
  | [] => rfl
  | mu :: mus => by
    show (mulP (zpmP m mu) (QP m mus)).length = 2 ^ mus.length * 2
    rw [len_mulP, len_QP m mus]
    exact Nat.mul_comm 2 _

theorem zpm_one (mu : Nat -> Bool) (x : Nat -> Bool) : forall m, (forall k, k < m -> x k = true) -> zpm mu x m = true
  | 0, _ => rfl
  | m + 1, h => by
    show cond (mu m) (cond (x m) (zpm mu x m) (!zpm mu x m)) (zpm mu x m) = true
    rw [h m (Nat.lt_succ_self m), zpm_one mu x m (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    cases mu m <;> rfl

theorem allZ_one (m : Nat) (x : Nat -> Bool) (h : forall k, k < m -> x k = true) :
    forall mus : List (Nat -> Bool), allZ m x mus = true
  | [] => rfl
  | mu :: mus => by
    show (zpm mu x m && allZ m x mus) = true
    rw [zpm_one mu x m h, allZ_one m x h mus]
    rfl

theorem allZ_mem (m : Nat) (x : Nat -> Bool) : forall mus : List (Nat -> Bool), allZ m x mus = true ->
    forall mu, List.Mem mu mus -> zpm mu x m = true
  | [], _, _, h => nomatch h
  | mu :: mus, ha, nu, hm => by
    cases hm with
    | head => exact Found.Pnp2832.and_l _ _ ha
    | tail _ h' => exact allZ_mem m x mus (Found.Pnp2832.and_r _ _ ha) nu h'

/-- **Parity filters on r masks: 2^m <= 2^r (1 + K + K^2).** -/
theorem w53_par (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (mus : List (Nat -> Bool))
    (h3 : forall y, (forall mu, List.Mem mu mus -> zpm mu y m = true) -> LibAccDagAnd.andB y m = false ->
      Found.Pnp2832.cut3 m gs y = true) :
    2 ^ m ≤ 2 ^ mus.length * (1 + ((1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) +
      (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) * (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))))) := by
  rw [<- len_QP m mus]
  refine Found.Pnp2848.w53_sp3 m gs hp (QP m mus) (fun y hy => ?_) (fun y hq hA => ?_)
  · rw [ev_QP, allZ_one m y (fun k hk => Found.Pnp2832.andB_true y m k hk hy)]
    rfl
  · refine h3 y (allZ_mem m y mus ?_) hA
    rw [ev_QP] at hq
    cases e : allZ m y mus with
    | true => rfl
    | false => rw [e] at hq; exact absurd rfl hq

end Found.Pnp2852

#print axioms Found.Pnp2852.zpm_bit
#print axioms Found.Pnp2852.ev_zpmP
#print axioms Found.Pnp2852.ev_QP
#print axioms Found.Pnp2852.len_QP
#print axioms Found.Pnp2852.zpm_one
#print axioms Found.Pnp2852.allZ_one
#print axioms Found.Pnp2852.allZ_mem
#print axioms Found.Pnp2852.w53_par
