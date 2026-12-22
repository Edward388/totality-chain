/-
  T330 piece 2560. found/Pnp2560 -- W59 closed: a linear lower bound for AND_n from t MOD_6 linear forms.
  If the input enters only through t MOD_6 linear forms (any output function F of the list of their values mod 6)
  and the result is AND_n, then n < 10(t+1) (and_linear). Proof: the columns of the forms (coordinate i of column j
  is the coefficient of x_j in form i) are zero-sum free -- a nonempty set of inputs whose columns sum to 0 mod 6
  can be switched off without changing any form, while AND_n changes -- and Pnp2559.zsf_bound bounds their number.
  This improves Pnp2556.and_lowerF (n < (2t+3^k)(t+1)) to linear and needs no condition on t.
    * getI, ssA, sw_off, ss_getI, zz_one, md_off, map_eq, and_true', and_false', cols_zsf, and_linear.
  CIC dependence: none.
-/
import found.Pnp2559
import found.Pnp2556
namespace Found.Pnp2560
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open Found.Pnp2468 (andB shx)
open Found.Pnp2557 (zz sh p6)
open Found.Pnp2558 (ZSF ss)

/-- Form i of the list (0 past the end). -/
def getI : List (Nat -> Nat) -> Nat -> (Nat -> Nat)
  | [], _ => fun _ => 0
  | a :: _, 0 => a
  | _ :: L, i + 1 => getI L i

/-- sum_{j<n, s j} a j. -/
def ssA (a : Nat -> Nat) (s : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => ssA a s n + cond (s n) (a n) 0

theorem idS (p q r : Nat) : p + q + r = p + r + q := by lib_nat

theorem sw_off (a : Nat -> Nat) (s : Nat -> Bool) : forall n : Nat,
    sw a (fun _ => true) n = sw a (fun j => !(s j)) n + ssA a s n
  | 0 => rfl
  | n + 1 => by
    show sw a (fun _ => true) n + a n = sw a (fun j => !(s j)) n + cond (!(s n)) (a n) 0 + (ssA a s n + cond (s n) (a n) 0)
    rw [sw_off a s n]
    cases s n with
    | true => show sw a (fun j => !(s j)) n + ssA a s n + a n = sw a (fun j => !(s j)) n + 0 + (ssA a s n + a n); lib_nat
    | false => show sw a (fun j => !(s j)) n + ssA a s n + a n = sw a (fun j => !(s j)) n + a n + (ssA a s n + 0); lib_nat

theorem ss_getI (as : List (Nat -> Nat)) (s : Nat -> Bool) (i : Nat) : forall n : Nat,
    ss (fun j i => getI as i j) s n i = ssA (getI as i) s n
  | 0 => rfl
  | n + 1 => by
    show ss (fun j i => getI as i j) s n i + cond (s n) (getI as i n) 0 = ssA (getI as i) s n + cond (s n) (getI as i n) 0
    rw [ss_getI as s i n]

theorem zz_one : forall (t : Nat) (v : Nat -> Nat), zz t v = 1 -> forall i, i < t -> md 6 (v i) = 0
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t + 1, v, h, i, hi => by
    have h' : cond (Nat.beq (md 6 (v 0)) 0) (zz t (sh v)) 0 = 1 := h
    cases hb : Nat.beq (md 6 (v 0)) 0 with
    | false => rw [hb] at h'; exact Nat.noConfusion h'
    | true =>
      rw [hb] at h'
      cases i with
      | zero => exact LibMod.beq_true hb
      | succ i => exact zz_one t (sh v) h' i (Nat.lt_of_succ_lt_succ hi)

theorem md_off (u w : Nat) (hw : md 6 w = 0) : md 6 (u + w) = md 6 u := by
  rw [LibMod.md_add p6, hw, Nat.add_zero, LibMod.md_md p6]

theorem map_eq (n : Nat) (x y : Nat -> Bool) : forall L : List (Nat -> Nat),
    (forall i, i < L.length -> md 6 (sw (getI L i) x n) = md 6 (sw (getI L i) y n)) ->
    L.map (fun a => md 6 (sw a x n)) = L.map (fun a => md 6 (sw a y n))
  | [], _ => rfl
  | a :: L, h => by
    show md 6 (sw a x n) :: L.map (fun a => md 6 (sw a x n)) = md 6 (sw a y n) :: L.map (fun a => md 6 (sw a y n))
    have h0 : md 6 (sw a x n) = md 6 (sw a y n) := h 0 (Nat.zero_lt_succ _)
    rw [h0, map_eq n x y L (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem and_true' : forall n : Nat, andB n (fun _ => true) = true
  | 0 => rfl
  | n + 1 => by show (true && andB n (fun _ => true)) = true; rw [and_true' n]; rfl

theorem and_false' : forall (n : Nat) (y : Nat -> Bool) (j : Nat), j < n -> y j = false -> andB n y = false
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, y, 0, _, hy => by show (y 0 && andB n (shx y)) = false; rw [hy]; rfl
  | n + 1, y, j + 1, hj, hy => by
    show (y 0 && andB n (shx y)) = false
    rw [and_false' n (shx y) j (Nat.lt_of_succ_lt_succ hj) hy]
    cases y 0 <;> rfl

/-- The columns of forms computing AND_n are zero-sum free. -/
theorem cols_zsf (n : Nat) (as : List (Nat -> Nat)) (F : List Nat -> Bool)
    (h : forall x : Nat -> Bool, F (as.map (fun a => md 6 (sw a x n))) = andB n x) :
    ZSF (as.length + 1) (fun j i => getI as i j) n := by
  intro s hs j hj
  cases hsj : s j with
  | false => rfl
  | true =>
    exfalso
    have hm : forall i, i < as.length -> md 6 (sw (getI as i) (fun _ => true) n) =
        md 6 (sw (getI as i) (fun k => !(s k)) n) := fun i hi => by
      rw [sw_off (getI as i) s n]
      apply md_off
      rw [<- ss_getI as s i n]
      exact zz_one (as.length + 1) _ hs i (Nat.lt_succ_of_lt hi)
    have e := map_eq n (fun _ => true) (fun k => !(s k)) as hm
    have h1 := h (fun _ => true)
    have h2 := h (fun k => !(s k))
    rw [e, h2, and_true'] at h1
    rw [and_false' n (fun k => !(s k)) j hj (by show (!(s j)) = false; rw [hsj]; rfl)] at h1
    exact Bool.noConfusion h1

/-- **W59: linear bound.** Any function of t MOD_6 linear forms computing AND_n has n < 10(t+1). -/
theorem and_linear (n : Nat) (as : List (Nat -> Nat)) (F : List Nat -> Bool)
    (h : forall x : Nat -> Bool, F (as.map (fun a => md 6 (sw a x n))) = andB n x) :
    n < 10 * (as.length + 1) :=
  Found.Pnp2559.zsf_bound as.length (fun j i => getI as i j) n (cols_zsf n as F h)

end Found.Pnp2560

#print axioms Found.Pnp2560.idS
#print axioms Found.Pnp2560.sw_off
#print axioms Found.Pnp2560.ss_getI
#print axioms Found.Pnp2560.zz_one
#print axioms Found.Pnp2560.md_off
#print axioms Found.Pnp2560.map_eq
#print axioms Found.Pnp2560.and_true'
#print axioms Found.Pnp2560.and_false'
#print axioms Found.Pnp2560.cols_zsf
#print axioms Found.Pnp2560.and_linear
