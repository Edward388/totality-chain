/-
  T330 piece 284. found/Pnp284 -- exponential bounds (route W, step W4c (2) (b)).

  EB f: f n <= 2^(c (n + 1)) for one constant c and all n. EB holds for constants, the identity
  and pow2, and is closed under sums, products, pointwise smaller functions and polynomial
  expressions applied to an EB function (eb_pe). Hence the step bound pxN of the one program for
  the exponential diagonal language (Pnp283) is EB (eb_pxN).
    * EB, mul_succ', eb_le, eb_const, eb_id, eb_pow2, eb_add, eb_mul, eb_pe, eb_ecost, eb_pxN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp283

namespace Found.Pnp284

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)

def EB (f : Nat -> Nat) : Prop := Exists fun c : Nat => forall n, f n <= pow2 (c * (n + 1))

theorem mul_succ' (c n : Nat) : c * (n + 1) = c * n + c := by lib_nat

theorem le_mul_succ (c n : Nat) : c <= c * (n + 1) := by
  rw [mul_succ']
  exact Nat.le_add_left c _

theorem eb_le (f g : Nat -> Nat) (h : forall n, f n <= g n) (hg : EB g) : EB f :=
  match hg with
  | Exists.intro c hc => Exists.intro c (fun n => Nat.le_trans (h n) (hc n))

theorem eb_const (k : Nat) : EB (fun _ => k) :=
  Exists.intro k (fun n => Nat.le_trans (Found.Owf73.le_pow2 k)
    (Found.Owf5.pow2_mono k _ (le_mul_succ k n)))

theorem eb_pow2 : EB pow2 :=
  Exists.intro 1 (fun n => Found.Owf5.pow2_mono n _ (by
    rw [mul_succ']
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm) (Nat.le_add_right _ _)))

theorem eb_id : EB (fun n => n) :=
  eb_le _ _ (fun n => Found.Owf73.le_pow2 n) eb_pow2

theorem e_add (a b n : Nat) : (a + b) * (n + 1) + 1 <= (a + b + 1) * (n + 1) := by
  have e : (a + b + 1) * (n + 1) = ((a + b) * (n + 1) + 1) + n := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem e_mul (a b n : Nat) : a * (n + 1) + b * (n + 1) = (a + b) * (n + 1) := by lib_nat

theorem eb_add (f g : Nat -> Nat) (hf : EB f) (hg : EB g) : EB (fun n => f n + g n) :=
  match hf, hg with
  | Exists.intro a ha, Exists.intro b hb => Exists.intro (a + b + 1) (fun n => by
    have q1 : pow2 (a * (n + 1)) <= pow2 ((a + b) * (n + 1)) :=
      Found.Owf5.pow2_mono _ _ (Nat.mul_le_mul_right _ (Nat.le_add_right a b))
    have q2 : pow2 (b * (n + 1)) <= pow2 ((a + b) * (n + 1)) :=
      Found.Owf5.pow2_mono _ _ (Nat.mul_le_mul_right _ (Nat.le_add_left b a))
    have s : f n + g n <= pow2 ((a + b) * (n + 1) + 1) :=
      Nat.add_le_add (Nat.le_trans (ha n) q1) (Nat.le_trans (hb n) q2)
    exact Nat.le_trans s (Found.Owf5.pow2_mono _ _ (e_add a b n)))

theorem eb_mul (f g : Nat -> Nat) (hf : EB f) (hg : EB g) : EB (fun n => f n * g n) :=
  match hf, hg with
  | Exists.intro a ha, Exists.intro b hb => Exists.intro (a + b) (fun n => by
    have s := Nat.mul_le_mul (ha n) (hb n)
    rw [<- Found.Owf5.pow2_add, e_mul] at s
    exact s)

theorem eb_pe (g : Nat -> Nat) (hg : EB g) : forall e : PE, EB (fun n => pe e (g n))
  | .x => hg
  | .c k => eb_const k
  | .add a b => eb_add _ _ (eb_pe g hg a) (eb_pe g hg b)
  | .mul a b => eb_mul _ _ (eb_pe g hg a) (eb_pe g hg b)

theorem eb_ecost (g : Nat -> Nat) (hg : EB g) (e : PE) : EB (fun n => Found.Pnp36.ecost e (g n)) :=
  eb_le _ _ (fun n => Nat.le_of_eq (Found.Pnp42.ecP_pe (g n) e).symm) (eb_pe g hg (Found.Pnp42.ecP e))

/-- The step bound of the one program for LX is exponential. -/
theorem eb_pxN (Fs : List (List Ins)) (cf : PE) : EB (Found.Pnp283.pxN Fs cf) := by
  have hL : EB (fun n => pow2 n + (n + 1)) := eb_add _ _ eb_pow2 (eb_add _ _ eb_id (eb_const 1))
  have h3 : EB (fun n => 3 * (pow2 n + (n + 1)) + 1) := eb_add _ _ (eb_mul _ _ (eb_const 3) hL) (eb_const 1)
  have hA : EB (fun n => 13 * pow2 n + 11 * n + 6 + (3 * (pow2 n + (n + 1)) + 1) + (3 * (pow2 n + (n + 1)) + 1)) :=
    eb_add _ _ (eb_add _ _ (eb_add _ _ (eb_add _ _ (eb_mul _ _ (eb_const 13) eb_pow2) (eb_mul _ _ (eb_const 11) eb_id))
      (eb_const 6)) h3) h3
  have hB : EB (fun n => Found.Owf132.bndN Fs.length cf (pow2 n + (n + 1)) (pow2 n + (n + 1))) :=
    eb_add _ _ (eb_add _ _ (eb_add _ _ (eb_add _ _ (eb_mul _ _ (eb_const 4) hL) (eb_const 2))
      (eb_mul _ _ (eb_const Fs.length) (eb_ecost _ hL cf))) (eb_add _ _ (eb_mul _ _ (eb_const 3) hL) (eb_const 1)))
      (eb_mul _ _ (eb_const Fs.length) (eb_add _ _ (eb_mul _ _ (eb_const 8) (eb_pe _ hL cf)) (eb_const 3)))
  exact eb_add _ _ hA (eb_add _ _ (eb_add _ _ (eb_mul _ _ (eb_const 14) hL) (eb_const 5)) hB)

end Found.Pnp284

#print axioms Found.Pnp284.mul_succ'
#print axioms Found.Pnp284.le_mul_succ
#print axioms Found.Pnp284.eb_le
#print axioms Found.Pnp284.eb_const
#print axioms Found.Pnp284.eb_pow2
#print axioms Found.Pnp284.eb_id
#print axioms Found.Pnp284.e_add
#print axioms Found.Pnp284.e_mul
#print axioms Found.Pnp284.eb_add
#print axioms Found.Pnp284.eb_mul
#print axioms Found.Pnp284.eb_pe
#print axioms Found.Pnp284.eb_ecost
#print axioms Found.Pnp284.eb_pxN
