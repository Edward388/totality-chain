/-
  T330 piece 2580. found/Pnp2580 -- W53 attack (d), step D5e: evaluation at w^{1 + s}.
  Put z_j = w^{1 + s_j} (zs). The product of the z_j is w^{n + |s|} (prod_zs). A factor 1 + beta z_j with beta in
  {0, w, w^2} is 1 (beta = 0) or beta times the indicator of s_j = first component of beta (fct). So each term of
  Pnp2579.ext_id is a constant times the indicator of a subcube (prod_ind). Taking first components, the XOR of
  the subcube indicators of tsOf (at most 3t + 1 terms) is the first component of w^{n + |s|} (hF_circ).
    * zs, isz, Adm, kl, gam, tsOf, idW, wp_one_c, prod_zs, fct, m4, prod_ind, fst_mul_bit, fst_sumZ, adm_b1,
      adm_allD, hF_circ, len_tsOf.
  CIC dependence: none.
-/
import found.Pnp2579
import found.Pnp2575
namespace Found.Pnp2580
set_option autoImplicit false
open Found.Pnp2576 (F4 add mul one zero om bit prodF prod_congr wp)
open Found.Pnp2578 (om2 wp_add wp_val)
open Found.Pnp2579 (Gate xorG Ds allD descs sumZ b1 dbl ext_id)
open Found.Pnp2567 (Tm)
open Found.Pnp2565 (xorL)
open Found.Pnp2572 (ind indK)

def zs (s : Nat -> Bool) (j : Nat) : F4 := cond (s j) om2 om
def isz (b : F4) : Bool := !b.1 && !b.2
def Adm (b : F4) : Prop := b = zero \/ b = om \/ b = om2

def kl (be : Nat -> F4) : Nat -> List Nat
  | 0 => []
  | n + 1 => cond (isz (be n)) (kl be n) (n :: kl be n)

def gam (be : Nat -> F4) : Nat -> F4
  | 0 => one
  | n + 1 => mul (gam be n) (cond (isz (be n)) one (be n))

def tsOf (n : Nat) : List Ds -> List Tm
  | [] => []
  | d :: ds => cond (mul d.1 (gam d.2 n)).1 ((kl d.2 n, fun j => (d.2 j).1) :: tsOf n ds) (tsOf n ds)

theorem idW (n W c : Nat) : (n + 1) + (W + c) = (n + W) + (1 + c) := by lib_nat

theorem wp_one_c (b : Bool) : wp (1 + cond b 1 0) = cond b om2 om := by cases b <;> rfl

theorem prod_zs (s : Nat -> Bool) : forall n : Nat, prodF (zs s) n = wp (n + Found.Pnp2566.wt s n)
  | 0 => rfl
  | n + 1 => by
    show mul (prodF (zs s) n) (cond (s n) om2 om) = wp ((n + 1) + (Found.Pnp2566.wt s n + cond (s n) 1 0))
    rw [idW, wp_add, prod_zs s n, wp_one_c]

theorem fct (b : F4) (hb : Adm b) (sb : Bool) :
    add one (mul b (cond sb om2 om)) = cond (isz b) one (mul b (bit (Bool.beq sb b.1))) := by
  cases hb with
  | inl h => rw [h]; cases sb <;> rfl
  | inr h =>
    cases h with
    | inl h => rw [h]; cases sb <;> rfl
    | inr h => rw [h]; cases sb <;> rfl

theorem m4 (G I B E : F4) : mul (mul G I) (mul B E) = mul (mul G B) (mul E I) := by
  cases G with | mk g1 g2 => cases I with | mk i1 i2 => cases B with | mk b1 b2 => cases E with | mk e1 e2 =>
  cases g1 <;> cases g2 <;> cases i1 <;> cases i2 <;> cases b1 <;> cases b2 <;> cases e1 <;> cases e2 <;> rfl

/-- **A term at w^{1+s} is a constant times a subcube indicator.** -/
theorem prod_ind (be : Nat -> F4) (hA : forall j, Adm (be j)) (s : Nat -> Bool) : forall n : Nat,
    prodF (fun j => add one (mul (be j) (zs s j))) n = mul (gam be n) (bit (indK (fun j => (be j).1) s (kl be n)))
  | 0 => rfl
  | n + 1 => by
    show mul (prodF (fun j => add one (mul (be j) (zs s j))) n) (add one (mul (be n) (cond (s n) om2 om))) =
      mul (mul (gam be n) (cond (isz (be n)) one (be n))) (bit (indK (fun j => (be j).1) s (kl be (n + 1))))
    rw [prod_ind be hA s n, fct (be n) (hA n) (s n)]
    cases hz : isz (be n) with
    | true =>
      have hk : kl be (n + 1) = kl be n := by
        show cond (isz (be n)) (kl be n) (n :: kl be n) = kl be n
        rw [hz]; rfl
      rw [hk]
      show mul (mul (gam be n) _) one = mul (mul (gam be n) one) _
      rw [Found.Pnp2576.mul_one, Found.Pnp2576.mul_one]
    | false =>
      have hk : kl be (n + 1) = n :: kl be n := by
        show cond (isz (be n)) (kl be n) (n :: kl be n) = n :: kl be n
        rw [hz]; rfl
      rw [hk]
      show mul (mul (gam be n) _) (mul (be n) (bit (Bool.beq (s n) (be n).1))) =
        mul (mul (gam be n) (be n)) (bit (Bool.beq (s n) (be n).1 && indK (fun j => (be j).1) s (kl be n)))
      rw [Found.Pnp2579.bit_and, m4]

theorem fst_mul_bit (d : F4) (b : Bool) : (mul d (bit b)).1 = (d.1 && b) := by
  cases d with | mk d1 d2 => cases d1 <;> cases d2 <;> cases b <;> rfl

theorem fst_sumZ (n : Nat) (s : Nat -> Bool) : forall ds : List Ds, (forall d, List.Mem d ds -> forall j, Adm (d.2 j)) ->
    (sumZ n ds (zs s)).1 = xorL ((tsOf n ds).map ind) s
  | [], _ => rfl
  | d :: ds, hA => by
    show (add (mul d.1 (prodF (fun j => add one (mul (d.2 j) (zs s j))) n)) (sumZ n ds (zs s))).1 =
      xorL ((cond (mul d.1 (gam d.2 n)).1 ((kl d.2 n, fun j => (d.2 j).1) :: tsOf n ds) (tsOf n ds)).map ind) s
    rw [prod_ind d.2 (hA d (List.Mem.head _)) s n, <- Found.Pnp2576.mul_assoc]
    show xor (mul (mul d.1 (gam d.2 n)) (bit _)).1 (sumZ n ds (zs s)).1 = _
    rw [fst_mul_bit, fst_sumZ n s ds (fun d' h' => hA d' (List.Mem.tail _ h'))]
    cases (mul d.1 (gam d.2 n)).1 with
    | true => rfl
    | false =>
      show xor false (xorL (List.map ind (tsOf n ds)) s) = xorL (List.map ind (tsOf n ds)) s
      cases xorL (List.map ind (tsOf n ds)) s <;> rfl

theorem adm_b1 (a : Nat -> Nat) (j : Nat) : Adm (b1 a j) := by
  show Adm (add (wp (a j)) one)
  cases wp_val (a j) with
  | inl h => rw [h]; exact Or.inl rfl
  | inr h =>
    cases h with
    | inl h => rw [h]; exact Or.inr (Or.inr rfl)
    | inr h => rw [h]; exact Or.inr (Or.inl rfl)

theorem adm_descs : forall gs : List Gate, forall d, List.Mem d (descs gs) -> forall j, Adm (d.2 j)
  | [], _, h => nomatch h
  | g :: gs, d, h => by
    cases h with
    | head => exact fun _ => Or.inl rfl
    | tail _ h =>
      cases h with
      | head => exact adm_b1 g.1
      | tail _ h =>
        cases h with
        | head => exact adm_b1 (dbl g.1)
        | tail _ h => exact adm_descs gs d h

theorem adm_allD (c : Bool) (gs : List Gate) : forall d, List.Mem d (allD c gs) -> forall j, Adm (d.2 j) := fun d h => by
  cases h with
  | head => exact fun _ => Or.inl rfl
  | tail _ h => exact adm_descs gs d h

/-- **The circuit gives a subcube XOR equal to a period-3 weight function.** -/
theorem hF_circ (n : Nat) (c : Bool) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (hC : forall x, xor c (xorG n gs x) = LibAccDagAnd.andB x n) (s : Nat -> Bool) :
    xorL ((tsOf n (allD c gs)).map ind) s = (wp (n + Found.Pnp2566.wt s n)).1 := by
  rw [<- fst_sumZ n s (allD c gs) (adm_allD c gs), <- ext_id n c gs hp hC (zs s), prod_zs]

theorem len_tsOf (n : Nat) : forall ds : List Ds, (tsOf n ds).length ≤ ds.length
  | [] => Nat.le_refl _
  | d :: ds => by
    show (cond (mul d.1 (gam d.2 n)).1 _ (tsOf n ds)).length ≤ ds.length + 1
    cases (mul d.1 (gam d.2 n)).1 with
    | true => exact Nat.succ_le_succ (len_tsOf n ds)
    | false => exact Nat.le_trans (len_tsOf n ds) (Nat.le_succ _)

end Found.Pnp2580

#print axioms Found.Pnp2580.idW
#print axioms Found.Pnp2580.wp_one_c
#print axioms Found.Pnp2580.prod_zs
#print axioms Found.Pnp2580.fct
#print axioms Found.Pnp2580.m4
#print axioms Found.Pnp2580.prod_ind
#print axioms Found.Pnp2580.fst_mul_bit
#print axioms Found.Pnp2580.fst_sumZ
#print axioms Found.Pnp2580.adm_b1
#print axioms Found.Pnp2580.adm_descs
#print axioms Found.Pnp2580.adm_allD
#print axioms Found.Pnp2580.hF_circ
#print axioms Found.Pnp2580.len_tsOf
