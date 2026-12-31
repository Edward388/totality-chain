/-
  T330 piece 3610. found/Pnp3610 -- H67 route (i), step 8f-7p (path P6): the seedless test is a threshold test.
  For level m the seedless test tstPhi asks Phi (Pnp3605) on the honest input inpX: the fields of the counter's question
  for the pairs q and the table f, seed length lw = m (l L + 1) + m, r = lw + 1 shifts and padding of length r lw.
  With c >= 1 the Lautemann inequality holds (laut_ineq, from lw < c (lw + 1)), and when (lw + 1) lw + 1 < 2^c for
  every level m < M, tstPhi has exactly the two threshold facts the rounds need (ht_phi): yes when the counted set
  SxG (CdW n L L f) l L q has at least 2^m 2^c elements, no when it has at most 2^m / 2^c. No seed family is used.
    * lwF, Qof, inpX, tstPhi, pow_c, pow2_lt, laut_ineq, pad_le, sxg_eq, ht_phi.
  CIC dependence: none.
-/
import found.Pnp3608
import found.Pnp3609
namespace Found.Pnp3610
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Pnp8 (InL)
open Found.Pnp9 (pow2)
open Found.Pnp3605 (Phi)
open Found.Pnp3606 (hon)

def lwF (l L m : Nat) : Nat := m * (l * L + 1) + m

def Qof (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) : List Bool :=
  enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])))

/-- the honest input of the seedless test at level m. -/
def inpX (n L l : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (m : Nat) : List Bool :=
  hon l L n m (Qof f q) (false :: Found.Pnp2654.zs (l * L))
    (enc (tr ((lwF l L m + 1) * lwF l L m)) (tr ((lwF l L m + 1) * lwF l L m)))

/-- **the seedless threshold test.** -/
def tstPhi (n L l : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (m : Nat) : Bool :=
  Phi (inpX n L l f q m)

theorem pow_c (c : Nat) : forall r, (2 ^ c) ^ r = pow2 (c * r)
  | 0 => rfl
  | r + 1 => by
    show (2 ^ c) ^ r * 2 ^ c = pow2 (c * r + c)
    rw [pow_c c r, Found.Owf5.pow2_add, ← Found.Owf120.pow2_pow c]

theorem pow2_lt (a b : Nat) (h : a < b) : pow2 a < pow2 b := by
  have h1 : pow2 (a + 1) <= pow2 b := Found.Pnp2646.pow2_le (a + 1) b h
  have h2 : pow2 a < pow2 (a + 1) := by
    rw [Found.Owf5.pow2_add]
    show pow2 a < pow2 a * 2
    rw [Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Found.Owf1.pow2_pos a)
  exact Nat.lt_of_lt_of_le h2 h1

/-- **the Lautemann inequality from lw < c r.** -/
theorem laut_ineq (lw c r : Nat) (h : lw < c * r) : 2 ^ lw * (2 ^ lw) ^ r < (2 ^ lw) ^ r * (2 ^ c) ^ r := by
  have hA : 0 < (2 ^ lw) ^ r := by
    rw [pow_c]; exact Found.Owf1.pow2_pos _
  have hl : 2 ^ lw < (2 ^ c) ^ r := by
    rw [pow_c, ← Found.Owf120.pow2_pow]; exact pow2_lt lw (c * r) h
  rw [Nat.mul_comm (2 ^ lw)]
  exact Nat.mul_lt_mul_of_pos_left hl hA

theorem pad_le (n L l : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (m : Nat) :
    (lwF l L m + 1) * lwF l L m <= (inpX n L l f q m).length := by
  unfold inpX hon
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  rw [Found.Owf147.tr_len]; exact Nat.le_refl _

theorem sxg_eq (n L l : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q = Found.Pnp2809.SxC n L L l (q, (q.1 ++ [q.2]).map f) := by
  show Found.Pnp2654.dumL (Found.Pnp2665.CdW n L L f q) l L =
    Found.Pnp2654.dumL (Found.Pnp2807.CdB n L L (q, (q.1 ++ [q.2]).map f)) l L
  rw [Found.Pnp2807.CdW_B n L L f q]

/-- **the seedless test has the two threshold facts at every level below M.** -/
theorem ht_phi (n L l c M : Nat) (f : List Bool -> Bool) (hc : 1 <= c)
    (hcM : forall m, m < M -> (lwF l L m + 1) * lwF l L m + 1 < 2 ^ c) :
    forall m, m < M -> forall q : Prod (List (List Bool)) (List Bool),
      (pow2 m * pow2 c <= count (fun _ => true) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) ->
        tstPhi n L l f q m = true) /\
      (count (fun _ => true) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) * pow2 c <= pow2 m ->
        tstPhi n L l f q m = false) := by
  intro m hm q
  have hS : forall x, InL x (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) -> x.length = l * L + 1 := by
    rw [sxg_eq]; exact Found.Pnp2809.len_SxC n L L l _
  have hD : Found.Owf8.sumL (fun x => count (fun x' => beqL x' x) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q))
      (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) =
      count (fun _ => true) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) := by
    rw [sxg_eq]; exact Found.Pnp2809.d_SxC n L L l _
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · have hlt : lwF l L m < c * (lwF l L m + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hc))
    exact Found.Pnp3608.phi_big n L l m c (lwF l L m + 1) f q _ hS hD hK
      (laut_ineq (lwF l L m) c (lwF l L m + 1) hlt) (pad_le n L l f q m)
  · exact Found.Pnp3608.phi_small n L l m c (lwF l L m + 1) f q _ hS hK (hcM m hm)

end Found.Pnp3610

#print axioms Found.Pnp3610.pow_c
#print axioms Found.Pnp3610.pow2_lt
#print axioms Found.Pnp3610.laut_ineq
#print axioms Found.Pnp3610.pad_le
#print axioms Found.Pnp3610.sxg_eq
#print axioms Found.Pnp3610.ht_phi
