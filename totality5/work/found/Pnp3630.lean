/-
  T330 piece 3630. found/Pnp3630 -- H67 route (i), step 8f-8j (path P6, wrapping): one polynomial size bound S.
  The seed list of the seedless decider has code length IcF L l M g <= M (2W + 2) when every item has length at most W
  (len_seed), and the items at level m < M are no longer than the item at level M (Pnp3618.len_mono), so
  IcF <= pe (pIc a) (n + 1) at the parameters of Pnp3618 (icF_le). The polynomial sE a then bounds every size the
  decider's run theorems compare with S: n, the table log n + 1, L, l, the seed list length and the round count
  N = L l (s_ok).
    * len_capp, len_seed, icF_le, pIc, sE, s_ok.
  CIC dependence: none.
-/
import found.Pnp3618
import found.Pnp3627
import lib.Semi
namespace Found.Pnp3630
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp614 (cList)
open Found.Pnp3112 (seedL)
open Found.Pnp3612 (iP)
open Found.Pnp3618 (pL pl pM WP)

theorem len_capp (l1 l2 : List (List Bool)) :
    (cList (fun x => x) (l1 ++ l2)).length = (cList (fun x => x) l1).length + (cList (fun x => x) l2).length := by
  induction l1 with
  | nil => exact (Nat.zero_add _).symm
  | cons a as ih =>
    show (enc a (cList (fun x => x) (as ++ l2))).length = (enc a (cList (fun x => x) as)).length + _
    rw [enc_len, enc_len, ih]
    lib_nat

/-- **a seed list of short items has a short code.** -/
theorem len_seed (xm : Nat -> List Bool) (W : Nat) : forall M : Nat, (forall k, k < M -> (xm k).length <= W) ->
    (cList (fun x => x) (seedL xm M)).length <= M * (W + W + 2)
  | 0, _ => Nat.le_of_eq (Nat.zero_mul _).symm
  | M + 1, h => by
    show (cList (fun x => x) (seedL xm M ++ [xm M])).length <= _
    rw [len_capp]
    have ih := len_seed xm W M (fun k hk => h k (Nat.le_succ_of_le hk))
    have hM := h M (Nat.lt_succ_self M)
    have e1 : (cList (fun x => x) [xm M]).length = (xm M).length + (xm M).length + 2 + 0 := enc_len (xm M) []
    rw [e1, Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hM hM) 2) 0)

/-- the seed list length polynomial. -/
def pIc (a : Nat) : PE := .mul (pM a) (.add (.add (WP a) (WP a)) (.c 2))

/-- **the seed list length is polynomial.** -/
theorem icF_le (a n : Nat) (g : Nat -> List (List Bool)) :
    Found.Sn3455.IcF (pe (pL a) (n + 1)) (pe (pl a) (n + 1)) (pe (pM a) (n + 1)) g <= pe (pIc a) (n + 1) := by
  show (cList (fun x => x) (seedL (fun m => iP (pe (pL a) (n + 1)) (pe (pl a) (n + 1)) m) (pe (pM a) (n + 1)))).length <= _
  refine len_seed _ (pe (WP a) (n + 1)) (pe (pM a) (n + 1)) (fun k hk => ?_)
  rw [Found.Pnp3618.WP_eq]
  exact Found.Pnp3618.len_mono _ _ k _ (Nat.le_of_lt hk)

/-- the size polynomial: x + 1 + L + l + Ic + L l. -/
def sE (a : Nat) : PE := .add (.add (.add (.add (.add .x (.c 1)) (pL a)) (pl a)) (pIc a)) (.mul (pL a) (pl a))

theorem le_add_r (a b c : Nat) (h : a <= b) : a <= b + c := Nat.le_trans h (Nat.le_add_right b c)
theorem le_add_l (a b c : Nat) (h : a <= c) : a <= b + c := Nat.le_trans h (Nat.le_add_left c b)

/-- **every size compared with S is at most S = pe (sE a) (n + 1).** -/
theorem s_ok (a n : Nat) (g : Nat -> List (List Bool)) :
    1 <= pe (sE a) (n + 1) /\ n <= pe (sE a) (n + 1) /\ n + 1 <= pe (sE a) (n + 1) /\
    pe (pL a) (n + 1) <= pe (sE a) (n + 1) /\ pe (pl a) (n + 1) <= pe (sE a) (n + 1) /\
    Found.Sn3455.IcF (pe (pL a) (n + 1)) (pe (pl a) (n + 1)) (pe (pM a) (n + 1)) g <= pe (sE a) (n + 1) /\
    0 + pe (pL a) (n + 1) * pe (pl a) (n + 1) <= pe (sE a) (n + 1) := by
  have h11 : n + 1 <= pe (sE a) (n + 1) :=
    le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (Nat.le_refl _)))))
  refine ⟨Nat.le_trans (Nat.le_add_left 1 n) h11, Nat.le_trans (Nat.le_succ n) h11, h11,
    le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _)))),
    le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _))),
    le_add_r _ _ _ (le_add_l _ _ _ (icF_le a n g)), ?_⟩
  rw [Nat.zero_add]
  exact le_add_l _ _ _ (Nat.le_refl _)

end Found.Pnp3630

#print axioms Found.Pnp3630.len_capp
#print axioms Found.Pnp3630.len_seed
#print axioms Found.Pnp3630.icF_le
#print axioms Found.Pnp3630.le_add_r
#print axioms Found.Pnp3630.le_add_l
#print axioms Found.Pnp3630.s_ok
