/-
  T330 piece 3078. found/Pnp3078 -- H67 route (i), MagU piece MU3c-14: reading the seed and candidate lists back from a
  round input. unL n z reads a list of bit strings back from its cList code with fuel n (an empty code is the empty
  list, otherwise the first part is the head), and unL n (cList id xs) = xs when the code has length at most n
  (unL_cList). The parts of a code are no longer than the code (len_fst, len_snd). So for a round input
  s = enc (enc (cList id xs) c0) (enc (cList id ys) []) the decoders xsS, c0S, ysS read xs, c0 and ys back (xsS_val,
  c0S_val, ysS_val), and the shape hypothesis hz of the round loop (Pnp3077) holds with these decoders (hz_dec).
    * unL, len_fst, len_snd, unL_cList, xsS, c0S, ysS, xsS_val, c0S_val, ysS_val, hz_dec.
  CIC dependence: none.
-/
import found.Pnp3076
import found.Pnp614
import found.Pnp2181
import found.Pnp261
namespace Found.Pnp3078
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Owf140 (enc_len)
open Found.Pnp614 (cList)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sET sET_enc)
open Found.Pnp3076 (e_len e_x)

/-- decode a cList code with fuel n. -/
def unL : Nat -> List Bool -> List (List Bool)
  | 0, _ => []
  | n + 1, z => match z with
    | [] => []
    | _ :: _ => fE z :: unL n (sE z)

theorem len_fst (x w : List Bool) : x.length <= (enc x w).length := by
  rw [enc_len, e_len]
  exact Nat.le_trans (by rw [e_x]; exact Nat.le_add_right _ _) (Nat.le_succ _)

theorem len_snd (x w : List Bool) : w.length <= (enc x w).length := by
  rw [enc_len, e_len]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)

theorem len_snd_lt (x w : List Bool) : w.length < (enc x w).length := by
  rw [enc_len, e_len]
  exact Nat.succ_le_succ (Nat.le_add_left _ _)

theorem enc_cons (x w : List Bool) : Exists (fun c : Bool => Exists (fun l : List Bool => enc x w = c :: l)) := by
  cases x with
  | nil => exact Exists.intro true (Exists.intro _ rfl)
  | cons b x => exact Exists.intro false (Exists.intro _ rfl)

/-- **decoding a cList code gives the list back.** -/
theorem unL_cList : forall (xs : List (List Bool)) (n : Nat), (cList (fun x => x) xs).length <= n ->
    unL n (cList (fun x => x) xs) = xs
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | a :: as, 0, h => absurd (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) (len_snd_lt a (cList (fun x => x) as))) h) (Nat.lt_irrefl 0)
  | a :: as, n + 1, h => by
    have hl : (cList (fun x => x) as).length <= n :=
      Nat.le_of_succ_le_succ (Nat.le_trans (len_snd_lt a (cList (fun x => x) as)) h)
    match enc_cons a (cList (fun x => x) as) with
    | Exists.intro c (Exists.intro l hc) =>
      show unL (n + 1) (enc a (cList (fun x => x) as)) = a :: as
      have q : unL (n + 1) (enc a (cList (fun x => x) as)) =
          fE (enc a (cList (fun x => x) as)) :: unL n (sE (enc a (cList (fun x => x) as))) := by
        show (match enc a (cList (fun x => x) as) with | [] => [] | _ :: _ => _) = _
        rw [hc]
      rw [q, fE_enc, sE_enc, unL_cList as n hl]

/-- the seed list, the context and the candidate list of a round input. -/
def xsS (s : List Bool) : List (List Bool) := unL s.length (fET (fET s))
def c0S (s : List Bool) : List Bool := sET (fET s)
def ysS (s : List Bool) : List (List Bool) := unL s.length (fET (sET s))

section
variable (xs ys : List (List Bool)) (c0 : List Bool)

abbrev inp : List Bool := enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])

theorem xsS_val : xsS (inp xs ys c0) = xs := by
  show unL (inp xs ys c0).length (fET (fET (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])))) = xs
  rw [fET_enc, fET_enc]
  exact unL_cList xs _ (Nat.le_trans (len_fst _ c0) (len_fst _ _))

theorem c0S_val : c0S (inp xs ys c0) = c0 := by
  show sET (fET (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) []))) = c0
  rw [fET_enc, sET_enc]

theorem ysS_val : ysS (inp xs ys c0) = ys := by
  show unL (inp xs ys c0).length (fET (sET (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])))) = ys
  rw [sET_enc, fET_enc]
  exact unL_cList ys _ (Nat.le_trans (len_fst _ []) (len_snd _ _))

/-- **the shape hypothesis of the round loop holds with the decoders.** -/
theorem hz_dec : inp xs ys c0 =
    enc (enc (cList (fun x => x) (xsS (inp xs ys c0))) (c0S (inp xs ys c0))) (enc (cList (fun x => x) (ysS (inp xs ys c0))) []) := by
  rw [xsS_val, c0S_val, ysS_val]

end

end Found.Pnp3078

#print axioms Found.Pnp3078.len_fst
#print axioms Found.Pnp3078.len_snd
#print axioms Found.Pnp3078.len_snd_lt
#print axioms Found.Pnp3078.enc_cons
#print axioms Found.Pnp3078.unL_cList
#print axioms Found.Pnp3078.xsS_val
#print axioms Found.Pnp3078.c0S_val
#print axioms Found.Pnp3078.ysS_val
#print axioms Found.Pnp3078.hz_dec
