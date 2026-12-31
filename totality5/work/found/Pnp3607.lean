/-
  T330 piece 3607. found/Pnp3607 -- H67 route (i), step 8f-7m (path P6): windows of a shift string.
  Tools for comparing the Lautemann form with Phi (Pnp3605): r covering shifts laid end to end (joinL) are windows of
  one string at offsets that are multiples of lw (win_join); the windows of a string at offsets below N that fit form
  a list of at most N shifts of length lw (winsL, wins_len, wins_ok, wins_mem); a shift in a list that covers g makes
  anyS true (anyS_mem); the honest input is at least lw long (hon_lw) and its field 7 is the prescribed length (fld7).
    * joinL, dp_join, join_len, win_join, anyS_mem, winsL, wins_len, wins_ok, wins_mem, hon_lw, fld7.
  CIC dependence: none.
-/
import found.Pnp3606
import found.Pnp3597
import found.Owf302
import found.Pnp983
import found.Pnp242
namespace Found.Pnp3607
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf19 (xorL)
open Found.Owf37 (tk dp)
open Found.Owf1 (count)
open Found.Pnp8 (allBits InL)
open Found.Pnp9 (pow2)
open Found.Pnp3596 (anyS)
open Found.Pnp3604 (W0 fld)
open Found.Pnp3606 (hon)

def joinL : List (List Bool) -> List Bool
  | [] => []
  | s :: ss => s ++ joinL ss

theorem dp_join (o : Nat) (J : List Bool) : forall s : List Bool, dp (o + s.length) (s ++ J) = dp o J
  | [] => rfl
  | _ :: s => dp_join o J s

theorem join_len (lw : Nat) : forall ss : List (List Bool), (forall s, List.Mem s ss -> s.length = lw) ->
    (joinL ss).length = ss.length * lw
  | [], _ => (Nat.zero_mul lw).symm
  | s :: ss, h => by
    show (s ++ joinL ss).length = (ss.length + 1) * lw
    rw [Found.Owf140.lenB_app, h s (List.Mem.head _), join_len lw ss (fun t ht => h t (List.Mem.tail _ ht)),
      Nat.succ_mul, Nat.add_comm]

/-- a block that covers g is a window of the joined string. -/
theorem win_join (G : List Bool -> Bool) (lw : Nat) (g : List Bool) : forall ss : List (List Bool),
    (forall s, List.Mem s ss -> s.length = lw) -> anyS G ss g = true ->
    Exists fun o : Nat => o + lw <= (joinL ss).length /\ G (xorL g (tk lw (dp o (joinL ss)))) = true
  | [], _, h => Bool.noConfusion h
  | s :: ss, hl, h => by
    have hs : s.length = lw := hl s (List.Mem.head _)
    have hl' : forall t, List.Mem t ss -> t.length = lw := fun t ht => hl t (List.Mem.tail _ ht)
    cases e : G (xorL g s) with
    | true =>
      refine ⟨0, ?_, ?_⟩
      · show 0 + lw <= (s ++ joinL ss).length
        rw [Nat.zero_add, Found.Owf140.lenB_app, hs]; exact Nat.le_add_right _ _
      · show G (xorL g (tk lw (dp 0 (s ++ joinL ss)))) = true
        rw [Found.Owf302.dp0, ← hs, Found.Owf331.tk_app_exact]; exact e
    | false =>
      have h' : anyS G ss g = true := by
        have hh : (anyS G ss g || G (xorL g s)) = true := h
        rw [e] at hh
        cases e2 : anyS G ss g with
        | true => rfl
        | false => rw [e2] at hh; exact Bool.noConfusion hh
      match win_join G lw g ss hl' h' with
      | ⟨o, ho, hg⟩ =>
        refine ⟨o + lw, ?_, ?_⟩
        · show o + lw + lw <= (s ++ joinL ss).length
          rw [Found.Owf140.lenB_app, hs, Nat.add_comm lw]
          exact Nat.add_le_add_right ho lw
        · show G (xorL g (tk lw (dp (o + lw) (s ++ joinL ss)))) = true
          have ed : dp (o + lw) (s ++ joinL ss) = dp o (joinL ss) := by rw [← hs]; exact dp_join o (joinL ss) s
          rw [ed]; exact hg

theorem anyS_mem (G : List Bool -> Bool) (g w : List Bool) (hw : G (xorL g w) = true) :
    forall ss : List (List Bool), List.Mem w ss -> anyS G ss g = true
  | _ :: ss, List.Mem.head _ => by
    show (anyS G ss g || G (xorL g w)) = true
    rw [hw]; cases anyS G ss g <;> rfl
  | s :: ss, List.Mem.tail _ h => by
    show (anyS G ss g || G (xorL g s)) = true
    rw [anyS_mem G g w hw ss h]; rfl

/-- the windows of ss at offsets below N that fit. -/
def winsL (lw : Nat) (ss : List Bool) : Nat -> List (List Bool)
  | 0 => []
  | o + 1 => cond (Nat.ble (o + lw) ss.length) (tk lw (dp o ss) :: winsL lw ss o) (winsL lw ss o)

theorem wins_len (lw : Nat) (ss : List Bool) : forall N, (winsL lw ss N).length <= N
  | 0 => Nat.le_refl 0
  | o + 1 => by
    show (cond (Nat.ble (o + lw) ss.length) (tk lw (dp o ss) :: winsL lw ss o) (winsL lw ss o)).length <= o + 1
    cases Nat.ble (o + lw) ss.length with
    | true => exact Nat.succ_le_succ (wins_len lw ss o)
    | false => exact Nat.le_succ_of_le (wins_len lw ss o)

theorem wins_ok (lw : Nat) (ss : List Bool) : forall N w, List.Mem w (winsL lw ss N) -> w.length = lw
  | 0, _, h => nomatch h
  | o + 1, w, h => by
    have h' : List.Mem w (cond (Nat.ble (o + lw) ss.length) (tk lw (dp o ss) :: winsL lw ss o) (winsL lw ss o)) := h
    cases e : Nat.ble (o + lw) ss.length with
    | true =>
      rw [e] at h'
      cases h' with
      | head _ => exact Found.Pnp3606.win_len o lw ss (Nat.le_of_ble_eq_true e)
      | tail _ t => exact wins_ok lw ss o w t
    | false =>
      rw [e] at h'
      exact wins_ok lw ss o w h'

theorem wins_mem (lw : Nat) (ss : List Bool) (o : Nat) (ho : o + lw <= ss.length) :
    forall N, o < N -> List.Mem (tk lw (dp o ss)) (winsL lw ss N)
  | 0, h => absurd h (Nat.not_lt_zero o)
  | N + 1, h => by
    show List.Mem _ (cond (Nat.ble (N + lw) ss.length) (tk lw (dp N ss) :: winsL lw ss N) (winsL lw ss N))
    cases Nat.lt_or_ge o N with
    | inl hl =>
      have r := wins_mem lw ss o ho N hl
      cases Nat.ble (N + lw) ss.length with
      | true => exact List.Mem.tail _ r
      | false => exact r
    | inr hg =>
      have eo : o = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [← eo, Nat.ble_eq_true_of_le ho]
      exact List.Mem.head _

theorem hon_lw (l L n m : Nat) (Q D R : List Bool) :
    m * (l * L + 1) + m <= (hon l L n m Q D R).length := by
  unfold hon
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
  refine Nat.le_trans ?_ (Found.Pnp983.le_enc _ _)
  rw [Found.Owf147.tr_len]; exact Nat.le_refl _

theorem fld7 (l L n m Rn : Nat) (Q D P : List Bool) : fld 7 (hon l L n m Q D (enc (tr Rn) P)) = tr Rn := by
  unfold hon
  rw [Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1,
    Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc0]

end Found.Pnp3607

#print axioms Found.Pnp3607.dp_join
#print axioms Found.Pnp3607.join_len
#print axioms Found.Pnp3607.win_join
#print axioms Found.Pnp3607.anyS_mem
#print axioms Found.Pnp3607.wins_len
#print axioms Found.Pnp3607.wins_ok
#print axioms Found.Pnp3607.wins_mem
#print axioms Found.Pnp3607.hon_lw
#print axioms Found.Pnp3607.fld7
