/-
  T330 piece 1118. found/Pnp1118 -- the setup stage of the diagonal simulator (route (a)-2,
  PNP_MAP note 89 (S1)-(S3): started with empty registers on strings whose string 0 is the code
  of a normal-form program with header w K a c (Pnp1115), the header block (registers 41, 42 as
  position and scratch, fields onto 2, 40, 43, 44, 45 and 46, 47, 48, 49, 50) and the budget block
  (Pnp1116: A = 46, C = 47, r = 19, D = 34, scratch 51) leave register 2 = w, 40 = K, 19 and 34 =
  T = c + a * |x| in unary, and every register that the universal checker needs empty (the list
  NilR of Pnp987 and 9, 30, 31, 32, 33, 35) still empty).

  SetupAt: the two blocks. memN_ne, nil_out: a register in a list differs from one outside it.
  all5, allBelow: statements for the indices below 5, checked by computation (fresh_B, dist_B,
  nil_fresh). setup_run.
    * cs1, cs2, SetupAt, allBelow, nilL; memN_ne, all5, nil_out, allBelow_sound, not_t, fresh_B, dist_B,
      nil_fresh, setup_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1116
import found.Pnp987
import found.Pnp778

namespace Found.Pnp1118

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp843 (costF)
open Found.Pnp849 (Fresh nthN)
open Found.Pnp778 (emp)
open Found.Pnp987 (memN NilR)
open Found.Pnp1115 (HdrAt hdr_run)
open Found.Pnp1116 (BudAt BD bud_run)

def cs1 (m : Nat) : Nat := nthN [2, 40, 43, 44, 45] m
def cs2 (m : Nat) : Nat := nthN [46, 47, 48, 49, 50] m

structure SetupAt (q : List IIns) (o : Nat) : Prop where
  hd : HdrAt q o 0 41 42 cs1 cs2
  bd : BudAt q (o + 21 + 85 + 21 + 85) 46 0 41 42 19 47 34 51

theorem memN_ne (r a : Nat) : forall l : List Nat, memN r l = true -> memN a l = false -> Nat.beq r a = false
  | [], h, _ => Bool.noConfusion h
  | b :: l, h, ha => by
    have ha' : (Nat.beq a b || memN a l) = false := ha
    have hab : Nat.beq a b = false := by cases e : Nat.beq a b with
      | false => rfl
      | true => rw [e] at ha'; exact Bool.noConfusion ha'
    have hal : memN a l = false := by rw [hab] at ha'; exact ha'
    have h' : (Nat.beq r b || memN r l) = true := h
    cases e : Nat.beq r b with
    | true =>
      rw [Nat.eq_of_beq_eq_true e]
      exact Found.Pnp831.beq_symm a b hab
    | false =>
      rw [e] at h'
      exact memN_ne r a l h' hal

theorem all5 (P : Nat -> Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : forall m, m < 5 -> P m := by
  intro m hm
  cases m with
  | zero => exact h0
  | succ m => cases m with
    | zero => exact h1
    | succ m => cases m with
      | zero => exact h2
      | succ m => cases m with
        | zero => exact h3
        | succ m => cases m with
          | zero => exact h4
          | succ m => exact absurd hm (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 m) h))

theorem nil_out (r a : Nat) (hr : NilR r = true)
    (ha : memN a [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 18, 20, 21, 22, 23, 24, 26, 27] = false) : Nat.beq r a = false :=
  memN_ne r a _ hr ha

/-- A Boolean test for all indices below n. -/
def allBelow (f : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_sound (f : Nat -> Bool) : forall n, allBelow f n = true -> forall m, m < n -> f m = true
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, h, m, hm => by
    have h' : (f n && allBelow f n) = true := h
    obtain ⟨h1, h2⟩ := Found.Pnp1065.and_t _ _ h'
    cases Nat.lt_or_ge m n with
    | inl lt => exact allBelow_sound f n h2 m lt
    | inr ge => rw [Nat.le_antisymm (Nat.le_of_lt_succ hm) ge]; exact h1

theorem not_t (b : Bool) (h : (!b) = true) : b = false := by
  cases b with
  | true => exact Bool.noConfusion h
  | false => rfl

theorem fresh_B (cs : Nat -> Nat) (r : Nat) (h : allBelow (fun m => !(Nat.beq r (cs m))) 5 = true) : Fresh cs r 5 :=
  fun m hm => not_t _ (allBelow_sound _ 5 h m hm)

theorem dist_B (cs : Nat -> Nat)
    (h : allBelow (fun m => allBelow (fun m' => !(Nat.ble (m' + 1) m) || !(Nat.beq (cs m) (cs m'))) 5) 5 = true) :
    forall m m', m < 5 -> m' < 5 -> m' < m -> Nat.beq (cs m) (cs m') = false := fun m m' hm hm' hl => by
  have e := allBelow_sound _ 5 (allBelow_sound _ 5 h m hm) m' hm'
  rw [Found.Pnp1065.ble_t _ _ hl] at e
  exact not_t _ e

def nilL : List Nat := [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 18, 20, 21, 22, 23, 24, 26, 27]

theorem nil_fresh (cs : Nat -> Nat) (hc : allBelow (fun m => !(memN (cs m) nilL)) 5 = true) (r : Nat)
    (hr : NilR r = true) : Fresh cs r 5 :=
  fun m hm => memN_ne r (cs m) nilL hr (not_t _ (allBelow_sound _ 5 hc m hm))

theorem setup_run (xs : List (List Bool)) (q : List IIns) (o : Nat) (h : SetupAt q o)
    (w K a c : Nat) (P : List IIns) (s : List Bool)
    (hk : nthS xs 0 = some (encP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) s)) :
    Exists fun N => Exists fun y =>
      N <= (27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2]) +
        (a * (24 * (encP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) s).length + 4) +
          (27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2]) + 1 + (3 * c + 1) +
          (7 * (c + a * (encP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) s).length) + 2)) /\
      IRuns xs q N o emp (o + 21 + 85 + 21 + 85 + 22) y /\
      y 2 = trs w /\ y 40 = trs K /\
      y 19 = trs (c + a * (encP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) s).length) /\
      y 34 = trs (c + a * (encP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) s).length) /\
      (forall r, NilR r = true -> y r = []) /\ y 9 = [] /\ y 30 = [] /\ y 31 = [] /\ y 32 = [] /\ y 33 = [] /\
      y 35 = [] := by
  obtain ⟨Nh, yh, bh, Rh, h2, h40, h46, h47, h42, kh⟩ := hdr_run xs q o 0 41 42 cs1 cs2 h.hd rfl
    (fresh_B cs1 41 rfl) (fresh_B cs1 42 rfl) (fresh_B cs2 41 rfl) (fresh_B cs2 42 rfl) (dist_B cs1 rfl) (dist_B cs2 rfl)
    (all5 _ (fresh_B cs1 46 rfl) (fresh_B cs1 47 rfl) (fresh_B cs1 48 rfl) (fresh_B cs1 49 rfl) (fresh_B cs1 50 rfl))
    w K a c P s hk emp rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  have kh' : forall r, Nat.beq r 41 = false -> Nat.beq r 42 = false -> Fresh cs1 r 5 -> Fresh cs2 r 5 -> yh r = [] :=
    fun r a b c d => kh r a b c d
  obtain ⟨Nb, y, bb, Rb, y19, y34, _, _, _, _, kb⟩ := bud_run xs q (o + 21 + 85 + 21 + 85) 46 0 41 42 19 47 34 51 h.bd
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    _ hk a c yh h46 h47 h42 (kh' 19 rfl rfl (fresh_B cs1 19 rfl) (fresh_B cs2 19 rfl))
    (kh' 34 rfl rfl (fresh_B cs1 34 rfl) (fresh_B cs2 34 rfl)) (kh' 51 rfl rfl (fresh_B cs1 51 rfl) (fresh_B cs2 51 rfl))
  have L41 : (yh 41).length <= 27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2] := by
    have := Found.Pnp1016.iruns_len xs q Nh o _ emp yh Rh 41
    have h0 : (yh 41).length <= 0 + Nh := this
    rw [Nat.zero_add] at h0
    exact Nat.le_trans h0 bh
  have kk : forall r, Nat.beq r 46 = false -> Nat.beq r 19 = false -> Nat.beq r 41 = false -> Nat.beq r 42 = false ->
      Nat.beq r 47 = false -> Nat.beq r 34 = false -> Nat.beq r 51 = false -> Fresh cs1 r 5 -> Fresh cs2 r 5 ->
      y r = [] := fun r e1 e2 e3 e4 e5 e6 e7 f1 f2 => by
    rw [kb r e1 e2 e3 e4 e5 e6 e7]
    exact kh' r e3 e4 f1 f2
  refine ⟨Nh + Nb, y, Nat.add_le_add bh (Nat.le_trans bb ?_), iruns_seq xs q Nh Nb o _ _ emp yh y Rh Rb, ?_, ?_, y19, y34,
    fun r hr => kk r (nil_out r 46 hr rfl) (nil_out r 19 hr rfl) (nil_out r 41 hr rfl) (nil_out r 42 hr rfl)
      (nil_out r 47 hr rfl) (nil_out r 34 hr rfl) (nil_out r 51 hr rfl) (nil_fresh cs1 rfl r hr) (nil_fresh cs2 rfl r hr),
    kk 9 rfl rfl rfl rfl rfl rfl rfl (fresh_B cs1 9 rfl) (fresh_B cs2 9 rfl),
    kk 30 rfl rfl rfl rfl rfl rfl rfl (fresh_B cs1 30 rfl) (fresh_B cs2 30 rfl),
    kk 31 rfl rfl rfl rfl rfl rfl rfl (fresh_B cs1 31 rfl) (fresh_B cs2 31 rfl),
    kk 32 rfl rfl rfl rfl rfl rfl rfl (fresh_B cs1 32 rfl) (fresh_B cs2 32 rfl),
    kk 33 rfl rfl rfl rfl rfl rfl rfl (fresh_B cs1 33 rfl) (fresh_B cs2 33 rfl),
    kk 35 rfl rfl rfl rfl rfl rfl rfl (fresh_B cs1 35 rfl) (fresh_B cs2 35 rfl)⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left L41 _) _) _) _
  · rw [kb 2 rfl rfl rfl rfl rfl rfl rfl]
    exact h2
  · rw [kb 40 rfl rfl rfl rfl rfl rfl rfl]
    exact h40

end Found.Pnp1118

#print axioms Found.Pnp1118.memN_ne
#print axioms Found.Pnp1118.all5
#print axioms Found.Pnp1118.nil_out
#print axioms Found.Pnp1118.allBelow_sound
#print axioms Found.Pnp1118.not_t
#print axioms Found.Pnp1118.fresh_B
#print axioms Found.Pnp1118.dist_B
#print axioms Found.Pnp1118.nil_fresh
#print axioms Found.Pnp1118.setup_run
