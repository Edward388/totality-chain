/-
  T330 piece 2326. found/Pnp2326 -- the level blocks in order are the sorted list of all event keys (cell 3, local
  check of a run record).

  gk B A L puts the key blocks of the levels 0, ..., L - 1 one after the other. For the events of one register it is
  strictly increasing (gk_srt, from blk_srt, blk_lt and srt_app), and if every event level is below L it has the
  same count of every value as the list kA of all event keys in step order (cnt_gk). So by sort_eq (Pnp2323) the
  sorting network applied to the event keys (padded to length 2^k) gives the level blocks in order.
    * kA, gk, LvLt, srt_app, lt_app, lt_mono, base_le, gk_srt, ltb_succ, ltb_zero, ltb_beq, ind, cnt_kL_cons,
      cnt_gk_nil, cnt_gk_cons, cnt_gk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2325
import found.Pnp2311

namespace Found.Pnp2326

set_option autoImplicit false

open Found.Pnp2303 (Op)
open Found.Pnp2305 (Ev)
open Found.Pnp2310 (ltb ltb_lt lt_ltb cnt srt beq_lt)
open Found.Pnp2311 (cnt_app)
open Found.Pnp2323 (kb)
open Found.Pnp2324 (evI)
open Found.Pnp2325 (code kL AllGe AllLt srt_cons blk_srt blk_lt)

def kA (B : Nat) : List ((Nat × Nat) × Ev) -> List Nat
  | [] => []
  | ((k, s), e) :: A => kb 4 (kb B k s) (code e) :: kA B A

def gk (B : Nat) (A : List ((Nat × Nat) × Ev)) : Nat -> List Nat
  | 0 => []
  | L + 1 => gk B A L ++ kL B L A

def LvLt (L : Nat) : List ((Nat × Nat) × Ev) -> Prop
  | [] => True
  | ((k, _), _) :: A => k < L /\ LvLt L A

theorem srt_app (c : Nat) : forall (P Q : List Nat), srt P = true -> srt Q = true -> AllLt c P -> AllGe c Q ->
    srt (P ++ Q) = true
  | [], _, _, hQ, _, _ => hQ
  | [a], Q, _, hQ, hP, hG => srt_cons a c Q hQ hG hP.1
  | a :: b :: P, Q, hs, hQ, hP, hG => by
    have h2 : (ltb a b && srt (b :: P)) = true := hs
    cases ha : ltb a b with
    | false => rw [ha] at h2; cases h2
    | true =>
      rw [ha] at h2
      show (ltb a b && srt ((b :: P) ++ Q)) = true
      rw [ha]
      exact srt_app c (b :: P) Q h2 hQ hP.2 hG

theorem lt_app (c : Nat) : forall (P Q : List Nat), AllLt c P -> AllLt c Q -> AllLt c (P ++ Q)
  | [], _, _, hQ => hQ
  | _ :: P, Q, hP, hQ => And.intro hP.1 (lt_app c P Q hP.2 hQ)

theorem lt_mono (c c' : Nat) (h : c <= c') : forall P : List Nat, AllLt c P -> AllLt c' P
  | [], _ => True.intro
  | _ :: P, hP => And.intro (Nat.lt_of_lt_of_le hP.1 h) (lt_mono c c' h P hP.2)

theorem base_le (B L : Nat) : kb 4 (kb B L 0) 0 <= kb 4 (kb B (L + 1) 0) 0 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right 4 (Nat.add_le_add_right (Nat.mul_le_mul_right B (Nat.le_succ L)) 0)) 0

theorem gk_srt (B : Nat) (A : List (Op × Nat)) (hB : 0 + A.length <= B) : forall L : Nat,
    srt (gk B (evI 0 A) L) = true /\ AllLt (kb 4 (kb B L 0) 0) (gk B (evI 0 A) L)
  | 0 => And.intro rfl True.intro
  | L + 1 => by
    have ih := gk_srt B A hB L
    have b1 := blk_srt B L A 0
    have b2 := blk_lt B L A 0 hB
    show srt (gk B (evI 0 A) L ++ kL B L (evI 0 A)) = true /\
      AllLt (kb 4 (kb B (L + 1) 0) 0) (gk B (evI 0 A) L ++ kL B L (evI 0 A))
    exact And.intro (srt_app _ _ _ ih.1 b1.1 ih.2 b1.2) (lt_app _ _ _ (lt_mono _ _ (base_le B L) _ ih.2) b2)

theorem ltb_zero : forall k : Nat, ltb k 0 = false
  | 0 => rfl
  | _ + 1 => rfl

theorem ltb_succ : forall k L : Nat, ltb k (L + 1) = (ltb k L || Nat.beq k L)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | k + 1, 0 => by
    show ltb k 0 = (false || false)
    rw [ltb_zero]
    rfl
  | k + 1, L + 1 => ltb_succ k L

theorem ltb_beq (k L : Nat) (h : ltb k L = true) : Nat.beq k L = false := beq_lt k L (ltb_lt k L h)

def ind (a x : Nat) : Nat := match Nat.beq a x with | true => 1 | false => 0

theorem cnt_kL_cons (B l a k s : Nat) (e : Ev) (A : List ((Nat × Nat) × Ev)) :
    cnt a (kL B l (((k, s), e) :: A)) =
      (match Nat.beq k l with | true => ind a (kb 4 (kb B k s) (code e)) | false => 0) + cnt a (kL B l A) := by
  show cnt a (match Nat.beq k l with
      | true => kb 4 (kb B l s) (code e) :: kL B l A
      | false => kL B l A) = _
  cases h : Nat.beq k l with
  | true =>
    have e1 : k = l := Found.Pnp2300.beq_eq k l h
    rw [e1]
    rfl
  | false => exact (Nat.zero_add _).symm

theorem cnt_gk_nil (B a : Nat) : forall L : Nat, cnt a (gk B [] L) = 0
  | 0 => rfl
  | L + 1 => by
    show cnt a (gk B [] L ++ []) = 0
    rw [cnt_app, cnt_gk_nil B a L]
    rfl

theorem cnt_gk_cons (B a k s : Nat) (e : Ev) (A : List ((Nat × Nat) × Ev)) : forall L : Nat,
    cnt a (gk B (((k, s), e) :: A) L) =
      (match ltb k L with | true => ind a (kb 4 (kb B k s) (code e)) | false => 0) + cnt a (gk B A L)
  | 0 => by
    show 0 = (match ltb k 0 with | true => _ | false => 0) + 0
    rw [ltb_zero]
  | L + 1 => by
    show cnt a (gk B (((k, s), e) :: A) L ++ kL B L (((k, s), e) :: A)) = _
    rw [cnt_app, cnt_gk_cons B a k s e A L, cnt_kL_cons, ltb_succ]
    show _ = (match (ltb k L || Nat.beq k L) with | true => _ | false => 0) + cnt a (gk B A L ++ kL B L A)
    rw [cnt_app]
    cases h1 : ltb k L with
    | true =>
      rw [ltb_beq k L h1]
      show ind a _ + cnt a (gk B A L) + (0 + cnt a (kL B L A)) = ind a _ + (cnt a (gk B A L) + cnt a (kL B L A))
      rw [Nat.zero_add, Nat.add_assoc]
    | false =>
      cases h2 : Nat.beq k L with
      | true =>
        show 0 + cnt a (gk B A L) + (ind a _ + cnt a (kL B L A)) = ind a _ + (cnt a (gk B A L) + cnt a (kL B L A))
        rw [Nat.zero_add, Nat.add_left_comm]
      | false =>
        show 0 + cnt a (gk B A L) + (0 + cnt a (kL B L A)) = 0 + (cnt a (gk B A L) + cnt a (kL B L A))
        rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]

theorem cnt_gk (B L a : Nat) : forall A : List ((Nat × Nat) × Ev), LvLt L A -> cnt a (gk B A L) = cnt a (kA B A)
  | [], _ => cnt_gk_nil B a L
  | ((k, s), e) :: A, h => by
    rw [cnt_gk_cons, lt_ltb k L h.1, cnt_gk B L a A h.2]
    rfl

end Found.Pnp2326
#print axioms Found.Pnp2326.kA
#print axioms Found.Pnp2326.gk
#print axioms Found.Pnp2326.LvLt
#print axioms Found.Pnp2326.srt_app
#print axioms Found.Pnp2326.lt_app
#print axioms Found.Pnp2326.lt_mono
#print axioms Found.Pnp2326.base_le
#print axioms Found.Pnp2326.gk_srt
#print axioms Found.Pnp2326.ltb_zero
#print axioms Found.Pnp2326.ltb_succ
#print axioms Found.Pnp2326.ltb_beq
#print axioms Found.Pnp2326.ind
#print axioms Found.Pnp2326.cnt_kL_cons
#print axioms Found.Pnp2326.cnt_gk_nil
#print axioms Found.Pnp2326.cnt_gk_cons
#print axioms Found.Pnp2326.cnt_gk
