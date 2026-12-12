/-
  T330 piece 372. found/Pnp372 -- the bit side information as one sequence of s triples
  (route W, algorithmic side: thirty-fifth piece toward satisfiability of bounded-depth circuits).

  A block (S, bits) with |S| = |bits| >= 1 becomes the triples (S_i, bits_i, last_i) where last_i
  marks the final entry of the block (fb); the side information is the concatenation (fl). unfl
  reads the triples back into blocks, so unfl (fl I) = I when every block is nonempty with as many
  bits as positions (unfl_fl), and fl has as many triples as answers. The sequences of s triples
  with positions below w are listed by TL w s, which has (4w)^s members (len_tl, as
  (rngL w x 4)^s) and contains every such sequence (tl_complete).
    * fb, fl, unfl, unfl_fb, unfl_fl, len_fb, len_fl, GoodI;
    * rngL, mem_rngL, trip, TL, len_tl, tl_complete.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp371

namespace Found.Pnp372

open Found.Pnp362 (mem_app_l mem_app_r mem_app_inv)
open Found.Pnp368 (len_app len_map mem_map' prodL len_prodL mem_prodL)
open Found.Pnp115 (mem_cons_cases)

abbrev Tri := Nat × Bool × Bool

/-- One block as triples; the last one is marked. -/
def fb : List Nat -> List Bool -> List Tri
  | [], _ => []
  | _ :: _, [] => []
  | i :: S, b :: bits => match S with
    | [] => [(i, b, true)]
    | j :: S' => (i, b, false) :: fb (j :: S') bits

/-- All blocks. -/
def fl : List (List Nat × List Bool) -> List Tri
  | [] => []
  | (S, bits) :: I => fb S bits ++ fl I

/-- Read triples back into blocks. -/
def unfl : List Tri -> List (List Nat × List Bool)
  | [] => []
  | (i, b, true) :: l => ([i], [b]) :: unfl l
  | (i, b, false) :: l => match unfl l with
    | [] => [([i], [b])]
    | (S, bs) :: rest => (i :: S, b :: bs) :: rest

theorem unfl_fb (L : List Tri) : forall (S : List Nat) (bits : List Bool), S.length = bits.length ->
    1 <= S.length -> unfl (fb S bits ++ L) = (S, bits) :: unfl L
  | [], _, _, h => nomatch h
  | _ :: _, [], hl, _ => nomatch hl
  | i :: [], b :: [], _, _ => rfl
  | i :: [], b :: _ :: _, hl, _ => Nat.noConfusion (Nat.succ.inj hl)
  | i :: j :: S', b :: bits, hl, _ => by
    show unfl ((i, b, false) :: (fb (j :: S') bits ++ L)) = (i :: j :: S', b :: bits) :: unfl L
    have ih := unfl_fb L (j :: S') bits (Nat.succ.inj hl) (Nat.succ_le_succ (Nat.zero_le _))
    show (match unfl (fb (j :: S') bits ++ L) with
      | [] => [([i], [b])]
      | (S, bs) :: rest => (i :: S, b :: bs) :: rest) = _
    rw [ih]

/-- Every block is nonempty with as many bits as positions. -/
def GoodI : List (List Nat × List Bool) -> Prop
  | [] => True
  | (S, bits) :: I => S.length = bits.length /\ 1 <= S.length /\ GoodI I

theorem unfl_fl : forall I : List (List Nat × List Bool), GoodI I -> unfl (fl I) = I
  | [], _ => rfl
  | (S, bits) :: I, h => by
    show unfl (fb S bits ++ fl I) = (S, bits) :: I
    rw [unfl_fb (fl I) S bits h.1 h.2.1, unfl_fl I h.2.2]

theorem len_fb : forall (S : List Nat) (bits : List Bool), S.length = bits.length ->
    (fb S bits).length = S.length
  | [], _, _ => rfl
  | _ :: _, [], hl => nomatch hl
  | i :: [], b :: _, _ => rfl
  | i :: j :: S', b :: bits, hl => by
    show (fb (j :: S') bits).length + 1 = (j :: S').length + 1
    rw [len_fb (j :: S') bits (Nat.succ.inj hl)]

theorem mem_fb (w : Nat) : forall (S : List Nat) (bits : List Bool), (forall i, i ∈ S -> i < w) ->
    forall x, x ∈ fb S bits -> x.1 < w
  | [], _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | i :: [], b :: _, hS, x, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact hS i (List.Mem.head _)
    | inr h' => exact nomatch h'
  | i :: j :: S', b :: bits, hS, x, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact hS i (List.Mem.head _)
    | inr h' => exact mem_fb w (j :: S') bits (fun k hk => hS k (List.Mem.tail i hk)) x h'

/-- 0, 1, ..., w - 1. -/
def rngL : Nat -> List Nat
  | 0 => []
  | w + 1 => rngL w ++ [w]

theorem len_rngL : forall w, (rngL w).length = w
  | 0 => rfl
  | w + 1 => by
    show (rngL w ++ [w]).length = w + 1
    rw [len_app, len_rngL w]; rfl

theorem mem_rngL : forall w i, i < w -> i ∈ rngL w
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | w + 1, i, h => by
    cases Nat.lt_or_ge i w with
    | inl hl => exact mem_app_l _ _ (mem_rngL w i hl)
    | inr hg =>
      have e : i = w := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]; exact mem_app_r _ _ (List.Mem.head _)

/-- All triples with position below w. -/
def bools : List Bool := [false, true]

def trip (w : Nat) : List Tri := prodL (prodL bools bools) (rngL w)

theorem len_trip (w : Nat) : (trip w).length = w * 4 := by
  show (prodL (prodL bools bools) (rngL w)).length = w * 4
  rw [len_prodL, len_prodL, len_rngL]; rfl

theorem mem_bools : forall b : Bool, b ∈ bools
  | false => List.Mem.head _
  | true => List.Mem.tail _ (List.Mem.head _)

theorem mem_trip (w : Nat) (x : Tri) (h : x.1 < w) : x ∈ trip w := by
  obtain ⟨i, b, c⟩ := x
  exact mem_prodL _ (b, c) (mem_prodL bools c (mem_bools c) bools b (mem_bools b)) (rngL w) i
    (mem_rngL w i h)

/-- All sequences of s triples with positions below w. -/
def TL (w : Nat) : Nat -> List (List Tri)
  | 0 => [[]]
  | s + 1 => (prodL (TL w s) (trip w)).map (fun p => p.1 :: p.2)

theorem len_tl (w : Nat) : forall s, (TL w s).length = (w * 4) ^ s
  | 0 => rfl
  | s + 1 => by
    show ((prodL (TL w s) (trip w)).map (fun p => p.1 :: p.2)).length = (w * 4) ^ (s + 1)
    rw [len_map, len_prodL, len_trip, len_tl w s, Nat.pow_succ, Nat.mul_comm]

theorem tl_complete (w : Nat) : forall (l : List Tri), (forall x, x ∈ l -> x.1 < w) -> l ∈ TL w l.length
  | [], _ => List.Mem.head _
  | x :: l, h =>
    mem_map' (fun p : Tri × List Tri => p.1 :: p.2) _ (x, l)
      (mem_prodL (TL w l.length) l (tl_complete w l (fun y hy => h y (List.Mem.tail x hy)))
        (trip w) x (mem_trip w x (h x (List.Mem.head l))))

theorem len_fl : forall I : List (List Nat × List Bool), GoodI I ->
    (fl I).length = (I.map (fun p => p.1.length)).foldr (fun a b => a + b) 0
  | [], _ => rfl
  | (S, bits) :: I, h => by
    show (fb S bits ++ fl I).length = S.length + _
    rw [len_app, len_fb S bits h.1, len_fl I h.2.2]

theorem mem_fl (w : Nat) : forall I : List (List Nat × List Bool),
    (forall p, p ∈ I -> forall i, i ∈ p.1 -> i < w) -> forall x, x ∈ fl I -> x.1 < w
  | [], _, _, h => nomatch h
  | (S, bits) :: I, hI, x, h => by
    cases mem_app_inv _ _ h with
    | inl h1 => exact mem_fb w S bits (hI (S, bits) (List.Mem.head I)) x h1
    | inr h2 => exact mem_fl w I (fun p hp => hI p (List.Mem.tail _ hp)) x h2

end Found.Pnp372

#print axioms Found.Pnp372.unfl_fb
#print axioms Found.Pnp372.unfl_fl
#print axioms Found.Pnp372.len_fb
#print axioms Found.Pnp372.mem_fb
#print axioms Found.Pnp372.len_rngL
#print axioms Found.Pnp372.mem_rngL
#print axioms Found.Pnp372.len_trip
#print axioms Found.Pnp372.mem_bools
#print axioms Found.Pnp372.mem_trip
#print axioms Found.Pnp372.len_tl
#print axioms Found.Pnp372.tl_complete
#print axioms Found.Pnp372.len_fl
#print axioms Found.Pnp372.mem_fl
