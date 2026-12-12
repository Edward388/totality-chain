/-
  T330 piece 434. found/Pnp434 -- the side information of a sequence path as one sequence of
  quadruples (route W, algorithmic side: eighth counting piece of the extended switching lemma).

  Pnp372 flattens the side information of one DNF into triples (position, bit, last-of-block).
  For a sequence of DNFs each triple gets a fourth bit marking the last triple of its DNF (mk), and
  the per-DNF lists are concatenated (flS). unS cuts the quadruples back at the marks, so
  unS (flS Is) = Is.map fl and (unS (flS Is)).map unfl = Is when every DNF contributes a nonempty
  good block list (GoodS; unflS_flS). The sequences of s quadruples with positions below w are
  listed by QL w s, which has (8w)^s members (len_ql) and contains every such sequence
  (ql_complete); flS has as many quadruples as all the triples (len_flS) and keeps positions
  below w (mem_flS).
    * mk, flS, unS, unS_mk, len_mk, mem_mk, GoodS, fl_pos, unS_flS, map_unfl, unflS_flS,
      len_flS, mem_flS;
    * quad, len_quad, mem_quad, QL, len_ql, ql_complete.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp372
import found.Pnp433

namespace Found.Pnp434

open Found.Pnp362 (mem_app_l mem_app_r mem_app_inv)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp368 (len_app len_map mem_map' prodL len_prodL mem_prodL)
open Found.Pnp372 (Tri fb fl unfl unfl_fl len_fb mem_fl GoodI bools mem_bools trip len_trip mem_trip)

abbrev Qd := Tri × Bool

/-- Mark the last triple of one DNF. -/
def mk : List Tri -> List Qd
  | [] => []
  | x :: l => match l with
    | [] => [(x, true)]
    | y :: l' => (x, false) :: mk (y :: l')

/-- All DNFs of the sequence. -/
def flS : List (List (List Nat × List Bool)) -> List Qd
  | [] => []
  | I :: Is => mk (fl I) ++ flS Is

/-- Cut the quadruples back at the marks. -/
def unS : List Qd -> List (List Tri)
  | [] => []
  | (x, true) :: l => [x] :: unS l
  | (x, false) :: l => match unS l with
    | [] => [[x]]
    | L :: rest => (x :: L) :: rest

theorem unS_mk (L : List Qd) : forall T : List Tri, 1 <= T.length -> unS (mk T ++ L) = T :: unS L
  | [], h => nomatch h
  | _ :: [], _ => rfl
  | x :: y :: l', _ => by
    have ih := unS_mk L (y :: l') (Nat.succ_le_succ (Nat.zero_le _))
    show unS ((x, false) :: (mk (y :: l') ++ L)) = (x :: y :: l') :: unS L
    show (match unS (mk (y :: l') ++ L) with
      | [] => [[x]]
      | L' :: rest => (x :: L') :: rest) = _
    rw [ih]

theorem len_mk : forall T : List Tri, (mk T).length = T.length
  | [] => rfl
  | _ :: [] => rfl
  | _ :: y :: l => by
    show (mk (y :: l)).length + 1 = (y :: l).length + 1
    rw [len_mk (y :: l)]

theorem mem_mk (w : Nat) : forall T : List Tri, (forall y, y ∈ T -> y.1 < w) ->
    forall x, x ∈ mk T -> x.1.1 < w
  | [], _, _, h => nomatch h
  | y :: [], hT, x, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact hT y (List.Mem.head _)
    | inr h' => exact nomatch h'
  | y :: z :: l, hT, x, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact hT y (List.Mem.head _)
    | inr h' => exact mem_mk w (z :: l) (fun u hu => hT u (List.Mem.tail y hu)) x h'

/-- Every DNF contributes a nonempty good block list. -/
def GoodS : List (List (List Nat × List Bool)) -> Prop
  | [] => True
  | I :: Is => GoodI I /\ 1 <= I.length /\ GoodS Is

theorem fl_pos : forall I : List (List Nat × List Bool), GoodI I -> 1 <= I.length -> 1 <= (fl I).length
  | [], _, h => nomatch h
  | (S, bits) :: I, hg, _ => by
    show 1 <= (fb S bits ++ fl I).length
    rw [len_app, len_fb S bits hg.1]
    exact Nat.le_trans hg.2.1 (Nat.le_add_right _ _)

theorem unS_flS : forall Is : List (List (List Nat × List Bool)), GoodS Is -> unS (flS Is) = Is.map fl
  | [], _ => rfl
  | I :: Is, h => by
    show unS (mk (fl I) ++ flS Is) = fl I :: Is.map fl
    rw [unS_mk (flS Is) (fl I) (fl_pos I h.1 h.2.1), unS_flS Is h.2.2]

theorem map_unfl : forall Is : List (List (List Nat × List Bool)), GoodS Is -> (Is.map fl).map unfl = Is
  | [], _ => rfl
  | I :: Is, h => by
    show unfl (fl I) :: (Is.map fl).map unfl = I :: Is
    rw [unfl_fl I h.1, map_unfl Is h.2.2]

/-- The quadruples determine the side information of the whole sequence. -/
theorem unflS_flS (Is : List (List (List Nat × List Bool))) (h : GoodS Is) :
    (unS (flS Is)).map unfl = Is := by
  rw [unS_flS Is h, map_unfl Is h]

theorem len_flS : forall Is : List (List (List Nat × List Bool)),
    (flS Is).length = (Is.map (fun I => (fl I).length)).foldr (fun a b => a + b) 0
  | [] => rfl
  | I :: Is => by
    show (mk (fl I) ++ flS Is).length = (fl I).length + _
    rw [len_app, len_mk, len_flS Is]

theorem mem_flS (w : Nat) : forall Is : List (List (List Nat × List Bool)),
    (forall I, I ∈ Is -> forall p, p ∈ I -> forall i, i ∈ p.1 -> i < w) ->
    forall x, x ∈ flS Is -> x.1.1 < w
  | [], _, _, h => nomatch h
  | I :: Is, hI, x, h => by
    cases mem_app_inv _ _ h with
    | inl h1 => exact mem_mk w (fl I) (mem_fl w I (hI I (List.Mem.head Is))) x h1
    | inr h2 => exact mem_flS w Is (fun J hJ => hI J (List.Mem.tail I hJ)) x h2

/-- All quadruples with position below w. -/
def quad (w : Nat) : List Qd := prodL bools (trip w)

theorem len_quad (w : Nat) : (quad w).length = w * 4 * 2 := by
  show (prodL bools (trip w)).length = w * 4 * 2
  rw [len_prodL, len_trip]; rfl

theorem mem_quad (w : Nat) (x : Qd) (h : x.1.1 < w) : x ∈ quad w := by
  obtain ⟨t, e⟩ := x
  exact mem_prodL bools e (mem_bools e) (trip w) t (mem_trip w t h)

/-- All sequences of s quadruples with positions below w. -/
def QL (w : Nat) : Nat -> List (List Qd)
  | 0 => [[]]
  | s + 1 => (prodL (QL w s) (quad w)).map (fun p => p.1 :: p.2)

theorem len_ql (w : Nat) : forall s, (QL w s).length = (w * 4 * 2) ^ s
  | 0 => rfl
  | s + 1 => by
    show ((prodL (QL w s) (quad w)).map (fun p => p.1 :: p.2)).length = (w * 4 * 2) ^ (s + 1)
    rw [len_map, len_prodL, len_quad, len_ql w s, Nat.pow_succ, Nat.mul_comm]

theorem ql_complete (w : Nat) : forall (l : List Qd), (forall x, x ∈ l -> x.1.1 < w) -> l ∈ QL w l.length
  | [], _ => List.Mem.head _
  | x :: l, h =>
    mem_map' (fun p : Qd × List Qd => p.1 :: p.2) _ (x, l)
      (mem_prodL (QL w l.length) l (ql_complete w l (fun y hy => h y (List.Mem.tail x hy)))
        (quad w) x (mem_quad w x (h x (List.Mem.head l))))

end Found.Pnp434

#print axioms Found.Pnp434.unS_mk
#print axioms Found.Pnp434.len_mk
#print axioms Found.Pnp434.mem_mk
#print axioms Found.Pnp434.fl_pos
#print axioms Found.Pnp434.unS_flS
#print axioms Found.Pnp434.map_unfl
#print axioms Found.Pnp434.unflS_flS
#print axioms Found.Pnp434.len_flS
#print axioms Found.Pnp434.mem_flS
#print axioms Found.Pnp434.len_quad
#print axioms Found.Pnp434.mem_quad
#print axioms Found.Pnp434.len_ql
#print axioms Found.Pnp434.ql_complete
