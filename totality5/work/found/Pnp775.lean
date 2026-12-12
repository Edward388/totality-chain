/-
  T330 piece 775. found/Pnp775 -- a computable language with no short circuits (route (a)-3: the
  diagonal language of Kannan-type lower bounds, first as an explicit computable function).

  idxB x is the position of x in Pnp8.allBits |x| (first bit false: first half). Reading a table p
  of length pow2 n at the positions of all inputs gives p back (read_tab). hardTab n L is the first
  table of length pow2 n (in the order of allBits) missed by the decoded tables of all
  descriptions of length at most L (Pnp17.findMiss, computable). KanL Lf x reads hardTab |x|
  (Lf |x|) at position idxB x. If pow2 (Lf n + 1) <= pow2 (pow2 n), no circuit with a description
  of length at most Lf n computes KanL Lf on all inputs of length n (kan_hard). Placing KanL in a
  low level of the hierarchy (Kannan) is the next step.
    * idxB, tkL, dpL, hardTab, KanL; idx_lt, tk_dp, len_tk, len_dp, add_cancel_r, rdW_app_l, rdW_app_r, map_app',
      map_mapC, read_tab, hardTab_spec, kan_tab, kan_hard.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp769

namespace Found.Pnp775

open Found.Pnp8 (allBits mapC InL allBits_len)
open Found.Pnp9 (pow2 length_allBits)
open Found.Pnp17 (memL findMiss findMiss_none findMiss_some pigeon nodup_allBits mem_of_InL)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp191 (asg)
open Found.Pnp760 (encD tabC tabD tabD_encD)
open Found.Pnp763 (allLe len_map' len_app' len_allLe mem_allLe InL_map)
open Found.Pnp769 (tabL map_congr_in tab_of_circ)

/-- The position of x in allBits |x|. -/
def idxB : List Bool -> Nat
  | [] => 0
  | false :: x => idxB x
  | true :: x => pow2 x.length + idxB x

theorem idx_lt : forall x : List Bool, idxB x < pow2 x.length
  | [] => Nat.lt_succ_self 0
  | false :: x => Nat.lt_of_lt_of_le (idx_lt x) (Nat.le_add_right _ _)
  | true :: x => Nat.add_lt_add_left (idx_lt x) _

def tkL : Nat -> List Bool -> List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: tkL n l

def dpL : Nat -> List Bool -> List Bool
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dpL n l

theorem tk_dp : forall (n : Nat) (l : List Bool), tkL n l ++ dpL n l = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, a :: l => congrArg (List.cons a) (tk_dp n l)

theorem len_tk : forall (n : Nat) (l : List Bool), n <= l.length -> (tkL n l).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: l, h => congrArg Nat.succ (len_tk n l (Nat.le_of_succ_le_succ h))

theorem len_dp : forall (n : Nat) (l : List Bool), n <= l.length -> (dpL n l).length + n = l.length
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: l, h => congrArg Nat.succ (len_dp n l (Nat.le_of_succ_le_succ h))

theorem add_cancel_r : forall (a b k : Nat), a + k = b + k -> a = b
  | _, _, 0, h => h
  | a, b, k + 1, h => add_cancel_r a b k (Nat.succ.inj h)

theorem rdW_app_l : forall (p q : List Bool) (i : Nat), i < p.length -> rdW (p ++ q) i = rdW p i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: p, q, i + 1, h => rdW_app_l p q i (Nat.lt_of_succ_lt_succ h)

theorem rdW_app_r : forall (p q : List Bool) (i : Nat), rdW (p ++ q) (p.length + i) = rdW q i
  | [], q, i => by
    show rdW q (0 + i) = rdW q i
    rw [Nat.zero_add]
  | a :: p, q, i => by
    show rdW (a :: (p ++ q)) (p.length + 1 + i) = rdW q i
    rw [Nat.add_right_comm]
    exact rdW_app_r p q i

theorem map_app' {β : Type} (f : List Bool -> β) : forall (A B : List (List Bool)),
    (A ++ B).map f = A.map f ++ B.map f
  | [], _ => rfl
  | a :: A, B => congrArg (List.cons (f a)) (map_app' f A B)

theorem map_mapC {β : Type} (f : List Bool -> β) (b : Bool) : forall A : List (List Bool),
    (mapC b A).map f = A.map (fun x => f (b :: x))
  | [] => rfl
  | a :: A => congrArg (List.cons (f (b :: a))) (map_mapC f b A)

/-- Reading a table at the positions of all inputs gives it back. -/
theorem read_tab : forall (n : Nat) (p : List Bool), p.length = pow2 n ->
    (allBits n).map (fun x => rdW p (idxB x)) = p
  | 0, [], h => Nat.noConfusion h
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | n + 1, p, h => by
    have h1 : pow2 n <= p.length := by rw [h]; exact Nat.le_add_right _ _
    have l1 : (tkL (pow2 n) p).length = pow2 n := len_tk (pow2 n) p h1
    have l2 : (dpL (pow2 n) p).length = pow2 n := by
      have e := len_dp (pow2 n) p h1
      rw [h] at e
      exact add_cancel_r _ _ _ e
    have ep : p = tkL (pow2 n) p ++ dpL (pow2 n) p := (tk_dp (pow2 n) p).symm
    show (mapC false (allBits n) ++ mapC true (allBits n)).map (fun x => rdW p (idxB x)) = p
    rw [map_app', map_mapC, map_mapC]
    have e1 : (allBits n).map (fun x => rdW p (idxB (false :: x))) =
        (allBits n).map (fun x => rdW (tkL (pow2 n) p) (idxB x)) :=
      map_congr_in _ _ _ (fun x hx =>
        (congrArg (fun q => rdW q (idxB x)) ep).trans
          (rdW_app_l _ _ _ (by rw [l1, <- allBits_len n x hx]; exact idx_lt x)))
    have e2 : (allBits n).map (fun x => rdW p (idxB (true :: x))) =
        (allBits n).map (fun x => rdW (dpL (pow2 n) p) (idxB x)) :=
      map_congr_in _ _ _ (fun x hx => by
        show rdW p (pow2 x.length + idxB x) = _
        rw [allBits_len n x hx]
        have t := (congrArg (fun q => rdW q ((tkL (pow2 n) p).length + idxB x)) ep).trans
          (rdW_app_r (tkL (pow2 n) p) (dpL (pow2 n) p) (idxB x))
        rw [l1] at t
        exact t)
    rw [e1, e2, read_tab n _ l1, read_tab n _ l2]
    exact ep.symm

/-- The first table on n inputs missed by all descriptions of length at most L. -/
def hardTab (n L : Nat) : List Bool :=
  match findMiss ((allLe L).map (tabD (fun _ => n) [])) (allBits (pow2 n)) with
  | none => []
  | some p => p

theorem hardTab_spec (n L : Nat) (h : pow2 (L + 1) <= pow2 (pow2 n)) :
    (hardTab n L).length = pow2 n /\ memL (hardTab n L) ((allLe L).map (tabD (fun _ => n) [])) = false := by
  have hA : ((allLe L).map (tabD (fun _ => n) [])).length < pow2 (pow2 n) := by
    rw [len_map']
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (len_allLe L))) h
  unfold hardTab
  cases hf : findMiss ((allLe L).map (tabD (fun _ => n) [])) (allBits (pow2 n)) with
  | none =>
    have hle := pigeon (allBits (pow2 n)) _ (nodup_allBits (pow2 n)) (findMiss_none _ _ hf)
    rw [length_allBits] at hle
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hA hle))
  | some p =>
    have r := findMiss_some _ p _ hf
    exact And.intro (allBits_len _ p r.1) r.2

/-- The diagonal language: the missed table read at the position of the input. -/
def KanL (Lf : Nat -> Nat) (x : List Bool) : Bool := rdW (hardTab x.length (Lf x.length)) (idxB x)

theorem kan_tab (Lf : Nat -> Nat) (n : Nat) (h : pow2 (Lf n + 1) <= pow2 (pow2 n)) :
    tabL n (KanL Lf) = hardTab n (Lf n) := by
  have e : tabL n (KanL Lf) = (allBits n).map (fun x => rdW (hardTab n (Lf n)) (idxB x)) :=
    map_congr_in _ _ _ (fun x hx => by
      show rdW (hardTab x.length (Lf x.length)) (idxB x) = _
      rw [allBits_len n x hx])
  rw [e]
  exact read_tab n _ (hardTab_spec n (Lf n) h).1

/-- No circuit with a description of length at most Lf n computes KanL Lf on length n. -/
theorem kan_hard (Lf : Nat -> Nat) (n : Nat) (h : pow2 (Lf n + 1) <= pow2 (pow2 n)) (C : Circ) (o : Nat)
    (hl : (encD C o).length <= Lf n) :
    Not (forall x : List Bool, x.length = n -> rdW (evalC (asg x) C) o = KanL Lf x) := fun hc => by
  have et : tabC n C o = hardTab n (Lf n) := (tab_of_circ n (KanL Lf) C o hc).trans (kan_tab Lf n h)
  have hin := InL_map (tabD (fun _ => n) []) _ _ (mem_allLe _ (Lf n) hl)
  have e : tabD (fun _ => n) [] (encD C o) = hardTab n (Lf n) := (tabD_encD (fun _ => n) [] C o).trans et
  rw [e] at hin
  have hm := mem_of_InL _ _ hin
  rw [(hardTab_spec n (Lf n) h).2] at hm
  exact Bool.noConfusion hm

end Found.Pnp775

#print axioms Found.Pnp775.idx_lt
#print axioms Found.Pnp775.tk_dp
#print axioms Found.Pnp775.len_tk
#print axioms Found.Pnp775.len_dp
#print axioms Found.Pnp775.add_cancel_r
#print axioms Found.Pnp775.rdW_app_l
#print axioms Found.Pnp775.rdW_app_r
#print axioms Found.Pnp775.map_app'
#print axioms Found.Pnp775.map_mapC
#print axioms Found.Pnp775.read_tab
#print axioms Found.Pnp775.hardTab_spec
#print axioms Found.Pnp775.kan_tab
#print axioms Found.Pnp775.kan_hard
