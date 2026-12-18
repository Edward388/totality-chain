/-
  hodge/DetScale.lean — HODGE goal HC-R2a-2 (homogeneity of the Fubini–Study form, the determinant): multiplying
  every entry of an n-row matrix by s multiplies stmt/hodgef/Proj.gdet n by s^n (gpow s n). By induction on n
  along the first-row expansion; the expansion is linear in each term.
    gadd_cm, gneg_cm, mul_swap, gone_mul    component identities
    nth_map, erase_map, map_erase, len_map  list tools
    fold_congr, fold_lin                    the expansion fold
    det_scale                               the statement
  Lean 4 core plus hodge/HomTools. Proofs by hand.
-/
import hodge.IteHand
import hodge.HomTools

namespace DetScale
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem gadd_cm (c a b : GQ) : gadd (gmul c a) (gmul c b) = gmul c (gadd a b) := by
  cases c with
  | mk c1 c2 =>
  cases a with
  | mk a1 a2 =>
  cases b with
  | mk b1 b2 =>
  have e1 : (A (A (M c1 a1) (N (M c2 a2))) (A (M c1 b1) (N (M c2 b2)))) = (A (M c1 (A a1 b1)) (N (M c2 (A a2 b2)))) := by lib_ring
  have e2 : (A (A (M c1 a2) (M c2 a1)) (A (M c1 b2) (M c2 b1))) = (A (M c1 (A a2 b2)) (M c2 (A a1 b1))) := by lib_ring
  show ((A (A (M c1 a1) (N (M c2 a2))) (A (M c1 b1) (N (M c2 b2)))), (A (A (M c1 a2) (M c2 a1)) (A (M c1 b2) (M c2 b1)))) = ((A (M c1 (A a1 b1)) (N (M c2 (A a2 b2)))), (A (M c1 (A a2 b2)) (M c2 (A a1 b1))))
  rw [e1, e2]

theorem gneg_cm (c t : GQ) : gneg (gmul c t) = gmul c (gneg t) := by
  cases c with
  | mk c1 c2 =>
  cases t with
  | mk t1 t2 =>
  have e1 : (N (A (M c1 t1) (N (M c2 t2)))) = (A (M c1 (N t1)) (N (M c2 (N t2)))) := by lib_ring
  have e2 : (N (A (M c1 t2) (M c2 t1))) = (A (M c1 (N t2)) (M c2 (N t1))) := by lib_ring
  show ((N (A (M c1 t1) (N (M c2 t2)))), (N (A (M c1 t2) (M c2 t1)))) = ((A (M c1 (N t1)) (N (M c2 (N t2)))), (A (M c1 (N t2)) (M c2 (N t1))))
  rw [e1, e2]

theorem mul_swap (s x P y : GQ) : gmul (gmul s x) (gmul P y) = gmul (gmul P s) (gmul x y) := by
  cases s with
  | mk s1 s2 =>
  cases x with
  | mk x1 x2 =>
  cases P with
  | mk P1 P2 =>
  cases y with
  | mk y1 y2 =>
  have e1 : (A (M (A (M s1 x1) (N (M s2 x2))) (A (M P1 y1) (N (M P2 y2)))) (N (M (A (M s1 x2) (M s2 x1)) (A (M P1 y2) (M P2 y1))))) = (A (M (A (M P1 s1) (N (M P2 s2))) (A (M x1 y1) (N (M x2 y2)))) (N (M (A (M P1 s2) (M P2 s1)) (A (M x1 y2) (M x2 y1))))) := by lib_ring
  have e2 : (A (M (A (M s1 x1) (N (M s2 x2))) (A (M P1 y2) (M P2 y1))) (M (A (M s1 x2) (M s2 x1)) (A (M P1 y1) (N (M P2 y2))))) = (A (M (A (M P1 s1) (N (M P2 s2))) (A (M x1 y2) (M x2 y1))) (M (A (M P1 s2) (M P2 s1)) (A (M x1 y1) (N (M x2 y2))))) := by lib_ring
  show ((A (M (A (M s1 x1) (N (M s2 x2))) (A (M P1 y1) (N (M P2 y2)))) (N (M (A (M s1 x2) (M s2 x1)) (A (M P1 y2) (M P2 y1))))), (A (M (A (M s1 x1) (N (M s2 x2))) (A (M P1 y2) (M P2 y1))) (M (A (M s1 x2) (M s2 x1)) (A (M P1 y1) (N (M P2 y2)))))) = ((A (M (A (M P1 s1) (N (M P2 s2))) (A (M x1 y1) (N (M x2 y2)))) (N (M (A (M P1 s2) (M P2 s1)) (A (M x1 y2) (M x2 y1))))), (A (M (A (M P1 s1) (N (M P2 s2))) (A (M x1 y2) (M x2 y1))) (M (A (M P1 s2) (M P2 s1)) (A (M x1 y1) (N (M x2 y2))))))
  rw [e1, e2]

theorem gone_mul (x : GQ) : gmul gone x = x := by
  cases x with
  | mk x1 x2 =>
  have e1 : A (M ratR.one x1) (N (M ratR.zero x2)) = x1 := by lib_ring
  have e2 : A (M ratR.one x2) (M ratR.zero x1) = x2 := by lib_ring
  show (A (M ratR.one x1) (N (M ratR.zero x2)), A (M ratR.one x2) (M ratR.zero x1)) = (x1, x2)
  rw [e1, e2]

theorem nth_map (s : GQ) (row : List GQ) (j : Nat) : nthD (row.map (gmul s)) j gzero = gmul s (nthD row j gzero) :=
  HomTools.nth_scale s row j

theorem erase_map {α β : Type} (f : α → β) : ∀ (l : List α) (j : Nat), eraseAt (l.map f) j = (eraseAt l j).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, j + 1 => by
    show f a :: eraseAt (l.map f) j = f a :: (eraseAt l j).map f
    rw [erase_map f l j]

theorem map_erase (s : GQ) (j : Nat) : ∀ rest : List (List GQ),
    (rest.map (fun r => r.map (gmul s))).map (fun r => eraseAt r j)
      = (rest.map (fun r => eraseAt r j)).map (fun r => r.map (gmul s))
  | [] => rfl
  | r :: rest => by
    show eraseAt (r.map (gmul s)) j :: _ = (eraseAt r j).map (gmul s) :: _
    rw [erase_map, map_erase s j rest]

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by
    show (l.map f).length + 1 = l.length + 1
    rw [len_map f l]

theorem fold_congr {β : Type} (f g : GQ → β → GQ) (h : ∀ a j, f a j = g a j) :
    ∀ (l : List β) (acc : GQ), l.foldl f acc = l.foldl g acc
  | [], _ => rfl
  | j :: l, acc => by
    show l.foldl f (f acc j) = l.foldl g (g acc j)
    rw [h acc j, fold_congr f g h l (g acc j)]

theorem fold_lin (C : GQ) (T : Nat → GQ) : ∀ (l : List Nat) (acc : GQ),
    l.foldl (fun a j => gadd a (if j % 2 = 0 then gmul C (T j) else gneg (gmul C (T j)))) (gmul C acc)
      = gmul C (l.foldl (fun a j => gadd a (if j % 2 = 0 then T j else gneg (T j))) acc)
  | [], _ => rfl
  | j :: l, acc => by
    show l.foldl _ (gadd (gmul C acc) (if j % 2 = 0 then gmul C (T j) else gneg (gmul C (T j))))
      = gmul C (l.foldl _ (gadd acc (if j % 2 = 0 then T j else gneg (T j))))
    have e : gadd (gmul C acc) (if j % 2 = 0 then gmul C (T j) else gneg (gmul C (T j)))
        = gmul C (gadd acc (if j % 2 = 0 then T j else gneg (T j))) := by
      cases Nat.decEq (j % 2) 0 with
      | isTrue h => rw [IteHand.ite_t h, IteHand.ite_t h, gadd_cm]
      | isFalse h => rw [IteHand.ite_f h, IteHand.ite_f h, gneg_cm, gadd_cm]
    rw [e, fold_lin C T l]

/-- **Scaling every entry by s multiplies the determinant by s^n.** -/
theorem det_scale (s : GQ) : ∀ (n : Nat) (rows : List (List GQ)), rows.length = n →
    gdet n (rows.map (fun r => r.map (gmul s))) = gmul (gpow s n) (gdet n rows)
  | 0, _, _ => (gone_mul gone).symm
  | _ + 1, [], h => nomatch h
  | n + 1, row :: rest, h => by
    have hr : rest.length = n := Nat.succ.inj h
    let T : Nat → GQ := fun j => gmul (nthD row j gzero) (gdet n (rest.map (fun r => eraseAt r j)))
    show (List.range (n + 1)).foldl (fun a j =>
        gadd a (if j % 2 = 0 then gmul (nthD (row.map (gmul s)) j gzero)
            (gdet n ((rest.map (fun r => r.map (gmul s))).map (fun r => eraseAt r j)))
          else gneg (gmul (nthD (row.map (gmul s)) j gzero)
            (gdet n ((rest.map (fun r => r.map (gmul s))).map (fun r => eraseAt r j)))))) gzero
      = gmul (gpow s (n + 1)) ((List.range (n + 1)).foldl (fun a j =>
        gadd a (if j % 2 = 0 then T j else gneg (T j))) gzero)
    have ht : ∀ j, gmul (nthD (row.map (gmul s)) j gzero)
        (gdet n ((rest.map (fun r => r.map (gmul s))).map (fun r => eraseAt r j))) = gmul (gpow s (n + 1)) (T j) := by
      intro j
      have hl : (rest.map (fun r => eraseAt r j)).length = n := (len_map _ rest).trans hr
      rw [nth_map, map_erase, det_scale s n _ hl]
      exact mul_swap s _ (gpow s n) _
    rw [fold_congr _ (fun a j => gadd a (if j % 2 = 0 then gmul (gpow s (n + 1)) (T j)
      else gneg (gmul (gpow s (n + 1)) (T j)))) (fun a j => by rw [ht j]) (List.range (n + 1)) gzero]
    have hf := fold_lin (gpow s (n + 1)) T (List.range (n + 1)) gzero
    rw [HomTools.gmul_zero] at hf
    exact hf

end DetScale

#print axioms DetScale.gadd_cm
#print axioms DetScale.gneg_cm
#print axioms DetScale.mul_swap
#print axioms DetScale.gone_mul
#print axioms DetScale.nth_map
#print axioms DetScale.erase_map
#print axioms DetScale.map_erase
#print axioms DetScale.len_map
#print axioms DetScale.fold_congr
#print axioms DetScale.fold_lin
#print axioms DetScale.det_scale
