/-
  T330 piece 2665. found/Pnp2665 -- H67 path (i), piece K6d-13b: the witness strings as circuits and as codes.
  Every string w of length L is read as the gate list toV L w = (gl L (readUn w).2, (readUn w).1) (Pnp2623). The circuit
  list RW keeps the strings whose gate list is well formed of size at most s (goodB, a Boolean test with goodB_ok), and
  the code list CdW (ps, y) keeps those of them consistent with f on ps ++ [y]. Then the three hypotheses of
  Pnp2663.good_setG hold: |CdW q| = Ec f RW (ps ++ [y]) (cd_cnt), every code has length L (cd_len), no code repeats
  (cd_flat, from Owf2.count_one), and every circuit of RW is good (rw_good).
    * wfcB_ok, goodB_ok, len_map', filt_map, cnt_true, InL_filt, mem_filt_inv, count_filt_le, count_pos, cd_cnt, cd_len,
      cd_flat, rw_good.
  CIC dependence: none.
-/
import found.Pnp2664
namespace Found.Pnp2665
set_option autoImplicit false
open Found.Pnp8 (InL allBits allBits_len)
open Found.Owf1 (count beqL)
open Found.Pnp2512 (NG WFC)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec)

/-- A string read as a gate list with an output wire. -/
def toV (L : Nat) (w : List Bool) : Prod (List NG) Nat := (Found.Pnp2623.gl L (Found.Pnp238.readUn w).2, (Found.Pnp238.readUn w).1)

def wfcB (n : Nat) : Nat -> List NG -> Bool
  | _, [] => true
  | k, g :: C => Nat.blt g.1 (n + k) && Nat.blt g.2 (n + k) && wfcB n (k + 1) C

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact nomatch h
theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact nomatch h

theorem wfcB_ok (n : Nat) : forall (k : Nat) (C : List NG), wfcB n k C = true -> WFC n k C
  | _, [], _ => True.intro
  | k, g :: C, h => by
    have h1 := and_l (and_l h)
    have h2 := and_r (and_l h)
    exact ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩, wfcB_ok n (k + 1) C (and_r h)⟩

def goodB (n s : Nat) (V : Prod (List NG) Nat) : Bool :=
  wfcB (n + 1) 0 V.1 && Nat.blt V.2 (n + 1 + V.1.length) && Nat.ble V.1.length s

theorem goodB_ok (n s : Nat) (V : Prod (List NG) Nat) (h : goodB n s V = true) : GoodR (n + 1) s V :=
  ⟨wfcB_ok (n + 1) 0 V.1 (and_l (and_l h)), Nat.le_of_ble_eq_true (and_r (and_l h)), Nat.le_of_ble_eq_true (and_r h)⟩

/-- The circuits read from good strings of length L. -/
def RW (n s L : Nat) : List (Prod (List NG) Nat) := (filt (fun w => goodB n s (toV L w)) (allBits L)).map (toV L)

/-- The codes: good strings of length L consistent with f on ps ++ [y]. -/
def CdW (n s L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) : List (List Bool) :=
  filt (fun w => rightAll f (q.1 ++ [q.2]) (toV L w)) (filt (fun w => goodB n s (toV L w)) (allBits L))

theorem len_map' {A B : Type} (g : A -> B) : forall l : List A, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg (fun q => q + 1) (len_map' g l)

theorem filt_map {A B : Type} (p : B -> Bool) (g : A -> B) : forall l : List A, filt p (l.map g) = (filt (fun a => p (g a)) l).map g
  | [] => rfl
  | a :: l => by
    show cond (p (g a)) (g a :: filt p (l.map g)) (filt p (l.map g)) = (cond (p (g a)) (a :: filt _ l) (filt _ l)).map g
    rw [filt_map p g l]
    cases p (g a) <;> rfl

theorem cnt_true : forall l : List (List Bool), count (fun _ => true) l = l.length
  | [] => rfl
  | _ :: l => by show count _ l + 1 = l.length + 1; rw [cnt_true l]

theorem InL_filt (p : List Bool -> Bool) (z : List Bool) : forall l : List (List Bool), InL z (filt p l) -> InL z l
  | [], h => h
  | a :: l, h => by
    have h' : InL z (cond (p a) (a :: filt p l) (filt p l)) := h
    cases ep : p a with
    | false => rw [ep] at h'; exact Or.inr (InL_filt p z l h')
    | true =>
      rw [ep] at h'
      cases h' with
      | inl e => exact Or.inl e
      | inr h2 => exact Or.inr (InL_filt p z l h2)

theorem mem_filt_inv {A : Type} (p : A -> Bool) (a : A) : forall l : List A, List.Mem a (filt p l) -> p a = true /\ List.Mem a l
  | [], h => nomatch h
  | b :: l, h => by
    have h' : List.Mem a (cond (p b) (b :: filt p l) (filt p l)) := h
    cases ep : p b with
    | false => rw [ep] at h'; exact ⟨(mem_filt_inv p a l h').1, .tail _ (mem_filt_inv p a l h').2⟩
    | true =>
      rw [ep] at h'
      cases h' with
      | head => exact ⟨ep, .head _⟩
      | tail _ h2 => exact ⟨(mem_filt_inv p a l h2).1, .tail _ (mem_filt_inv p a l h2).2⟩

theorem count_filt_le (g p : List Bool -> Bool) : forall l : List (List Bool), count g (filt p l) ≤ count g l
  | [] => Nat.le_refl 0
  | a :: l => by
    show count g (cond (p a) (a :: filt p l) (filt p l)) ≤ count g l + cond (g a) 1 0
    cases p a
    · exact Nat.le_trans (count_filt_le g p l) (Nat.le_add_right _ _)
    · show count g (filt p l) + cond (g a) 1 0 ≤ count g l + cond (g a) 1 0
      exact Nat.add_le_add_right (count_filt_le g p l) _

theorem count_pos (x : List Bool) : forall l : List (List Bool), InL x l -> 1 ≤ count (fun y => beqL y x) l
  | [], h => nomatch h
  | a :: l, h => by
    show 1 ≤ count _ l + cond (beqL a x) 1 0
    cases h with
    | inl e => rw [e, Found.Pnp2654.beqL_self]; exact Nat.le_add_left 1 _
    | inr h2 => exact Nat.le_trans (count_pos x l h2) (Nat.le_add_right _ _)

theorem cd_cnt (n s L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    count (fun _ => true) (CdW n s L f q) = Ec f (RW n s L) (q.1 ++ [q.2]) := by
  show count (fun _ => true) (CdW n s L f q) = (filt (rightAll f (q.1 ++ [q.2])) (RW n s L)).length
  show _ = (filt (rightAll f (q.1 ++ [q.2])) ((filt (fun w => goodB n s (toV L w)) (allBits L)).map (toV L))).length
  rw [filt_map, len_map', cnt_true]
  rfl

theorem cd_len (n s L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    forall z, InL z (CdW n s L f q) -> z.length = L := fun z h =>
  allBits_len L z (InL_filt _ z _ (InL_filt _ z _ h))

theorem cd_flat (n s L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    Found.Owf35.Flat (CdW n s L f q) := fun x h => by
  have hb : InL x (allBits L) := InL_filt _ x _ (InL_filt _ x _ h)
  have h1 := Found.Owf2.count_one L x (allBits_len L x hb)
  have le1 : count (fun y => beqL y x) (CdW n s L f q) ≤ 1 := by
    rw [<- h1]
    exact Nat.le_trans (count_filt_le _ _ _) (count_filt_le _ _ _)
  exact Nat.le_antisymm le1 (count_pos x _ h)

theorem rw_good (n s L : Nat) (V : Prod (List NG) Nat) (h : List.Mem V (RW n s L)) : GoodR (n + 1) s V := by
  obtain ⟨w, hw, e⟩ := Found.Pnp2643.mem_map_inv (toV L) V _ h
  rw [<- e]
  exact goodB_ok n s (toV L w) (mem_filt_inv _ w _ hw).1

end Found.Pnp2665

#print axioms Found.Pnp2665.and_l
#print axioms Found.Pnp2665.and_r
#print axioms Found.Pnp2665.wfcB_ok
#print axioms Found.Pnp2665.goodB_ok
#print axioms Found.Pnp2665.len_map'
#print axioms Found.Pnp2665.filt_map
#print axioms Found.Pnp2665.cnt_true
#print axioms Found.Pnp2665.InL_filt
#print axioms Found.Pnp2665.mem_filt_inv
#print axioms Found.Pnp2665.count_filt_le
#print axioms Found.Pnp2665.count_pos
#print axioms Found.Pnp2665.cd_cnt
#print axioms Found.Pnp2665.cd_len
#print axioms Found.Pnp2665.cd_flat
#print axioms Found.Pnp2665.rw_good
