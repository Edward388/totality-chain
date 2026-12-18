/-
  T330 piece 1721. found/Pnp1721 -- the fields of one honest item (route (a)-2, PNP_MAP note 91 progress
  370, completeness step H6v-1): an honest item is the field list itF a b recs (roL T f g): the block
  number a, the start pc b, the 8 T record fields recs and the 2 T readout fields f 0, g 0, ..., f (T-1),
  g (T-1) (roL). Placed in the honest string after pre at Q0 (hon_item, Pnp1682), the item at
  Q = Q0 + |pre| W reads back as (it_reads): block number field a, pc field b, record field j of record
  i is field 8 i + j of recs (the hypothesis HF of hon_item_true), and the readout fields of register r
  are f r and g r (the hypothesis HFo).

  roL, itF, len_roL, nth_roL, itF_nth, it_reads.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1682
import found.Pnp1675

namespace Found.Pnp1721

set_option autoImplicit false

open Found.Pnp774 (strAt binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1653 (putFs nthL AllW)
open Found.Pnp1654 (putAll)
open Found.Pnp1679 (Lay allC MemN)
open Found.Pnp1681 (GapFrom)

/-- The readout fields f 0, g 0, ..., f (n-1), g (n-1). -/
def roL (f g : Nat -> List Bool) : Nat -> List (List Bool)
  | 0 => []
  | n + 1 => roL f g n ++ [f n, g n]

/-- The fields of one item. -/
def itF (a b : List Bool) (recs ro : List (List Bool)) : List (List Bool) := a :: b :: (recs ++ ro)

theorem len_roL (f g : Nat -> List Bool) : forall n, (roL f g n).length = 2 * n
  | 0 => rfl
  | n + 1 => by
    show (roL f g n ++ [f n, g n]).length = 2 * (n + 1)
    rw [Found.Pnp1674.len_appL, len_roL f g n]; rfl

theorem nth_roL (f g : Nat -> List Bool) : forall (n r : Nat), r < n ->
    nthL (roL f g n) (2 * r + 0) = f r /\ nthL (roL f g n) (2 * r + 1) = g r
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, r, h => by
    show nthL (roL f g n ++ [f n, g n]) (2 * r + 0) = f r /\ nthL (roL f g n ++ [f n, g n]) (2 * r + 1) = g r
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e =>
      rw [e]
      have l := len_roL f g n
      refine ⟨?_, ?_⟩
      · rw [<- l]; exact Found.Pnp1674.nthL_app_r _ _ 0
      · rw [<- l]; exact Found.Pnp1674.nthL_app_r _ _ 1
    | inr lt =>
      have q := nth_roL f g n r lt
      have l := len_roL f g n
      have b1 : 2 * r + 1 < (roL f g n).length := by
        rw [l]
        have e : 2 * r + 1 + 1 = 2 * (r + 1) := by rw [Nat.mul_succ]
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq e)) (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt lt))
      have b0 : 2 * r + 0 < (roL f g n).length := Nat.lt_trans (Nat.lt_succ_self _) b1
      rw [Found.Pnp1674.nthL_app_l _ _ _ b0, Found.Pnp1674.nthL_app_l _ _ _ b1]
      exact q

theorem itF_nth (a b : List Bool) (recs ro : List (List Bool)) (t : Nat) :
    nthL (itF a b recs ro) (2 + t) = nthL (recs ++ ro) t := by
  have e := Found.Pnp1674.nthL_app_r [a, b] (recs ++ ro) t
  exact e

theorem it_reads (xs : List (List Bool)) (k n W M Q0 : Nat) (g : Nat -> Bool) (Sl : Lay) (Vs : List Nat)
    (pre rest recs : List (List Bool)) (a b : List Bool) (f gg : Nat -> List Bool) (T : Nat)
    (hs : forall p, p < n -> strAt xs k p =
      some (putAll (allC M Sl Vs) (putFs Q0 W (pre ++ (itF a b recs (roL f gg T) ++ rest)) g) p))
    (hg : forall w, MemN w Vs -> GapFrom M w 0 Sl) (hq : forall w, MemN w Vs -> M * (w + 1) <= Q0)
    (hw : AllW W (pre ++ (itF a b recs (roL f gg T) ++ rest))) (hl : recs.length = 8 * T)
    (hn : Q0 + (pre.length + (2 + (8 * T + 2 * T))) * W <= n) :
    fN xs k (Q0 + pre.length * W) W 0 = a /\ fN xs k (Q0 + pre.length * W + 1 * W) W 0 = b /\
    (forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + pre.length * W) W + 8 * W * i) W j = nthL recs (8 * i + j)) /\
    (forall r, r < T -> rdL xs k (Q0 + pre.length * W + (2 + 8 * T + 2 * r + 0) * W) W [] = f r /\
      rdL xs k (Q0 + pre.length * W + (2 + 8 * T + 2 * r + 1) * W) W [] = gg r) := by
  have len : (itF a b recs (roL f gg T)).length = 2 + (8 * T + 2 * T) := by
    show (recs ++ roL f gg T).length + 1 + 1 = _
    rw [Found.Pnp1674.len_appL, hl, len_roL]
    generalize 8 * T = A; generalize 2 * T = B
    lib_nat
  have rd := fun (m : Nat) (hm : m < 2 + (8 * T + 2 * T)) =>
    Found.Pnp1682.hon_item xs k n W M Q0 g Sl Vs pre (itF a b recs (roL f gg T)) rest m hs hg hq hw
      (by rw [len]; exact hm)
      (by
        have q : Q0 + (pre.length + m) * W + W = Q0 + (pre.length + m + 1) * W := by
          generalize pre.length = P; generalize Q0 = A; lib_nat
        rw [q]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right W
          (Nat.add_le_add_left (Nat.succ_le_of_lt hm) pre.length |> fun h => Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _)) h)) Q0) hn)
  have T8 : forall i j, i < T -> j < 8 -> 8 * i + j < 8 * T := fun i j hi hj =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (8 * i)) (by
      have e : 8 * i + 8 = 8 * (i + 1) := (Nat.mul_succ 8 i).symm
      rw [e]; exact Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rd 0 (Nat.zero_lt_succ _ |> fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · have q := rd 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right 2 _))
    show rdL xs k (Q0 + pre.length * W + 1 * W + 0 * W) W [] = b
    rw [Nat.zero_mul, Nat.add_zero]; exact q
  · intro i hi j hj
    have m8 := T8 i j hi hj
    have q := rd (2 + (8 * i + j)) (Nat.add_lt_add_left (Nat.lt_of_lt_of_le m8 (Nat.le_add_right _ _)) 2)
    rw [itF_nth, Found.Pnp1674.nthL_app_l _ _ _ (by rw [hl]; exact m8)] at q
    show rdL xs k (Q0 + pre.length * W + 1 * W + 1 * W + 8 * W * i + j * W) W [] = _
    have e : Q0 + pre.length * W + 1 * W + 1 * W + 8 * W * i + j * W = Q0 + pre.length * W + (2 + (8 * i + j)) * W := by
      generalize Q0 + pre.length * W = A; lib_nat
    rw [e]; exact q
  · intro r hr
    obtain ⟨n0, n1⟩ := nth_roL f gg T r hr
    have b1 : 2 * r + 1 < 2 * T := by
      have e : 2 * r + 1 + 1 = 2 * (r + 1) := by rw [Nat.mul_succ]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq e)) (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr))
    have b0 : 2 * r + 0 < 2 * T := Nat.lt_trans (Nat.lt_succ_self _) b1
    have pos := fun (e' : Nat) (he : 2 * r + e' < 2 * T) =>
      (show rdL xs k (Q0 + pre.length * W + (2 + 8 * T + (2 * r + e')) * W) W [] = nthL (roL f gg T) (2 * r + e') by
        have q := rd (2 + (8 * T + (2 * r + e'))) (Nat.add_lt_add_left (Nat.add_lt_add_left he _) 2)
        have idx : nthL (itF a b recs (roL f gg T)) (2 + (8 * T + (2 * r + e'))) = nthL (roL f gg T) (2 * r + e') := by
          rw [itF_nth, <- hl, Found.Pnp1674.nthL_app_r]
        have e : (2 + (8 * T + (2 * r + e'))) = 2 + 8 * T + (2 * r + e') := (Nat.add_assoc _ _ _).symm
        have q2 := q.trans idx
        rw [e] at q2
        exact q2)
    refine ⟨?_, ?_⟩
    · rw [<- n0]; exact pos 0 b0
    · rw [<- n1]; exact pos 1 b1

end Found.Pnp1721

#print axioms Found.Pnp1721.len_roL
#print axioms Found.Pnp1721.nth_roL
#print axioms Found.Pnp1721.itF_nth
#print axioms Found.Pnp1721.it_reads
