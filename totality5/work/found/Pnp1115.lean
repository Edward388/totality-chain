/-
  T330 piece 1115. found/Pnp1115 -- the header of the diagonal simulator (route (a)-2, PNP_MAP note
  89 (S1), placed in the normal form: the simulated program starts with two instructions that only
  move on, rdx w K 1 1 1 and rdx a c 2 2 2, so its code string x begins with
  true true true, the five fields w K 1 1 1, true true true, the five fields a c 2 2 2; the header
  block skips three bits with three increments of the position register, reads five fields with
  Pnp849, skips three more bits and reads five more fields, so after it the registers cs1 0, cs1 1,
  cs2 0, cs2 1 hold w, K, a, c in unary).

  HdrAt: the four parts. hdr_str: the code string of the normal form. unA_app, unAs_app, sum4:
  list and step facts. hdr_run.
    * HdrAt, hdr_str; unA_app, unAs_app, sum4, hdr_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1114
import found.Pnp1113

namespace Found.Pnp1115

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp804 (IIncChain)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp822 (encP)
open Found.Pnp843 (unAs lenF costF)
open Found.Pnp849 (FieldsR Fresh fieldsR_run nthN)

structure HdrAt (q : List IIns) (o k i t : Nat) (cs1 cs2 : Nat -> Nat) : Prop where
  i0 : IIncChain q o i t 3
  f1 : FieldsR q (o + 21) k i t cs1 5
  i1 : IIncChain q (o + 21 + 85) i t 3
  f2 : FieldsR q (o + 21 + 85 + 21) k i t cs2 5

/-- The code string of a normal-form program with header w K a c. -/
theorem hdr_str (w K a c : Nat) (P : List IIns) (s : List Bool) :
    encP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) s =
      [true, true, true] ++ unAs [w, K, 1, 1, 1] ([true, true, true] ++ unAs [a, c, 2, 2, 2] (encP P s)) := rfl

theorem unA_app : forall (n : Nat) (u v : List Bool), Found.Pnp760.unA n (u ++ v) = Found.Pnp760.unA n u ++ v
  | 0, _, _ => rfl
  | n + 1, u, v => by
    show true :: Found.Pnp760.unA n (u ++ v) = true :: (Found.Pnp760.unA n u ++ v)
    rw [unA_app n u v]

theorem unAs_app : forall (l : List Nat) (u v : List Bool), unAs l (u ++ v) = unAs l u ++ v
  | [], _, _ => rfl
  | n :: l, u, v => by
    show Found.Pnp760.unA n (unAs l (u ++ v)) = Found.Pnp760.unA n (unAs l u) ++ v
    rw [unAs_app l u v, unA_app]

theorem sum4 (N1 N2 N3 N4 o1 o2 o3 o4 A B C D : Nat) (h1 : N1 + o1 <= A) (h2 : N2 + o2 <= B + o1)
    (h3 : N3 + o3 <= C + o2) (h4 : N4 + o4 <= D + o3) : N1 + N2 + N3 + N4 <= A + B + C + D := by
  have S := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
  have e1 : N1 + o1 + (N2 + o2) + (N3 + o3) + (N4 + o4) = (N1 + N2 + N3 + N4 + o4) + (o1 + o2 + o3) := by lib_nat
  have e2 : A + (B + o1) + (C + o2) + (D + o3) = (A + B + C + D) + (o1 + o2 + o3) := by lib_nat
  rw [e1, e2] at S
  exact Nat.le_trans (Nat.le_add_right _ o4) (Found.Owf117.cancel_r _ _ _ S)

theorem hdr_run (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs1 cs2 : Nat -> Nat)
    (h : HdrAt q o k i t cs1 cs2) (hit : Nat.beq i t = false)
    (fi1 : Fresh cs1 i 5) (ft1 : Fresh cs1 t 5) (fi2 : Fresh cs2 i 5) (ft2 : Fresh cs2 t 5)
    (hd1 : forall m m', m < 5 -> m' < 5 -> m' < m -> Nat.beq (cs1 m) (cs1 m') = false)
    (hd2 : forall m m', m < 5 -> m' < 5 -> m' < m -> Nat.beq (cs2 m) (cs2 m') = false)
    (h12 : forall m, m < 5 -> Fresh cs1 (cs2 m) 5)
    (w K a c : Nat) (P : List IIns) (s : List Bool)
    (hk : nthS xs k = some (encP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P) s))
    (x : Nat -> List Bool) (hx : x i = []) (ht : x t = []) (hz1 : forall m, m < 5 -> x (cs1 m) = [])
    (hz2 : forall m, m < 5 -> x (cs2 m) = []) :
    Exists fun N => Exists fun y => N <= 27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2] /\
      IRuns xs q N o x (o + 21 + 85 + 21 + 85) y /\
      y (cs1 0) = trs w /\ y (cs1 1) = trs K /\ y (cs2 0) = trs a /\ y (cs2 1) = trs c /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs1 r 5 -> Fresh cs2 r 5 -> y r = x r := by
  rw [hdr_str] at hk
  obtain ⟨N1, y1, b1, R1, v1, t1, k1⟩ := iinc_chainA xs q i t hit 3 o [] x h.i0 hx ht
  have hk1 : nthS xs k = some ([true, true, true] ++ unAs [w, K, 1, 1, 1]
      ([true, true, true] ++ unAs [a, c, 2, 2, 2] (encP P s))) := hk
  have z1 : forall m, m < 5 -> y1 (cs1 m) = [] := fun m hm => by
    rw [k1 (cs1 m) (Found.Pnp831.beq_symm _ _ (fi1 m hm)) (Found.Pnp831.beq_symm _ _ (ft1 m hm))]
    exact hz1 m hm
  obtain ⟨N2, y2, b2, R2, v2, t2, c2, k2⟩ := fieldsR_run xs q k i t hit _ [w, K, 1, 1, 1] cs1 (o + 21) _ y1
    h.f1 fi1 ft1 hd1 hk1 (by rw [v1]; rfl) t1
  obtain ⟨N3, y3, b3, R3, v3, t3, k3⟩ := iinc_chainA xs q i t hit 3 (o + 21 + 85) (y2 i) y2 h.i1 rfl t2
  have hk3 : nthS xs k = some ((([true, true, true] ++ unAs [w, K, 1, 1, 1] []) ++ [true, true, true]) ++
      unAs [a, c, 2, 2, 2] (encP P s)) := by
    rw [hk1, Found.Owf140.app_assoc', Found.Owf140.app_assoc']
    have e : unAs [w, K, 1, 1, 1] ([true, true, true] ++ unAs [a, c, 2, 2, 2] (encP P s)) =
        unAs [w, K, 1, 1, 1] [] ++ ([true, true, true] ++ unAs [a, c, 2, 2, 2] (encP P s)) :=
      unAs_app [w, K, 1, 1, 1] [] _
    rw [e]
  have z2 : forall m, m < 5 -> y3 (cs2 m) = [] := fun m hm => by
    rw [k3 (cs2 m) (Found.Pnp831.beq_symm _ _ (fi2 m hm)) (Found.Pnp831.beq_symm _ _ (ft2 m hm)),
      k2 (cs2 m) (Found.Pnp831.beq_symm _ _ (fi2 m hm)) (Found.Pnp831.beq_symm _ _ (ft2 m hm)) (h12 m hm),
      k1 (cs2 m) (Found.Pnp831.beq_symm _ _ (fi2 m hm)) (Found.Pnp831.beq_symm _ _ (ft2 m hm))]
    exact hz2 m hm
  obtain ⟨N4, y4, b4, R4, _, t4, c4, k4⟩ := fieldsR_run xs q k i t hit _ [a, c, 2, 2, 2] cs2 (o + 21 + 85 + 21) _ y3
    h.f2 fi2 ft2 hd2 hk3 (by
      rw [v3, v2, Found.Pnp763.len_app', Found.Pnp763.len_app', Found.Pnp847.len_unAs]
      rfl) t3
  refine ⟨N1 + N2 + N3 + N4, y4, ?_, iruns_seq xs q _ N4 o _ _ x y3 y4
      (iruns_seq xs q _ N3 o _ _ x y2 y3 (iruns_seq xs q N1 N2 o _ _ x y1 y2 R1 R2) R3) R4, ?_, ?_, ?_, ?_, t4, ?_⟩
  · exact sum4 N1 N2 N3 N4 (6 * ones (y1 i)) (6 * ones (y2 i)) (6 * ones (y3 i)) (6 * ones (y4 i)) _ _ _ _ b1 b2 b3 b4
  · rw [k4 (cs1 0) (Found.Pnp831.beq_symm _ _ (fi1 0 (Nat.le_of_ble_eq_true rfl)))
      (Found.Pnp831.beq_symm _ _ (ft1 0 (Nat.le_of_ble_eq_true rfl)))
      (fun m hm => Found.Pnp831.beq_symm _ _ (h12 m hm 0 (Nat.le_of_ble_eq_true rfl))),
      k3 (cs1 0) (Found.Pnp831.beq_symm _ _ (fi1 0 (Nat.le_of_ble_eq_true rfl)))
      (Found.Pnp831.beq_symm _ _ (ft1 0 (Nat.le_of_ble_eq_true rfl))), c2 0 (Nat.le_of_ble_eq_true rfl),
      z1 0 (Nat.le_of_ble_eq_true rfl), Found.Pnp785.app_nil']
    rfl
  · rw [k4 (cs1 1) (Found.Pnp831.beq_symm _ _ (fi1 1 (Nat.le_of_ble_eq_true rfl)))
      (Found.Pnp831.beq_symm _ _ (ft1 1 (Nat.le_of_ble_eq_true rfl)))
      (fun m hm => Found.Pnp831.beq_symm _ _ (h12 m hm 1 (Nat.le_of_ble_eq_true rfl))),
      k3 (cs1 1) (Found.Pnp831.beq_symm _ _ (fi1 1 (Nat.le_of_ble_eq_true rfl)))
      (Found.Pnp831.beq_symm _ _ (ft1 1 (Nat.le_of_ble_eq_true rfl))), c2 1 (Nat.le_of_ble_eq_true rfl),
      z1 1 (Nat.le_of_ble_eq_true rfl), Found.Pnp785.app_nil']
    rfl
  · rw [c4 0 (Nat.le_of_ble_eq_true rfl), z2 0 (Nat.le_of_ble_eq_true rfl), Found.Pnp785.app_nil']
    rfl
  · rw [c4 1 (Nat.le_of_ble_eq_true rfl), z2 1 (Nat.le_of_ble_eq_true rfl), Found.Pnp785.app_nil']
    rfl
  · intro r ri rt f1 f2
    rw [k4 r ri rt f2, k3 r ri rt, k2 r ri rt f1, k1 r ri rt]

end Found.Pnp1115

#print axioms Found.Pnp1115.hdr_str
#print axioms Found.Pnp1115.unA_app
#print axioms Found.Pnp1115.unAs_app
#print axioms Found.Pnp1115.sum4
#print axioms Found.Pnp1115.hdr_run
