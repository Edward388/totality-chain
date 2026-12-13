/-
  T330 piece 1180. found/Pnp1180 -- the new setup stage of the diagonal simulator (route (a)-2,
  PNP_MAP note 91 progress 13, step (s5): on strings whose string 0 is encP P (unA T rest) with P in
  the normal form rdx w K 1 1 1 :: rdx a c 2 2 2 :: P', the scan of Pnp1174 (position 52, field
  counter 53, instruction counter 54, scratch 55) walks the whole code and stops on its final 0, an
  INC block steps over it, a field read puts the budget T from the start of the rest onto 56, a
  split loop moves it onto both 19 and 34, and the header block of Pnp1115 reads w, K, a, c as
  before. Afterwards 2 = w, 40 = K, 19 = 34 = T, 53 = sumF P, 54 = |P| in unary, the registers the
  universal check needs empty are still empty, and the steps are at most
  costP P + |P| + 1 + 9 + (12 T + 10) + (4 T + 1) + the header cost).

  SetupAt2, pot3, setup_run2.
    * SetupAt2; pot3, setup_run2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1174
import found.Pnp1118
import found.Pnp876
import found.Pnp1167
import found.Owf72

namespace Found.Pnp1180

open Found.Pnp774 (IIns binV)
open Found.Pnp760 (unA)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp804 (IIncChain)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp822 (encP)
open Found.Pnp841 (FieldAt field_run)
open Found.Pnp843 (costF)
open Found.Pnp846 (ISkipAt)
open Found.Pnp847 (codeL costP)
open Found.Pnp849 (Fresh)
open Found.Pnp850 (SplAt spl_run)
open Found.Pnp778 (emp)
open Found.Pnp987 (memN NilR)
open Found.Pnp1115 (HdrAt hdr_run)
open Found.Pnp1118 (cs1 cs2 nil_out nil_fresh fresh_B dist_B all5)
open Found.Pnp1174 (ScanAt scan_run sumF)

structure SetupAt2 (q : List IIns) (o E Bad X A B Pp Pq Pj Pr : Nat) : Prop where
  sc : ScanAt q o 0 52 53 55 54 E Bad X A B Pp Pq Pj Pr
  inc : IIncChain q E 52 55 1
  fl : FieldAt q (E + 7) 0 52 56 55
  sp : SplAt q (E + 24) 56 19 34 (E + 28)
  hd : HdrAt q (E + 28) 0 41 42 cs1 cs2

theorem pot3 (N1 N2 N3 C T o1 o2 o3 : Nat) (b1 : N1 + o1 <= C + 0) (b2 : N2 + o2 <= 9 * 1 + o1)
    (b3 : N3 + o3 <= 12 * T + 10 + o2) : N1 + N2 + N3 <= C + 9 + (12 * T + 10) := by
  have s := Nat.add_le_add (Nat.add_le_add b1 b2) b3
  have e1 : N1 + o1 + (N2 + o2) + (N3 + o3) = (N1 + N2 + N3 + o3) + (o1 + o2) := by lib_nat
  have e2 : C + 0 + (9 * 1 + o1) + (12 * T + 10 + o2) = (C + 9 + (12 * T + 10)) + (o1 + o2) := by lib_nat
  rw [e1, e2] at s
  exact Nat.le_trans (Nat.le_add_right _ _) (Found.Pnp834.le_cancel_r _ _ _ s)

theorem fresh_hi (cs : Nat -> Nat) (hc : forall m, cs m < 51) (r : Nat) (hr : 51 <= r) : Fresh cs r 5 :=
  fun m _ => Found.Owf72.beq_gt r (cs m) (Nat.lt_of_lt_of_le (hc m) hr)

theorem cs1_lt : forall m, cs1 m < 51
  | 0 => Nat.le_of_ble_eq_true rfl
  | 1 => Nat.le_of_ble_eq_true rfl
  | 2 => Nat.le_of_ble_eq_true rfl
  | 3 => Nat.le_of_ble_eq_true rfl
  | 4 => Nat.le_of_ble_eq_true rfl
  | _ + 5 => Nat.le_of_ble_eq_true rfl

theorem cs2_lt : forall m, cs2 m < 51
  | 0 => Nat.le_of_ble_eq_true rfl
  | 1 => Nat.le_of_ble_eq_true rfl
  | 2 => Nat.le_of_ble_eq_true rfl
  | 3 => Nat.le_of_ble_eq_true rfl
  | 4 => Nat.le_of_ble_eq_true rfl
  | _ + 5 => Nat.le_of_ble_eq_true rfl

/-- The setup stage: scan, budget, header. -/
theorem setup_run2 (xs : List (List Bool)) (q : List IIns) (o E Bad X A B Pp Pq Pj Pr : Nat)
    (h : SetupAt2 q o E Bad X A B Pp Pq Pj Pr)
    (w K a c : Nat) (P' : List IIns) (T : Nat) (rest : List Bool)
    (hk : nthS xs 0 = some (encP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P') (unA T rest))) :
    Exists fun N => Exists fun y =>
      N <= costP (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P') + (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P').length + 1 + 9 +
        (12 * T + 10) + (4 * T + 1) + (27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2]) /\
      IRuns xs q N o emp (E + 28 + 21 + 85 + 21 + 85) y /\
      y 2 = trs w /\ y 40 = trs K /\ y 19 = trs T /\ y 34 = trs T /\
      y 53 = trs (sumF (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P')) /\
      y 54 = trs (.rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P').length /\
      (forall r, NilR r = true -> y r = []) /\ y 9 = [] /\ y 30 = [] /\ y 31 = [] /\ y 32 = [] /\ y 33 = [] /\
      y 35 = [] /\ (forall r, 57 <= r -> y r = []) := by
  let P := (IIns.rdx w K 1 1 1 :: IIns.rdx a c 2 2 2 :: P')
  obtain ⟨N1, y1, b1, R1, i1, t1, c1, n1, k1⟩ := scan_run xs q o 0 52 53 55 54 E Bad X A B Pp Pq Pj Pr h.sc
    rfl rfl rfl rfl rfl rfl (unA T rest) P [] emp hk rfl rfl
  obtain ⟨N2, y2, b2, R2, i2, t2, k2⟩ := iinc_chainA xs q 52 55 rfl 1 E (y1 52) y1 h.inc rfl t1
  obtain ⟨cc, hcc, hcl⟩ := Found.Pnp876.encP_app [] (unA T rest) P
  have hk3 : nthS xs 0 = some ((cc ++ [false]) ++ unA T rest) := by
    rw [Found.Owf140.app_assoc']
    show nthS xs 0 = some (cc ++ encP [] (unA T rest))
    rw [<- hcc, Found.Pnp1167.app_nilI]
    exact hk
  have hx3 : binV (y2 52) = (cc ++ [false]).length := by
    rw [i2, i1, Found.Pnp763.len_app', hcl]
    show 0 + codeL P + 1 = codeL P + 1
    rw [Nat.zero_add]
  obtain ⟨N3, y3, b3, R3, i3, c3, t3, k3⟩ := field_run xs q (E + 7) 0 52 56 55 h.fl rfl rfl rfl (cc ++ [false]) rest T hk3
    y2 hx3 t2
  have y3_56 : y3 56 = trs T := by
    rw [c3, k2 56 rfl rfl, k1 56 rfl rfl rfl rfl]
    exact Found.Pnp785.app_nil' _
  obtain ⟨y4, R4, a4, b4, c4, k4⟩ := spl_run xs q (E + 24) 56 19 34 (E + 28) h.sp rfl rfl rfl T y3 y3_56
  -- every register outside the touched ones is still empty before the header block
  have k14 : forall r, Nat.beq r 52 = false -> Nat.beq r 53 = false -> Nat.beq r 55 = false -> Nat.beq r 54 = false ->
      Nat.beq r 56 = false -> Nat.beq r 19 = false -> Nat.beq r 34 = false -> y4 r = [] :=
    fun r e52 e53 e55 e54 e56 e19 e34 =>
      (k4 r e56 e19 e34).trans ((k3 r e52 e56 e55).trans ((k2 r e52 e55).trans (k1 r e52 e53 e55 e54)))
  obtain ⟨Nh, y, bh, Rh, h2, h40, _, _, _, kh⟩ := hdr_run xs q (E + 28) 0 41 42 cs1 cs2 h.hd rfl
    (fresh_B cs1 41 rfl) (fresh_B cs1 42 rfl) (fresh_B cs2 41 rfl) (fresh_B cs2 42 rfl) (dist_B cs1 rfl) (dist_B cs2 rfl)
    (all5 _ (fresh_B cs1 46 rfl) (fresh_B cs1 47 rfl) (fresh_B cs1 48 rfl) (fresh_B cs1 49 rfl) (fresh_B cs1 50 rfl))
    w K a c P' (unA T rest) hk y4 (k14 41 rfl rfl rfl rfl rfl rfl rfl) (k14 42 rfl rfl rfl rfl rfl rfl rfl)
    (all5 _ (k14 2 rfl rfl rfl rfl rfl rfl rfl) (k14 40 rfl rfl rfl rfl rfl rfl rfl) (k14 43 rfl rfl rfl rfl rfl rfl rfl)
      (k14 44 rfl rfl rfl rfl rfl rfl rfl) (k14 45 rfl rfl rfl rfl rfl rfl rfl))
    (all5 _ (k14 46 rfl rfl rfl rfl rfl rfl rfl) (k14 47 rfl rfl rfl rfl rfl rfl rfl) (k14 48 rfl rfl rfl rfl rfl rfl rfl)
      (k14 49 rfl rfl rfl rfl rfl rfl rfl) (k14 50 rfl rfl rfl rfl rfl rfl rfl))
  have kk : forall r, Nat.beq r 41 = false -> Nat.beq r 42 = false -> Fresh cs1 r 5 -> Fresh cs2 r 5 ->
      Nat.beq r 52 = false -> Nat.beq r 53 = false -> Nat.beq r 55 = false -> Nat.beq r 54 = false ->
      Nat.beq r 56 = false -> Nat.beq r 19 = false -> Nat.beq r 34 = false -> y r = [] :=
    fun r e41 e42 f1 f2 e52 e53 e55 e54 e56 e19 e34 => (kh r e41 e42 f1 f2).trans (k14 r e52 e53 e55 e54 e56 e19 e34)
  have kq : forall r, Nat.beq r 41 = false -> Nat.beq r 42 = false -> Fresh cs1 r 5 -> Fresh cs2 r 5 -> y r = y4 r :=
    fun r e41 e42 f1 f2 => kh r e41 e42 f1 f2
  refine ⟨N1 + N2 + N3 + (4 * T + 1) + Nh, y, ?_, ?_, h2, h40, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have p := pot3 N1 N2 N3 (costP P + P.length + 1) T _ _ _ b1 b2 b3
    exact Nat.add_le_add (Nat.add_le_add_right p _) bh
  · exact iruns_seq xs q _ Nh o (E + 28) _ emp y4 y
      (iruns_seq xs q _ (4 * T + 1) o (E + 24) (E + 28) emp y3 y4
        (iruns_seq xs q _ N3 o (E + 7) (E + 24) emp y2 y3
          (iruns_seq xs q N1 N2 o E (E + 7 * 1) emp y1 y2 R1 R2) R3) R4) Rh
  · rw [kq 19 rfl rfl (fresh_B cs1 19 rfl) (fresh_B cs2 19 rfl), b4, k3 19 rfl rfl rfl, k2 19 rfl rfl,
      k1 19 rfl rfl rfl rfl]
    exact Found.Pnp785.app_nil' _
  · rw [kq 34 rfl rfl (fresh_B cs1 34 rfl) (fresh_B cs2 34 rfl), c4, k3 34 rfl rfl rfl, k2 34 rfl rfl,
      k1 34 rfl rfl rfl rfl]
    exact Found.Pnp785.app_nil' _
  · rw [kq 53 rfl rfl (fresh_B cs1 53 rfl) (fresh_B cs2 53 rfl), k4 53 rfl rfl rfl, k3 53 rfl rfl rfl, k2 53 rfl rfl, c1]
    exact Found.Pnp785.app_nil' _
  · rw [kq 54 rfl rfl (fresh_B cs1 54 rfl) (fresh_B cs2 54 rfl), k4 54 rfl rfl rfl, k3 54 rfl rfl rfl, k2 54 rfl rfl, n1]
    exact Found.Pnp785.app_nil' _
  · intro r hr
    exact kk r (nil_out r 41 hr rfl) (nil_out r 42 hr rfl) (nil_fresh cs1 rfl r hr) (nil_fresh cs2 rfl r hr)
      (nil_out r 52 hr rfl) (nil_out r 53 hr rfl) (nil_out r 55 hr rfl) (nil_out r 54 hr rfl) (nil_out r 56 hr rfl)
      (nil_out r 19 hr rfl) (nil_out r 34 hr rfl)
  · exact kk 9 rfl rfl (fresh_B cs1 9 rfl) (fresh_B cs2 9 rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact kk 30 rfl rfl (fresh_B cs1 30 rfl) (fresh_B cs2 30 rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact kk 31 rfl rfl (fresh_B cs1 31 rfl) (fresh_B cs2 31 rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact kk 32 rfl rfl (fresh_B cs1 32 rfl) (fresh_B cs2 32 rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact kk 33 rfl rfl (fresh_B cs1 33 rfl) (fresh_B cs2 33 rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact kk 35 rfl rfl (fresh_B cs1 35 rfl) (fresh_B cs2 35 rfl) rfl rfl rfl rfl rfl rfl rfl
  · intro r hr
    have g : forall c, c < 57 -> Nat.beq r c = false := fun c hc => Found.Owf72.beq_gt r c (Nat.lt_of_lt_of_le hc hr)
    have l57 : forall c, Nat.ble (c + 1) 57 = true -> c < 57 := fun c e => Nat.le_of_ble_eq_true e
    exact kk r (g 41 (l57 _ rfl)) (g 42 (l57 _ rfl)) (fresh_hi cs1 cs1_lt r (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hr))
      (fresh_hi cs2 cs2_lt r (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hr)) (g 52 (l57 _ rfl)) (g 53 (l57 _ rfl))
      (g 55 (l57 _ rfl)) (g 54 (l57 _ rfl)) (g 56 (l57 _ rfl)) (g 19 (l57 _ rfl)) (g 34 (l57 _ rfl))

end Found.Pnp1180

#print axioms Found.Pnp1180.pot3
#print axioms Found.Pnp1180.fresh_hi
#print axioms Found.Pnp1180.cs1_lt
#print axioms Found.Pnp1180.cs2_lt
#print axioms Found.Pnp1180.setup_run2
