/-
  T330 piece 2644. found/Pnp2644 -- H67 path (i), piece K6d-2: the threshold test with fixed seeds.
  A seed-target string z = s ++ y (s of length m n, y of length m) hits a list S when some x in S has rT m x s = y.
  For a family of lists S_x of distinct n-bit strings (K_x = |S_x|), c >= 1 and a word length k = 2h - 1 with
  |pts| 2^k < (2^c)^h, there are k fixed strings z (Adleman: Pnp2592.good_word) whose majority vote decides, for
  every x in pts, both promise sides of the threshold 2^m (thr_word):
    2^m 2^c <= K_x  gives  majority hit,     K_x 2^c <= 2^m  gives  majority miss.
  The error per input is at most 2^(-c) by Pnp2642 (hit_bound, miss_bound). This is the derandomised hashing step of
  OPS 2018 Theorem 18 / Corollary 19 (original checked for the statements; proof here is our own count).
    * missZ, hitZ, drop_len, take_len, split_sy, cnt_g, wcnt_count, excl, pow2_two, miss_frac, hit_frac, wcnt_false,
      thr_word.
  CIC dependence: none.
-/
import found.Pnp2643
import found.Owf77
namespace Found.Pnp2644
set_option autoImplicit false
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL count_split)
open Found.Owf33 (N)
open Found.Pnp2591 (wcnt)

/-- The bucket of target y under seed s is empty (z = s ++ y). -/
def missZ (m n : Nat) (S : List (List Bool)) (z : List Bool) : Bool :=
  Nat.beq (N m S (List.take (m * n) z) (List.drop (m * n) z)) 0

def hitZ (m n : Nat) (S : List (List Bool)) (z : List Bool) : Bool := !(missZ m n S z)

theorem drop_len : forall r : List Bool, List.drop r.length r = []
  | [] => rfl
  | _ :: r => drop_len r

theorem take_len : forall r : List Bool, List.take r.length r = r
  | [] => rfl
  | a :: r => by show a :: List.take r.length r = a :: r; rw [take_len r]

theorem split_sy (m n : Nat) (r s : List Bool) (hr : r.length = m * n) :
    List.take (m * n) (r ++ s) = r /\ List.drop (m * n) (r ++ s) = s := by
  refine ⟨?_, ?_⟩
  · rw [Found.Owf77.take_app (m * n) r s (Nat.le_of_eq hr.symm), <- hr]
    exact take_len r
  · rw [Found.Owf77.drop_app (m * n) r s (Nat.le_of_eq hr.symm), <- hr, drop_len]; rfl

theorem cnt_g (m n : Nat) (S : List (List Bool)) (G : Nat -> Bool) :
    count (fun z => G (N m S (List.take (m * n) z) (List.drop (m * n) z))) (allBits (m * n + m)) =
      sumL (fun s => count (fun y => G (N m S s y)) (allBits m)) (allBits (m * n)) := by
  rw [count_split m (m * n)]
  apply Found.Owf18.sumL_congr_mem
  intro r hr
  apply Found.Owf3.count_ext_len
  intro s _
  have e := split_sy m n r s (allBits_len _ r hr)
  rw [e.1, e.2]

theorem wcnt_count (p : List Bool -> Bool) : forall l : List (List Bool), wcnt p l = count p l
  | [] => rfl
  | a :: l => by
    show cond (p a) 1 0 + wcnt p l = count p l + (match p a with | true => 1 | false => 0)
    rw [wcnt_count p l]
    cases p a <;> exact Nat.add_comm _ _

theorem excl (a K C : Nat) (hC : 2 ≤ C) (ha : 1 ≤ a) (h1 : a * C ≤ K) (h2 : K * C ≤ a) : False := by
  have t1 : a * 2 * 2 ≤ a * C * C := Nat.mul_le_mul (Nat.mul_le_mul_left a hC) hC
  have t2 : a * C * C ≤ K * C := Nat.mul_le_mul_right C h1
  have e : a * 2 * 2 = a + 1 + (a + a + (a - 1)) := by
    cases a with
    | zero => exact absurd ha (Nat.not_succ_le_zero 0)
    | succ a' => show (a' + 1) * 2 * 2 = a' + 1 + 1 + (a' + 1 + (a' + 1) + a'); lib_nat
  have t3 : a + 1 ≤ a := by
    have := Nat.le_trans t1 (Nat.le_trans t2 h2)
    rw [e] at this
    exact Nat.le_trans (Nat.le_add_right _ _) this
  exact Nat.not_succ_le_self a t3

theorem pow2_two (c : Nat) (hc : 1 ≤ c) : 2 ≤ pow2 c := by
  cases c with
  | zero => exact absurd hc (Nat.not_succ_le_zero 0)
  | succ c' =>
    show 2 ≤ pow2 c' + pow2 c'
    exact Nat.add_le_add (Found.Owf1.pow2_pos c') (Found.Owf1.pow2_pos c')

/-- **Misses are a 2^(-c) fraction when 2^m 2^c <= K.** -/
theorem miss_frac (m n c : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hD : sumL (fun x => count (fun x' => beqL x' x) S) S = count (fun _ => true) S)
    (hK : pow2 m * pow2 c ≤ count (fun _ => true) S) :
    pow2 c * count (missZ m n S) (allBits (m * n + m)) ≤ pow2 (m * n + m) := by
  have e1 : count (missZ m n S) (allBits (m * n + m)) =
      sumL (fun s => count (fun y => Nat.beq (N m S s y) 0) (allBits m)) (allBits (m * n)) :=
    cnt_g m n S (fun v => Nat.beq v 0)
  have mb := Found.Pnp2642.miss_bound m n S hS
  rw [hD, <- e1] at mb
  generalize count (missZ m n S) (allBits (m * n + m)) = M at mb
  generalize count (fun _ => true) S = K at mb hK
  have hK1 : 1 ≤ K := Nat.le_trans (Nat.mul_le_mul (Found.Owf1.pow2_pos m) (Found.Owf1.pow2_pos c)) hK
  have h1 : M * K ≤ pow2 m * pow2 m * pow2 (m * n) := by
    apply Found.Pnp101.cancel_r hK1
    have e : M * K * K = M * (K * K) := by lib_nat
    have e' : pow2 m * pow2 m * pow2 (m * n) * K = pow2 m * pow2 m * pow2 (m * n) * K := rfl
    rw [e]; exact mb
  have h2 : pow2 c * M * pow2 m ≤ pow2 m * pow2 (m * n) * pow2 m := by
    have e : pow2 c * M * pow2 m = M * (pow2 m * pow2 c) := by lib_nat
    have e2 : pow2 m * pow2 (m * n) * pow2 m = pow2 m * pow2 m * pow2 (m * n) := by lib_nat
    rw [e, e2]
    exact Nat.le_trans (Nat.mul_le_mul_left M hK) h1
  rw [Found.Owf5.pow2_add, Nat.mul_comm (pow2 (m * n))]
  exact Found.Pnp101.cancel_r (Found.Owf1.pow2_pos m) h2

/-- **Hits are a 2^(-c) fraction when K 2^c <= 2^m.** -/
theorem hit_frac (m n c : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hK : count (fun _ => true) S * pow2 c ≤ pow2 m) :
    pow2 c * count (hitZ m n S) (allBits (m * n + m)) ≤ pow2 (m * n + m) := by
  have e1 : count (hitZ m n S) (allBits (m * n + m)) =
      sumL (fun s => count (fun y => !(Nat.beq (N m S s y) 0)) (allBits m)) (allBits (m * n)) :=
    cnt_g m n S (fun v => !(Nat.beq v 0))
  have hb := Found.Pnp2642.hit_bound m n S hS
  rw [<- e1] at hb
  rw [Found.Owf5.pow2_add]
  have e : pow2 c * count (hitZ m n S) (allBits (m * n + m)) = count (hitZ m n S) (allBits (m * n + m)) * pow2 c :=
    Nat.mul_comm _ _
  rw [e]
  apply Nat.le_trans (Nat.mul_le_mul_right (pow2 c) hb)
  have e2 : pow2 (m * n) * count (fun _ => true) S * pow2 c = pow2 (m * n) * (count (fun _ => true) S * pow2 c) := by lib_nat
  rw [e2]
  exact Nat.mul_le_mul_left _ hK

theorem wcnt_false {A : Type} : forall l : List A, wcnt (fun _ => false) l = 0
  | [] => rfl
  | _ :: l => by show 0 + wcnt _ l = 0; rw [wcnt_false l]

/-- **The threshold test with k fixed seed-target strings, right on both promise sides for every input.** -/
theorem thr_word {P : Type} (Sx : P -> List (List Bool)) (m n c : Nat) (hc : 1 ≤ c)
    (hS : forall x z, InL z (Sx x) -> z.length = n)
    (hD : forall x, sumL (fun z => count (fun z' => beqL z' z) (Sx x)) (Sx x) = count (fun _ => true) (Sx x))
    (pts : List P) (k h : Nat) (hkh : k + 1 = h + h) (hN : pts.length * 2 ^ k < pow2 c ^ h) :
    Exists fun T : List (List Bool) => T.length = k /\ (forall z, List.Mem z T -> List.Mem z (allBits (m * n + m))) /\
      forall x, List.Mem x pts ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (Sx x) -> Nat.ble h (wcnt (hitZ m n (Sx x)) T) = true) /\
        (count (fun _ => true) (Sx x) * pow2 c ≤ pow2 m -> Nat.ble h (wcnt (hitZ m n (Sx x)) T) = false) := by
  let wr : List Bool -> P -> Bool := fun z x =>
    cond (Nat.ble (pow2 m * pow2 c) (count (fun _ => true) (Sx x))) (missZ m n (Sx x) z)
      (cond (Nat.ble (count (fun _ => true) (Sx x) * pow2 c) (pow2 m)) (hitZ m n (Sx x) z) false)
  have hr : 1 ≤ (allBits (m * n + m)).length := by
    rw [Found.Pnp9.length_allBits]; exact Found.Owf1.pow2_pos _
  have hD' : forall x, pow2 c * wcnt (fun z => wr z x) (allBits (m * n + m)) ≤ (allBits (m * n + m)).length := by
    intro x
    rw [Found.Pnp9.length_allBits]
    cases e1 : Nat.ble (pow2 m * pow2 c) (count (fun _ => true) (Sx x)) with
    | true =>
      rw [Found.Pnp2594.wcnt_congr (fun z => wr z x) (missZ m n (Sx x))
        (fun z => by show cond _ _ _ = _; rw [e1]; rfl), wcnt_count]
      exact miss_frac m n c (Sx x) (hS x) (hD x) (Nat.le_of_ble_eq_true e1)
    | false =>
      cases e2 : Nat.ble (count (fun _ => true) (Sx x) * pow2 c) (pow2 m) with
      | true =>
        rw [Found.Pnp2594.wcnt_congr (fun z => wr z x) (hitZ m n (Sx x))
          (fun z => by show cond _ _ _ = _; rw [e1]; show cond _ _ _ = _; rw [e2]; rfl), wcnt_count]
        exact hit_frac m n c (Sx x) (hS x) (Nat.le_of_ble_eq_true e2)
      | false =>
        rw [Found.Pnp2594.wcnt_congr (fun z => wr z x) (fun _ => false)
          (fun z => by show cond _ _ _ = _; rw [e1]; show cond _ _ _ = _; rw [e2]; rfl), wcnt_false, Nat.mul_zero]
        exact Nat.zero_le _
  obtain ⟨T, hl, hR, hw⟩ := Found.Pnp2592.good_word wr (allBits (m * n + m)) pts k h (pow2 c) hr hD' hN
  refine ⟨T, hl, hR, fun x hx => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
  · have e1 : Nat.ble (pow2 m * pow2 c) (count (fun _ => true) (Sx x)) = true := Nat.ble_eq_true_of_le h1
    apply Found.Pnp2594.vote_ok (fun z => hitZ m n (Sx x) z) true T k h hl hkh
    rw [Found.Pnp2594.wcnt_congr (fun z => xor (hitZ m n (Sx x) z) true) (fun z => wr z x)
      (fun z => by
        show xor (!(missZ m n (Sx x) z)) true = cond _ _ _
        rw [e1]; cases missZ m n (Sx x) z <;> rfl)]
    exact hw x hx
  · have e1 : Nat.ble (pow2 m * pow2 c) (count (fun _ => true) (Sx x)) = false := by
      cases e : Nat.ble (pow2 m * pow2 c) (count (fun _ => true) (Sx x)) with
      | false => rfl
      | true => exact False.elim (excl (pow2 m) _ (pow2 c) (pow2_two c hc) (Found.Owf1.pow2_pos m)
          (Nat.le_of_ble_eq_true e) h2)
    have e2 : Nat.ble (count (fun _ => true) (Sx x) * pow2 c) (pow2 m) = true := Nat.ble_eq_true_of_le h2
    apply Found.Pnp2594.vote_ok (fun z => hitZ m n (Sx x) z) false T k h hl hkh
    rw [Found.Pnp2594.wcnt_congr (fun z => xor (hitZ m n (Sx x) z) false) (fun z => wr z x)
      (fun z => by
        show xor (hitZ m n (Sx x) z) false = cond _ _ _
        rw [e1]; show _ = cond _ _ _; rw [e2]; cases hitZ m n (Sx x) z <;> rfl)]
    exact hw x hx

end Found.Pnp2644

#print axioms Found.Pnp2644.drop_len
#print axioms Found.Pnp2644.take_len
#print axioms Found.Pnp2644.split_sy
#print axioms Found.Pnp2644.cnt_g
#print axioms Found.Pnp2644.wcnt_count
#print axioms Found.Pnp2644.excl
#print axioms Found.Pnp2644.pow2_two
#print axioms Found.Pnp2644.miss_frac
#print axioms Found.Pnp2644.hit_frac
#print axioms Found.Pnp2644.wcnt_false
#print axioms Found.Pnp2644.thr_word
