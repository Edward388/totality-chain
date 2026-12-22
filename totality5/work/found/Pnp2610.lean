/-
  T330 piece 2610. found/Pnp2610 -- W53 correction, piece R4c: the size of the IKK circuit.
  With B = 2(n+1), m1 = 2^nu - 1 and m2 = 3^mu - 1, the gate list ikk n nu mu of Pnp2608 has at most
  3 m1 B^m1 + 16 m2 B^m2 gates (len_ikk). Choosing 2^nu, 3^mu near sqrt n (so that 2^nu 3^mu > n) gives
  2^{O(sqrt n log n)} gates, the bound of IKK Prop. 3.1 (arXiv:2106.02947; original checked).
    * pow_mono, mul_pow', len_sub, len_mem_sub, len_catS, term_le, B_pos, len_g1L, len_catH, len_dup, len_g2L, len_ikk.
  CIC dependence: none.
-/
import found.Pnp2608
namespace Found.Pnp2610
set_option autoImplicit false
open Found.Pnp2579 (Gate)
open Found.Pnp2595 (sub mm)
open Found.Pnp2602 (mm3)
open Found.Pnp2604 (hL subsL mult len_hL len_subsL)
open Found.Pnp2606 (g1L g2L catS catH dup)
open Found.Pnp2608 (ikk)
open Found.Pnp2593 (len_app' len_map')

theorem pow_mono (a : Nat) (ha : 1 ≤ a) (i : Nat) : forall j, i ≤ j -> a ^ i ≤ a ^ j
  | 0, h => by rw [Nat.le_antisymm h (Nat.zero_le i)]; exact Nat.le_refl _
  | j + 1, h => by
    cases Nat.lt_or_eq_of_le h with
    | inl l =>
      have ih := pow_mono a ha i j (Nat.le_of_lt_succ l)
      rw [Nat.pow_succ]
      exact Nat.le_trans ih (by have := Nat.mul_le_mul_left (a ^ j) ha; rw [Nat.mul_one] at this; exact this)
    | inr e => rw [e]; exact Nat.le_refl _

theorem mul_pow' (a b : Nat) : forall k, a ^ k * b ^ k = (a * b) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, <- mul_pow' a b k]; lib_nat

theorem len_sub : forall (n s : Nat), (sub n s).length ≤ (n + 1) ^ s
  | n, 0 => by cases n <;> exact Nat.le_refl 1
  | 0, s + 1 => Nat.zero_le _
  | n + 1, s + 1 => by
    show (sub n (s + 1) ++ (sub n s).map (fun S => n :: S)).length ≤ (n + 1 + 1) ^ (s + 1)
    rw [len_app', len_map']
    have a1 := len_sub n (s + 1)
    have a2 := len_sub n s
    have p : (n + 1) ^ s ≤ (n + 1 + 1) ^ s := Found.Pnp2592.pow_le_base (Nat.le_succ (n + 1)) s
    calc (sub n (s + 1)).length + (sub n s).length ≤ (n + 1) ^ (s + 1) + (n + 1) ^ s := Nat.add_le_add a1 a2
      _ = (n + 1 + 1) * (n + 1) ^ s := by rw [Nat.pow_succ]; lib_nat
      _ ≤ (n + 1 + 1) * (n + 1 + 1) ^ s := Nat.mul_le_mul_left _ p
      _ = (n + 1 + 1) ^ (s + 1) := by rw [Nat.pow_succ]; lib_nat

theorem len_mem_sub : forall (n t : Nat) (S : List Nat), List.Mem S (sub n t) -> S.length = t
  | n, 0, S, h => by
    have h' : List.Mem S [[]] := by cases n <;> exact h
    cases h' with
    | head => rfl
    | tail _ h2 => exact nomatch h2
  | 0, _ + 1, _, h => nomatch h
  | n + 1, t + 1, S, h => by
    cases Found.Pnp2608.mem_app S _ _ h with
    | inl h1 => exact len_mem_sub n (t + 1) S h1
    | inr h1 =>
      obtain ⟨S', hm, e⟩ := Found.Pnp2599.mem_map' (fun S => n :: S) S _ h1
      rw [e]; show S'.length + 1 = t + 1; rw [len_mem_sub n t S' hm]

theorem len_catS (n s : Nat) : forall l : List (List Nat), (forall S, List.Mem S l -> List.Mem S (sub n (s + 1))) ->
    (catS l).length = l.length * 2 ^ s
  | [], _ => (Nat.zero_mul _).symm
  | S :: l, h => by
    show (Found.Pnp2599.gsM S ++ catS l).length = (l.length + 1) * 2 ^ s
    rw [len_app', Found.Pnp2599.len_gsM n s S (h S (List.Mem.head _)), len_catS n s l (fun S' h' => h S' (List.Mem.tail _ h'))]
    lib_nat

theorem term_le (n s m : Nat) (hs : s + 1 ≤ m) : (sub n (s + 1)).length * 2 ^ s ≤ (2 * (n + 1)) ^ m := by
  have a := Nat.mul_le_mul_right (2 ^ s) (len_sub n (s + 1))
  have b : (n + 1) ^ (s + 1) * 2 ^ s ≤ (n + 1) ^ (s + 1) * 2 ^ (s + 1) :=
    Nat.mul_le_mul_left _ (pow_mono 2 (Nat.le_succ 1) s (s + 1) (Nat.le_succ s))
  have c : (n + 1) ^ (s + 1) * 2 ^ (s + 1) = (2 * (n + 1)) ^ (s + 1) := by rw [mul_pow', Nat.mul_comm]
  rw [c] at b
  exact Nat.le_trans a (Nat.le_trans b (pow_mono _ (Nat.le_trans (Nat.le_succ 1) (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le n)))) _ _ hs))

theorem B_pos (n : Nat) : 1 ≤ 2 * (n + 1) := Nat.le_trans (Nat.le_succ 1) (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le n)))

/-- **G1 has at most m B^m gates.** -/
theorem len_g1L (n : Nat) : forall m, (g1L n m).length ≤ m * (2 * (n + 1)) ^ m
  | 0 => Nat.zero_le _
  | m + 1 => by
    show (g1L n m ++ catS (sub n (m + 1))).length ≤ (m + 1) * (2 * (n + 1)) ^ (m + 1)
    rw [len_app', len_catS n m _ (fun _ h => h)]
    have a := len_g1L n m
    have b := term_le n m (m + 1) (Nat.le_refl _)
    have c : (2 * (n + 1)) ^ m ≤ (2 * (n + 1)) ^ (m + 1) := pow_mono _ (B_pos n) m (m + 1) (Nat.le_succ m)
    have d := Nat.mul_le_mul_left m c
    calc (g1L n m).length + (sub n (m + 1)).length * 2 ^ m ≤ m * (2 * (n + 1)) ^ (m + 1) + (2 * (n + 1)) ^ (m + 1) :=
          Nat.add_le_add (Nat.le_trans a d) b
      _ = (m + 1) * (2 * (n + 1)) ^ (m + 1) := by lib_nat

theorem len_catH (n s : Nat) : forall l : List (List Nat), (forall S, List.Mem S l -> List.Mem S (sub n (s + 1))) ->
    (catH l).length ≤ l.length * (4 * 2 ^ s)
  | [], _ => Nat.zero_le _
  | S :: l, h => by
    show (hL S (subsL S) ++ catH l).length ≤ (l.length + 1) * (4 * 2 ^ s)
    rw [len_app']
    have a := len_hL S (subsL S)
    rw [len_subsL, len_mem_sub n (s + 1) S (h S (List.Mem.head _))] at a
    have b := len_catH n s l (fun S' h' => h S' (List.Mem.tail _ h'))
    have e : 2 * 2 ^ (s + 1) = 4 * 2 ^ s := by rw [Nat.pow_succ]; lib_nat
    rw [e] at a
    calc (hL S (subsL S)).length + (catH l).length ≤ 4 * 2 ^ s + l.length * (4 * 2 ^ s) := Nat.add_le_add a b
      _ = (l.length + 1) * (4 * 2 ^ s) := by lib_nat

theorem len_dup (m : Nat) (H : List Gate) : (dup m H).length ≤ 2 * H.length := by
  show (cond (Found.Pnp2595.ev m) H (H ++ H)).length ≤ 2 * H.length
  cases Found.Pnp2595.ev m with
  | true => show H.length ≤ 2 * H.length; rw [Nat.two_mul]; exact Nat.le_add_right _ _
  | false => show (H ++ H).length ≤ 2 * H.length; rw [len_app', Nat.two_mul]; exact Nat.le_refl _

/-- **G2 has at most 8 m B^m gates.** -/
theorem len_g2L (n : Nat) : forall m, (g2L n m).length ≤ 8 * m * (2 * (n + 1)) ^ m
  | 0 => Nat.zero_le _
  | m + 1 => by
    show (g2L n m ++ dup (m + 2) (catH (sub n (m + 1)))).length ≤ 8 * (m + 1) * (2 * (n + 1)) ^ (m + 1)
    rw [len_app']
    have a := len_g2L n m
    have b := Nat.le_trans (len_dup (m + 2) _) (Nat.mul_le_mul_left 2 (len_catH n m _ (fun _ h => h)))
    have t := term_le n m (m + 1) (Nat.le_refl _)
    have b2 : 2 * ((sub n (m + 1)).length * (4 * 2 ^ m)) ≤ 8 * (2 * (n + 1)) ^ (m + 1) := by
      have e : 2 * ((sub n (m + 1)).length * (4 * 2 ^ m)) = 8 * ((sub n (m + 1)).length * 2 ^ m) := by lib_nat
      rw [e]; exact Nat.mul_le_mul_left 8 t
    have c : (2 * (n + 1)) ^ m ≤ (2 * (n + 1)) ^ (m + 1) := pow_mono _ (B_pos n) m (m + 1) (Nat.le_succ m)
    have d := Nat.mul_le_mul_left (8 * m) c
    calc (g2L n m).length + (dup (m + 2) (catH (sub n (m + 1)))).length
        ≤ 8 * m * (2 * (n + 1)) ^ (m + 1) + 8 * (2 * (n + 1)) ^ (m + 1) := Nat.add_le_add (Nat.le_trans a d) (Nat.le_trans b b2)
      _ = 8 * (m + 1) * (2 * (n + 1)) ^ (m + 1) := by lib_nat

/-- **The IKK circuit has at most 3 m1 B^m1 + 16 m2 B^m2 gates.** -/
theorem len_ikk (n nu mu : Nat) : (ikk n nu mu).length ≤
    3 * (mm nu * (2 * (n + 1)) ^ mm nu) + 2 * (8 * mm3 mu * (2 * (n + 1)) ^ mm3 mu) := by
  unfold ikk
  rw [len_app', len_app', len_app', len_app']
  have a := len_g1L n (mm nu)
  have b := len_g2L n (mm3 mu)
  have e : 3 * (mm nu * (2 * (n + 1)) ^ mm nu) + 2 * (8 * mm3 mu * (2 * (n + 1)) ^ mm3 mu) =
      mm nu * (2 * (n + 1)) ^ mm nu + mm nu * (2 * (n + 1)) ^ mm nu + mm nu * (2 * (n + 1)) ^ mm nu +
      (8 * mm3 mu * (2 * (n + 1)) ^ mm3 mu + 8 * mm3 mu * (2 * (n + 1)) ^ mm3 mu) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a a) a) (Nat.add_le_add b b)

end Found.Pnp2610

#print axioms Found.Pnp2610.pow_mono
#print axioms Found.Pnp2610.mul_pow'
#print axioms Found.Pnp2610.len_sub
#print axioms Found.Pnp2610.len_mem_sub
#print axioms Found.Pnp2610.len_catS
#print axioms Found.Pnp2610.term_le
#print axioms Found.Pnp2610.B_pos
#print axioms Found.Pnp2610.len_g1L
#print axioms Found.Pnp2610.len_catH
#print axioms Found.Pnp2610.len_dup
#print axioms Found.Pnp2610.len_g2L
#print axioms Found.Pnp2610.len_ikk
