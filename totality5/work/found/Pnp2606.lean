/-
  T330 piece 2606. found/Pnp2606 -- W53 correction, piece R4a: the two gate families of the IKK construction and the
  MOD_6 top test.
  IKK Prop. 3.1 (arXiv:2106.02947; original checked) for m = 6 puts under one MOD_6^{0} top a family G1 of MOD_3 gates
  whose count mod 2 is [2^nu does not divide z] and a family G2 of MOD_2 gates whose count mod 3 is
  [3^mu does not divide z], z = number of zero inputs; G1 enters 3 times and G2 twice. Here: g1L n m is the list of
  the MOD_3 gates of Pnp2599.gsM over all index sets of size 1 .. m, and its count is even exactly when 2^nu divides z
  for m = 2^nu - 1 (ev_g1); g2L n m repeats the MOD_2 gate lists of Pnp2604.hL by the signs of Pnp2602.f3_test, and
  its count mod 3 is 1 - [3^mu divides z] for m = 3^mu - 1 (ofN_g2); top6: 3a + 2b is 0 mod 6 exactly when a is even
  and b is 0 mod 3.
    * xorG_app, cnt_par, catS, xorG_catS, g1L, xorG_g1L, ev_g1, sub_ne, catH, ofN_catH, dup, ofN_dup, g2L, ofN_g2L,
      ofN_g2, isZ, md6_step, tb0, tb1, top6.
  CIC dependence: none.
-/
import found.Pnp2604
namespace Found.Pnp2606
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2587 (F3 add mul neg bit add_assoc add_comm neg_add)
open Found.Pnp2588 (ofN ofN_add ofN3)
open Found.Pnp2589 (cnt ofN_c1)
open Found.Pnp2579 (Gate gval xorG)
open Found.Pnp2593 (xorB)
open Found.Pnp2595 (ev andL sub cntY dz mm xorR xor_test)
open Found.Pnp2599 (gsM xorG_gsM sub_props)
open Found.Pnp2602 (sg sg_succ sumF sumR dz3 mm3 f3_test)
open Found.Pnp2604 (hL subsL cnt_hL cnt_app ev_one_add)

theorem xorG_app (n : Nat) (x : Nat -> Bool) : forall A B : List Gate, xorG n (A ++ B) x = xor (xorG n A x) (xorG n B x)
  | [], B => by show xorG n B x = xor false (xorG n B x); cases xorG n B x <;> rfl
  | g :: A, B => by
    show xor (gval n g x) (xorG n (A ++ B) x) = xor (xor (gval n g x) (xorG n A x)) (xorG n B x)
    rw [xorG_app n x A B]; cases gval n g x <;> cases xorG n A x <;> cases xorG n B x <;> rfl

/-- The count is even exactly when the XOR is false. -/
theorem cnt_par (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, ev (cnt n x gs) = !(xorG n gs x)
  | [] => rfl
  | g :: gs => by
    show ev (cond (gval n g x) 1 0 + cnt n x gs) = !(xor (gval n g x) (xorG n gs x))
    cases gval n g x with
    | false => show ev (0 + cnt n x gs) = !(xor false (xorG n gs x)); rw [Nat.zero_add, cnt_par n x gs]; cases xorG n gs x <;> rfl
    | true => show ev (1 + cnt n x gs) = _; rw [ev_one_add, cnt_par n x gs]; cases xorG n gs x <;> rfl

def catS : List (List Nat) -> List Gate
  | [] => []
  | S :: l => gsM S ++ catS l

theorem xorG_catS (n s : Nat) (x : Nat -> Bool) : forall l : List (List Nat), (forall S, List.Mem S l -> List.Mem S (sub n (s + 1))) ->
    xorG n (catS l) x = xorB (andL (fun i => !x i)) l
  | [], _ => rfl
  | S :: l, h => by
    show xorG n (gsM S ++ catS l) x = xor (andL _ S) (xorB _ l)
    rw [xorG_app, xorG_gsM n s S (h S (List.Mem.head _)) x, xorG_catS n s x l (fun S' h' => h S' (List.Mem.tail _ h'))]

def g1L (n : Nat) : Nat -> List Gate
  | 0 => []
  | m + 1 => g1L n m ++ catS (sub n (m + 1))

theorem xorG_g1L (n : Nat) (x : Nat -> Bool) : forall m, xorG n (g1L n m) x = xorR (fun i => !x i) n m
  | 0 => rfl
  | m + 1 => by
    show xorG n (g1L n m ++ catS (sub n (m + 1))) x = xor (xorR _ n m) (xorB (andL _) (sub n (m + 1)))
    rw [xorG_app, xorG_g1L n x m, xorG_catS n m x _ (fun _ h => h)]

/-- **G1 for m = 2^nu - 1: the count is even exactly when 2^nu divides the number of zero inputs.** -/
theorem ev_g1 (n nu : Nat) (x : Nat -> Bool) : ev (cnt n x (g1L n (mm nu))) = dz nu (cntY (fun i => !x i) n) := by
  rw [cnt_par, xorG_g1L, xor_test]; cases dz nu (cntY (fun i => !x i) n) <;> rfl

theorem sub_ne : forall (n s : Nat) (S : List Nat), List.Mem S (sub n (s + 1)) -> Exists fun i => Exists fun S' => S = i :: S'
  | 0, _, _, h => nomatch h
  | n + 1, s, S, h => by
    cases Found.Pnp2592.mem_app_or (sub n (s + 1)) _ h with
    | inl h1 => exact sub_ne n s S h1
    | inr h1 =>
      obtain ⟨S', _, e⟩ := Found.Pnp2599.mem_map' (fun S => n :: S) S _ h1
      exact ⟨n, S', e⟩

def catH : List (List Nat) -> List Gate
  | [] => []
  | S :: l => hL S (subsL S) ++ catH l

theorem ofN_catH (n s : Nat) (x : Nat -> Bool) : forall l : List (List Nat), (forall S, List.Mem S l -> List.Mem S (sub n (s + 1))) ->
    ofN (cnt n x (catH l)) = sumF (fun i => !x i) l
  | [], _ => rfl
  | S :: l, h => by
    show ofN (cnt n x (hL S (subsL S) ++ catH l)) = add (bit (andL _ S)) (sumF _ l)
    rw [cnt_app, ofN_add, ofN_catH n s x l (fun S' h' => h S' (List.Mem.tail _ h'))]
    have hS := h S (List.Mem.head _)
    obtain ⟨i, S', e⟩ := sub_ne n s S hS
    obtain ⟨hd, ha⟩ := sub_props n (s + 1) S hS
    rw [e] at hd ha ⊢
    rw [cnt_hL n x i S' hd ha]

/-- A list once when the sign is +, twice when it is -. -/
def dup (m : Nat) (H : List Gate) : List Gate := cond (ev m) H (H ++ H)

theorem ofN_dup (n : Nat) (x : Nat -> Bool) (m : Nat) (H : List Gate) : ofN (cnt n x (dup m H)) = sg m (ofN (cnt n x H)) := by
  show ofN (cnt n x (cond (ev m) H (H ++ H))) = cond (ev m) _ _
  cases ev m with
  | true => rfl
  | false => show ofN (cnt n x (H ++ H)) = neg (ofN (cnt n x H)); rw [cnt_app, ofN_add]; generalize ofN (cnt n x H) = v; cases v <;> rfl

def g2L (n : Nat) : Nat -> List Gate
  | 0 => []
  | m + 1 => g2L n m ++ dup (m + 2) (catH (sub n (m + 1)))

theorem ofN_g2L (n : Nat) (x : Nat -> Bool) : forall m, ofN (cnt n x (g2L n m)) = add F3.o (neg (sumR (fun i => !x i) n (m + 1)))
  | 0 => by
    show F3.z = add F3.o (neg (add F3.z (sg 0 (sumF (fun i => !x i) (sub n 0)))))
    have e : sub n 0 = [[]] := by cases n <;> rfl
    rw [e]; rfl
  | m + 1 => by
    show ofN (cnt n x (g2L n m ++ dup (m + 2) (catH (sub n (m + 1))))) =
      add F3.o (neg (add (sumR (fun i => !x i) n (m + 1)) (sg (m + 1) (sumF (fun i => !x i) (sub n (m + 1))))))
    rw [cnt_app, ofN_add, ofN_g2L n x m, ofN_dup, ofN_catH n m x _ (fun _ h => h), sg_succ]
    generalize sumR (fun i => !x i) n (m + 1) = A
    generalize sg (m + 1) (sumF (fun i => !x i) (sub n (m + 1))) = B
    cases A <;> cases B <;> rfl

/-- **G2 for m = 3^mu - 1: the count mod 3 is 1 - [3^mu divides the number of zero inputs].** -/
theorem ofN_g2 (n mu : Nat) (x : Nat -> Bool) :
    ofN (cnt n x (g2L n (mm3 mu))) = add F3.o (neg (dz3 mu (cntY (fun i => !x i) n))) := by
  rw [ofN_g2L, f3_test]

def isZ : F3 -> Bool
  | F3.z => true
  | F3.o => false
  | F3.t => false

theorem md6_step (v : Nat) : md 6 (v + 6) = md 6 v := LibMod.md_add_mul (Nat.succ_pos 5) v 1

theorem tb0 : forall b, Nat.beq (md 6 (0 + 0 + 0 + (b + b))) 0 = (true && isZ (ofN b))
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | b + 3 => by
    have e : 0 + 0 + 0 + (b + 3 + (b + 3)) = (0 + 0 + 0 + (b + b)) + 6 := by lib_nat
    rw [e, md6_step, ofN3]; exact tb0 b

theorem tb1 : forall b, Nat.beq (md 6 (1 + 1 + 1 + (b + b))) 0 = (false && isZ (ofN b))
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | b + 3 => by
    have e : 1 + 1 + 1 + (b + 3 + (b + 3)) = (1 + 1 + 1 + (b + b)) + 6 := by lib_nat
    rw [e, md6_step]; exact tb1 b

/-- **The MOD_6 top: 3a + 2b is 0 mod 6 exactly when a is even and b is 0 mod 3.** -/
theorem top6 : forall a b, Nat.beq (md 6 (a + a + a + (b + b))) 0 = (ev a && isZ (ofN b))
  | 0, b => tb0 b
  | 1, b => tb1 b
  | a + 2, b => by
    have e : a + 2 + (a + 2) + (a + 2) + (b + b) = (a + a + a + (b + b)) + 6 := by lib_nat
    rw [e, md6_step]; exact top6 a b

end Found.Pnp2606

#print axioms Found.Pnp2606.xorG_app
#print axioms Found.Pnp2606.cnt_par
#print axioms Found.Pnp2606.xorG_catS
#print axioms Found.Pnp2606.xorG_g1L
#print axioms Found.Pnp2606.ev_g1
#print axioms Found.Pnp2606.sub_ne
#print axioms Found.Pnp2606.ofN_catH
#print axioms Found.Pnp2606.ofN_dup
#print axioms Found.Pnp2606.ofN_g2L
#print axioms Found.Pnp2606.ofN_g2
#print axioms Found.Pnp2606.md6_step
#print axioms Found.Pnp2606.tb0
#print axioms Found.Pnp2606.tb1
#print axioms Found.Pnp2606.top6
