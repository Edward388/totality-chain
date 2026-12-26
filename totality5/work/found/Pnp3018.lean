/-
  T330 piece 3018. found/Pnp3018 -- cell 3, step C3-7 (s3, TL6u): a step-count bound from the value bound.
  cbd W tm is a syntactic bound on the number of steps: each recursion is charged W rounds of its step bound. A number
  with code length at most W is at most W (n_le_code) and a list with code length at most W has at most W entries
  (len_le_code), so VB W tm r gives cst tm r <= cbd W tm (cst_of_VB). cbd W tm is a polynomial in W whose degree is the
  nesting depth of the recursions in tm.
    * n_le_code, ear, ar1, len_le_code, cbd, e10, e17, e24, le10, le17, le10', le24, lrec_mono, cst_of_VB.
  CIC dependence: none.
-/
import found.Pnp3017
namespace Found.Pnp3018
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2971 (cst)
open Found.Pnp2999 (cvN_len nil_len)
open Found.Pnp3000 (cst_natrec_le cst_listrec_le cst_ite_le eR eL)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3004 (code_app code_one)

theorem n_le_code (n : Nat) : n <= (cV (vcN n)).length :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left n (5 * n)) (Nat.le_of_eq (Nat.succ_mul 5 n).symm)) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_eq (cvN_len n).symm))

theorem ear (A c : Nat) : c + 2 + 2 + (A + A) = A + A + 2 + 2 + c := by lib_nat

theorem ar1 (A c : Nat) : c + 2 + 2 <= A + A + 2 + 2 + c := Nat.le_trans (Nat.le_add_right _ (A + A)) (Nat.le_of_eq (ear A c))

theorem len_le_code {A : Type} (f : A -> V) : forall l : List A, l.length <= (cV (vcL f l)).length
  | [] => Nat.zero_le _
  | x :: l => by
    have h1 := code_app f [x] l
    have h2 := code_one f x
    have h3 : (cV (vcL f l)).length + 2 + 2 <= (cV (vcL f (x :: l))).length + 2 := by
      refine Nat.le_trans ?_ (Nat.le_of_eq h1.symm)
      rw [h2]
      exact ar1 _ _
    have h4 : (cV (vcL f l)).length + 2 <= (cV (vcL f (x :: l))).length := Found.Owf117.cancel_r _ _ 2 h3
    exact Nat.le_trans (Nat.succ_le_succ (len_le_code f l)) (Nat.le_trans (Nat.le_add_right _ 1) h4)

/-- a syntactic step-count bound, charging every recursion W rounds. -/
def cbd (W : Nat) : {G : List Ty} -> {t : Ty} -> Tm G t -> Nat
  | _, _, .var v => Found.Pnp2971.cst.ctl0 (Found.Pnp2969.Var.idx v) + 2
  | _, _, .zero => 1
  | _, _, .succ n => 1 + cbd W n + 2
  | _, _, .tt => 1 + 1 + 2
  | _, _, .ff => 1
  | _, _, .ite c x y => cbd W c + 2 + (cbd W x + cbd W y)
  | _, _, .nil => 1
  | _, _, .cons a l => cbd W a + cbd W l + 2
  | _, _, .pair a l => cbd W a + cbd W l + 2
  | _, _, .fst p => cbd W p + 2
  | _, _, .snd p => cbd W p + 2
  | _, _, .lett a t => cbd W a + 1 + 2 + 2 + cbd W t
  | _, _, .natcase n z s => cbd W n + 1 + 2 + 2 + (cbd W z + cbd W s + 26)
  | _, _, .listcase l z s => cbd W l + 1 + 2 + 2 + (cbd W z + cbd W s + 30)
  | _, _, .natrec n z s => cbd W n + 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2 + 2 + cbd W z)) + Nat.mul W (31 + cbd W s))
  | _, _, .listrec l z s => cbd W l + 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2 + 2 + cbd W z)) + Nat.mul W (38 + cbd W s))

theorem e10 (c : Nat) : 1 + 2 + 2 + (1 + 2 + 2 + c) = c + 10 := by lib_nat
theorem e17 (c : Nat) : 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2 + 2 + c) = c + 17 := by lib_nat
theorem e24 (c : Nat) : 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + c) = c + 24 := by lib_nat

theorem le10 (a b c : Nat) (h : a <= b) : a + 10 <= b + c + 26 :=
  Nat.add_le_add (Nat.le_trans h (Nat.le_add_right b c)) (Nat.le_of_ble_eq_true rfl)
theorem le17 (a b c : Nat) (h : a <= c) : a + 17 <= b + c + 26 :=
  Nat.add_le_add (Nat.le_trans h (Nat.le_add_left c b)) (Nat.le_of_ble_eq_true rfl)
theorem le10' (a b c : Nat) (h : a <= b) : a + 10 <= b + c + 30 :=
  Nat.add_le_add (Nat.le_trans h (Nat.le_add_right b c)) (Nat.le_of_ble_eq_true rfl)
theorem le24 (a b c : Nat) (h : a <= c) : a + 24 <= b + c + 30 :=
  Nat.add_le_add (Nat.le_trans h (Nat.le_add_left c b)) (Nat.le_of_ble_eq_true rfl)

theorem lrec_mono {X : Type} (P Q : X -> List X -> Prop) (h : forall x tl, P x tl -> Q x tl) : forall u : List X,
    lrec True (fun x tl q => q /\ P x tl) u -> lrec True (fun x tl q => q /\ Q x tl) u
  | [], _ => True.intro
  | x :: u, hu => ⟨lrec_mono P Q h u hu.1, h x u hu.2⟩

/-- **the step count is bounded by cbd.** -/
theorem cst_of_VB (W : Nat) : forall {G : List Ty} {t : Ty} (tm : Tm G t) (r : Env G), VB W tm r -> cst tm r <= cbd W tm
  | _, _, .var _, _, _ => Nat.le_refl _
  | _, _, .zero, _, _ => Nat.le_refl _
  | _, _, .succ n, r, h => Nat.add_le_add_right (Nat.add_le_add_left (cst_of_VB W n r h.2) 1) 2
  | _, _, .tt, _, _ => Nat.le_refl _
  | _, _, .ff, _, _ => Nat.le_refl _
  | _, _, .ite c x y, r, h =>
    Nat.le_trans (cst_ite_le c x y r (cbd W x + cbd W y) (Nat.le_trans (cst_of_VB W x r h.2.2.1) (Nat.le_add_right _ _))
      (Nat.le_trans (cst_of_VB W y r h.2.2.2) (Nat.le_add_left _ _))) (Nat.add_le_add_right (Nat.add_le_add_right (cst_of_VB W c r h.2.1) 2) _)
  | _, _, .nil, _, _ => Nat.le_refl _
  | _, _, .cons a l, r, h => Nat.add_le_add_right (Nat.add_le_add (cst_of_VB W a r h.2.1) (cst_of_VB W l r h.2.2)) 2
  | _, _, .pair a l, r, h => Nat.add_le_add_right (Nat.add_le_add (cst_of_VB W a r h.2.1) (cst_of_VB W l r h.2.2)) 2
  | _, _, .fst p, r, h => Nat.add_le_add_right (cst_of_VB W p r h.2) 2
  | _, _, .snd p, r, h => Nat.add_le_add_right (cst_of_VB W p r h.2) 2
  | _, _, .lett a t, r, h => Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (cst_of_VB W a r h.2.1) 1) 2) 2)
      (cst_of_VB W t _ h.2.2)
  | _, _, .natcase n z s, r, h => by
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (cst_of_VB W n r h.2.1) 1) 2) 2) ?_
    show ncase (1 + 2 + 2 + (1 + 2 + 2 + cst z r)) (fun i => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (.cons i r))) (den n r)
      <= cbd W z + cbd W s + 26
    cases hm : den n r with
    | zero => exact Nat.le_trans (Nat.le_of_eq (e10 _)) (le10 _ _ _ (cst_of_VB W z r h.2.2.1))
    | succ i => exact Nat.le_trans (Nat.le_of_eq (e17 _)) (le17 _ _ _ (cst_of_VB W s _ (h.2.2.2 i hm.symm)))
  | _, _, .listcase l z s, r, h => by
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (cst_of_VB W l r h.2.1) 1) 2) 2) ?_
    show lcase (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
      (fun x tl => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (.cons x (.cons tl r)))) (den l r)
      <= cbd W z + cbd W s + 30
    cases hm : den l r with
    | nil => exact Nat.le_trans (Nat.le_of_eq (e10 _)) (le10' _ _ _ (cst_of_VB W z r h.2.2.1))
    | cons x tl => exact Nat.le_trans (Nat.le_of_eq (e24 _)) (le24 _ _ _ (cst_of_VB W s _ (h.2.2.2 x tl hm.symm)))
  | _, _, .natrec n z s, r, h => by
    have hn : Nat.le (den n r) W := Nat.le_trans (n_le_code _) (vb_res W n r h.2.1)
    refine Nat.le_trans (cst_natrec_le n z s r (cbd W s) (fun j hj => cst_of_VB W s _ (h.2.2.2 j hj))) ?_
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (cst_of_VB W n r h.2.1) 1) 2) 2)
      (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left (cst_of_VB W z r h.2.2.1) _) _) (Nat.mul_le_mul_right _ hn))
  | _, _, .listrec (a := a) l z s, r, h => by
    have hn : (den l r).length <= W := Nat.le_trans (len_le_code (vc a) _) (vb_res W l r h.2.1)
    refine Nat.le_trans (cst_listrec_le l z s r (cbd W s) (lrec_mono _ _ (fun x tl hp => cst_of_VB W s _ hp) _ h.2.2.2)) ?_
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (cst_of_VB W l r h.2.1) 1) 2) 2)
      (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left (cst_of_VB W z r h.2.2.1) _) _) (Nat.mul_le_mul_right _ hn))

end Found.Pnp3018

#print axioms Found.Pnp3018.n_le_code
#print axioms Found.Pnp3018.ear
#print axioms Found.Pnp3018.ar1
#print axioms Found.Pnp3018.len_le_code
#print axioms Found.Pnp3018.e10
#print axioms Found.Pnp3018.e17
#print axioms Found.Pnp3018.e24
#print axioms Found.Pnp3018.le10
#print axioms Found.Pnp3018.le17
#print axioms Found.Pnp3018.le10'
#print axioms Found.Pnp3018.le24
#print axioms Found.Pnp3018.lrec_mono
#print axioms Found.Pnp3018.cst_of_VB
