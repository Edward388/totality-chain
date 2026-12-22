/-
  T330 piece 2377. found/Pnp2377 -- length facts and one-step forms for the input stage (cell 3, step (S0')).

  Lengths: |dbl z| = 2|z|, |enc z w| = 2|z| + |w| + 2, the two parts of splitE s are no longer than s; and
  enc (z ++ [1]) w = dbl z ++ 0 1 1 1 w (the next standard input after z). mv_step / push_step: the moves and pushes in
  the abstract form used by the input stage (end state named, the two registers given, the rest kept). tb: the
  linear bound k x + c <= b (L + 1) from x <= L, k <= b, c <= b; stepB chains such bounds.
    * len_dbl, len_enc, split_len1, split_len2, enc_snoc, mv_step, push_step, tb, stepB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2376
import lib.Semi

namespace Found.Pnp2377

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other nthI)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp4 (dbl enc)
open Found.Pnp650 (len_app)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (push_after)
open Found.Pnp2347 (mvall_after)
open Found.Pnp2376 (splitE)

theorem len_dbl : forall z : List Bool, (dbl z).length = z.length + z.length
  | [] => rfl
  | _ :: z => by
    show (dbl z).length + 1 + 1 = z.length + 1 + (z.length + 1)
    rw [len_dbl z]
    have e : z.length + z.length + 1 + 1 = z.length + 1 + (z.length + 1) := by lib_nat
    exact e

theorem len_enc (z w : List Bool) : (enc z w).length = z.length + z.length + (w.length + 2) := by
  show (dbl z ++ (true :: true :: w)).length = _
  rw [len_app, len_dbl]
  rfl

theorem split_len1 : forall s : List Bool, (splitE s).1.length <= s.length
  | [] => Nat.le_refl 0
  | [false] => Nat.zero_le 1
  | false :: _ :: l => Nat.succ_le_succ (Nat.le_succ_of_le (split_len1 l))
  | [true] => Nat.zero_le 1
  | true :: _ :: _ => Nat.zero_le _

theorem split_len2 : forall s : List Bool, (splitE s).2.length <= s.length
  | [] => Nat.le_refl 0
  | [false] => Nat.zero_le 1
  | false :: _ :: l => Nat.le_succ_of_le (Nat.le_succ_of_le (split_len2 l))
  | [true] => Nat.zero_le 1
  | true :: _ :: l => Nat.le_succ_of_le (Nat.le_succ l.length)

theorem enc_snoc (w : List Bool) : forall z : List Bool,
    enc (z ++ [true]) w = dbl z ++ (false :: true :: true :: true :: w)
  | [] => rfl
  | b :: z => by
    show false :: b :: enc (z ++ [true]) w = false :: b :: (dbl z ++ (false :: true :: true :: true :: w))
    rw [enc_snoc w z]

theorem mv_step (prog : List Ins) (N o0 : Nat) (x0 : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o0 x0 pc y) (A B : Nat) (hf : Frag prog pc (mvallP A B)) (hAB : Nat.beq A B = false) :
    Exists fun y' => Runs prog (N + (3 * (y A).length + 1)) o0 x0 (pc + 5) y' /\ y' A = [] /\
      y' B = revApp (y A) (y B) /\ (forall i, Nat.beq i A = false -> Nat.beq i B = false -> y' i = y i) :=
  Exists.intro _ (And.intro (mvall_after prog N o0 x0 pc y h A B hf hAB)
    (And.intro (by rw [upd_other _ B A _ hAB, upd_same]) (And.intro (upd_same _ _ _)
      (fun i a b => by rw [upd_other _ B i _ b, upd_other _ A i _ a]))))

theorem push_step (prog : List Ins) (N o0 : Nat) (x0 : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o0 x0 pc y) (D : Nat) (b : Bool) (hi : nthI prog pc = some (.push D b)) :
    Exists fun y' => Runs prog (N + 1) o0 x0 (pc + 1) y' /\ y' D = b :: y D /\
      (forall i, Nat.beq i D = false -> y' i = y i) :=
  Exists.intro _ (And.intro (push_after prog N o0 x0 pc y h D b hi)
    (And.intro (upd_same _ _ _) (fun i a => by rw [upd_other _ D i _ a])))

theorem tb (k c b x L : Nat) (hx : x <= L) (hk : k <= b) (hc : c <= b) : k * x + c <= b * (L + 1) := by
  have e : b * (L + 1) = b * L + b := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left k hx) (Nat.mul_le_mul_right L hk)) hc

theorem stepB (N P M t a b L : Nat) (hP : P <= N + a * (L + 1)) (hM : M <= P + t) (ht : t <= b * (L + 1)) :
    M <= N + (a + b) * (L + 1) := by
  have e : N + (a + b) * (L + 1) = N + a * (L + 1) + b * (L + 1) := by lib_nat
  rw [e]
  exact Nat.le_trans hM (Nat.add_le_add hP ht)

end Found.Pnp2377
#print axioms Found.Pnp2377.len_dbl
#print axioms Found.Pnp2377.len_enc
#print axioms Found.Pnp2377.split_len1
#print axioms Found.Pnp2377.split_len2
#print axioms Found.Pnp2377.enc_snoc
#print axioms Found.Pnp2377.mv_step
#print axioms Found.Pnp2377.push_step
#print axioms Found.Pnp2377.tb
#print axioms Found.Pnp2377.stepB
