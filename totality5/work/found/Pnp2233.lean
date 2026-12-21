/-
  T330 piece 2233. found/Pnp2233 -- polynomials in one variable as functions, and the round condition
  of sum-check from per-variable degree (gap reduction, window 5 side).

  PolyIn K d f: the function f : R -> R is the value of a coefficient list with at most d + 1
  coefficients. It holds for constants and (d >= 1) the variable, is closed under sums (same degree),
  products (degrees add; len_mulP), raising the degree and pointwise equality, and under the cube sum
  sumB in the other variables (polyIn_sumB). PerVar K d m W: W has degree at most d in the first variable
  whatever the other coordinates are, and again after fixing the first point. PerVar gives the round
  condition HasRound of sum-check (per_has).
    * len_addP, len_mulC, len_mulP, PolyIn, polyIn_const, polyIn_var, polyIn_add, polyIn_mul, polyIn_mono,
      polyIn_congr, polyIn_sumB, PerVar, per_has.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2232

namespace Found.Pnp2233

set_option autoImplicit false

open DetChain
open LibPoly (ev addP mulC mulP ev_addP ev_mulP)
open Found.Pnp2226 (sumB)
open Found.Pnp2231 (HasRound)

variable {R : Type} (K : CRing R)

theorem len_addP : forall (p q : List R) (n : Nat), p.length <= n -> q.length <= n -> (addP K p q).length <= n
  | [], _, _, _, hq => hq
  | _ :: _, [], _, hp, _ => hp
  | _ :: _, _ :: _, 0, hp, _ => absurd hp (Nat.not_succ_le_zero _)
  | _ :: p, _ :: q, n + 1, hp, hq =>
    Nat.succ_le_succ (len_addP p q n (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

theorem len_mulC (c : R) : forall q : List R, (mulC K c q).length = q.length
  | [] => rfl
  | _ :: q => congrArg Nat.succ (len_mulC c q)

theorem len_mulP (b : Nat) : forall (p q : List R) (a : Nat), p.length <= a + 1 -> q.length <= b + 1 ->
    (mulP K p q).length <= a + b + 1
  | [], _, _, _, _ => Nat.zero_le _
  | c :: p, q, a, hp, hq => by
    show (addP K (mulC K c q) (K.zero :: mulP K p q)).length <= a + b + 1
    apply len_addP K
    · rw [len_mulC K c q]
      exact Nat.le_trans hq (Nat.succ_le_succ (Nat.le_add_left b a))
    · cases a with
      | zero =>
        have pe : p = [] := match p, hp with
          | [], _ => rfl
          | _ :: _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
        rw [pe]
        show 1 <= 0 + b + 1
        exact Nat.succ_le_succ (Nat.zero_le _)
      | succ a' =>
        have ih := len_mulP b p q a' (Nat.le_of_succ_le_succ hp) hq
        show (mulP K p q).length + 1 <= a' + 1 + b + 1
        have e : a' + 1 + b + 1 = (a' + b + 1) + 1 := by
          rw [Nat.add_assoc a' 1 b, Nat.add_comm 1 b, <- Nat.add_assoc]
        rw [e]
        exact Nat.succ_le_succ ih

/-- f is a polynomial function of degree at most d. -/
def PolyIn (d : Nat) (f : R -> R) : Prop :=
  Exists fun p : List R => p.length <= d + 1 /\ forall X, ev K p X = f X

theorem polyIn_const (d : Nat) (c : R) : PolyIn K d (fun _ => c) :=
  Exists.intro [c] (And.intro (Nat.succ_le_succ (Nat.zero_le d)) (fun X => by
    show K.add c (K.mul X K.zero) = c
    rw [mul_zero K, add_zero' K]))

theorem polyIn_var (d : Nat) : PolyIn K (d + 1) (fun X => X) :=
  Exists.intro [K.zero, K.one] (And.intro (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))) (fun X => by
    show K.add K.zero (K.mul X (K.add K.one (K.mul X K.zero))) = X
    rw [mul_zero K, add_zero' K, K.mul_comm, K.one_mul, K.zero_add]))

theorem polyIn_add (d : Nat) (f g : R -> R) (hf : PolyIn K d f) (hg : PolyIn K d g) :
    PolyIn K d (fun X => K.add (f X) (g X)) :=
  match hf, hg with
  | Exists.intro p hp, Exists.intro q hq => Exists.intro (addP K p q) (And.intro
      (len_addP K p q (d + 1) hp.1 hq.1)
      (fun X => by rw [ev_addP K X p q, hp.2 X, hq.2 X]))

theorem polyIn_mul (a b : Nat) (f g : R -> R) (hf : PolyIn K a f) (hg : PolyIn K b g) :
    PolyIn K (a + b) (fun X => K.mul (f X) (g X)) :=
  match hf, hg with
  | Exists.intro p hp, Exists.intro q hq => Exists.intro (mulP K p q) (And.intro
      (len_mulP K b p q a hp.1 hq.1)
      (fun X => by rw [ev_mulP K X p q, hp.2 X, hq.2 X]))

theorem polyIn_mono (d d' : Nat) (h : d <= d') (f : R -> R) (hf : PolyIn K d f) : PolyIn K d' f :=
  match hf with
  | Exists.intro p hp => Exists.intro p (And.intro (Nat.le_trans hp.1 (Nat.succ_le_succ h)) hp.2)

theorem polyIn_congr (d : Nat) (f g : R -> R) (h : forall X, f X = g X) (hf : PolyIn K d f) : PolyIn K d g :=
  match hf with
  | Exists.intro p hp => Exists.intro p (And.intro hp.1 (fun X => (hp.2 X).trans (h X)))

theorem polyIn_sumB (d : Nat) : forall (m : Nat) (G : R -> List R -> R), (forall xs, PolyIn K d (fun X => G X xs)) ->
    PolyIn K d (fun X => sumB K m (G X))
  | 0, _, h => h []
  | m + 1, G, h => polyIn_add K d _ _
      (polyIn_sumB d m (fun X xs => G X (K.zero :: xs)) (fun _ => h _))
      (polyIn_sumB d m (fun X xs => G X (K.one :: xs)) (fun _ => h _))

/-- Degree at most d in the first variable, whatever the others are, and again after fixing it. -/
def PerVar (d : Nat) : Nat -> (List R -> R) -> Prop
  | 0, _ => True
  | m + 1, W => (forall xs, PolyIn K d (fun X => W (X :: xs))) /\ forall r, PerVar d m (fun xs => W (r :: xs))

theorem per_has (d : Nat) : forall (m : Nat) (W : List R -> R), PerVar K d m W -> HasRound K d m W
  | 0, _, _ => True.intro
  | m + 1, W, h => And.intro
      (polyIn_sumB K d m (fun X xs => W (X :: xs)) h.1)
      (fun r => per_has d m _ (h.2 r))

end Found.Pnp2233

#print axioms Found.Pnp2233.len_addP
#print axioms Found.Pnp2233.len_mulC
#print axioms Found.Pnp2233.len_mulP
#print axioms Found.Pnp2233.PolyIn
#print axioms Found.Pnp2233.polyIn_const
#print axioms Found.Pnp2233.polyIn_var
#print axioms Found.Pnp2233.polyIn_add
#print axioms Found.Pnp2233.polyIn_mul
#print axioms Found.Pnp2233.polyIn_mono
#print axioms Found.Pnp2233.polyIn_congr
#print axioms Found.Pnp2233.polyIn_sumB
#print axioms Found.Pnp2233.PerVar
#print axioms Found.Pnp2233.per_has
