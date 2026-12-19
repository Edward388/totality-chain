/-
  lib/PolWGhost.lean — T46 shared library: the ghost polynomial of window 1's lang/WittPoly evaluates to the ghost
  component of lib/GhostInt: third step of the open step L-WITTPOLY (lib/PolWEval, lib/PolWMul).
    ghostW                     the polynomial w_n = Σ_(i≤n) p^i V_i^(p^(n−i)) (lang/WittPoly ghost, verbatim)
    range_rng, powK_pw         List.range = rng, powK = pw
    eval_foldl_add             evaluation of a left fold of addW
    eval_ghostW                evalW (ghostW (k+2) n V) = ghost k (evalW ∘ V) n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWMul
import lib.GhostInt
import lib.ZpRing

namespace LibPolWGhost
open DetChain LibRing LibSum LibZp LibCastZ LibPolWEval LibPolWMul

/-- the ghost component w_n = Σ_(i≤n) p^i V_i^(p^(n−i)) (as `ghost` in lang/WittPoly). -/
def ghostW (p n : Nat) (V : Nat → PolW) : PolW :=
  (List.range (n + 1)).foldl (fun acc i => addW acc (scW (Int.ofNat (p ^ i)) (powW (V i) (p ^ (n - i))))) []

theorem loop_rng : ∀ (n : Nat) (acc : List Nat), List.range.loop n acc = rng n ++ acc
  | 0, acc => rfl
  | n + 1, acc => by
    show List.range.loop n (n :: acc) = (rng n ++ [n]) ++ acc
    rw [loop_rng n (n :: acc), app_assoc']
    rfl
where
  app_assoc' : ∀ (a b c : List Nat), (a ++ b) ++ c = a ++ (b ++ c)
    | [], _, _ => rfl
    | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

theorem range_rng (n : Nat) : List.range n = rng n :=
  (loop_rng n []).trans (app_nil' (rng n))

section
variable {R : Type} (K : CRing R)

theorem powK_pw (a : R) : ∀ e, powK K a e = pw K a e
  | 0 => rfl
  | e + 1 => congrArg (fun u => K.mul u a) (powK_pw a e)

theorem eval_foldl_add (x : Nat → R) (g : Nat → PolW) : ∀ (l : List Nat) (init : PolW),
    evalW K x (l.foldl (fun acc i => addW acc (g i)) init) =
      K.add (evalW K x init) (sum (toSemi K) (fun i => evalW K x (g i)) l)
  | [], init => by show evalW K x init = K.add _ K.zero; generalize evalW K x init = u; lib_ring
  | i :: l, init => by
    show evalW K x (l.foldl _ (addW init (g i))) = K.add _ (K.add (evalW K x (g i)) _)
    rw [eval_foldl_add x g l, eval_addW]
    generalize evalW K x init = a; generalize evalW K x (g i) = b
    generalize sum (toSemi K) (fun i => evalW K x (g i)) l = c; lib_ring

/-- **The ghost polynomial evaluates to the ghost component.** -/
theorem eval_ghostW (k : Nat) (x : Nat → R) (V : Nat → PolW) (n : Nat) :
    evalW K x (ghostW (k + 2) n V) = LibGhostInt.ghost K k (fun i => evalW K x (V i)) n := by
  show evalW K x ((List.range (n + 1)).foldl _ []) = _
  rw [eval_foldl_add, range_rng]
  show K.add K.zero _ = _
  refine (K.zero_add _).trans (LibGhostInt.sum_rng_ext K _ _ (n + 1) (fun i _ => ?_))
  show evalW K x (scW (Int.ofNat ((k + 2) ^ i)) (powW (V i) ((k + 2) ^ (n - i)))) = _
  rw [eval_scW, eval_powW, powK_pw]
  show K.mul (natK K ((k + 2) ^ i)) _ = _
  rw [natK_castN, LibZpRing.castN_pow]
  rfl

end
end LibPolWGhost

#print axioms LibPolWGhost.ghostW
#print axioms LibPolWGhost.loop_rng
#print axioms LibPolWGhost.range_rng
#print axioms LibPolWGhost.powK_pw
#print axioms LibPolWGhost.eval_foldl_add
#print axioms LibPolWGhost.eval_ghostW
