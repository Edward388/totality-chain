/-
  T330 piece 3214. found/Pnp3214 -- chain 3, step C3-7 s4 (TLA9f-18n-1): reading an environment back from its code.
  decE G w reads the values of the context G one by one from w (decC of Pnp3076 on the first component, the rest
  recursively), so decE G (cV (envCode r)) = r (decE_ok). A natural number is at most the length of its code (nat_le_code),
  and a list's length is at most the length of its code (len_le_vc), so every number in a coded environment is bounded by
  the environment code's length.
    * decE, decE_ok, nat_le_code, len_le_vc.
  CIC dependence: none.
-/
import found.Pnp3076
import found.Pnp3018
import found.Pnp2377
namespace Found.Pnp3214
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sET sET_enc)
open Found.Pnp3076 (decC decC_ok)

/-- read an environment of context G from a code. -/
def decE : (G : List Ty) -> List Bool -> Env G
  | [], _ => .nil
  | t :: G, w => .cons (decC t (fET w)) (decE G (sET w))

/-- **reading back a coded environment.** -/
theorem decE_ok : forall {G : List Ty} (r : Env G), decE G (cV (envCode r)) = r
  | _, .nil => rfl
  | _, .cons (t := t) a r => by
    show Env.cons (decC t (fET (enc (cV (vc t a)) (cV (envCode r))))) (decE _ (sET (enc (cV (vc t a)) (cV (envCode r))))) =
      Env.cons a r
    rw [fET_enc, sET_enc, decC_ok, decE_ok r]

/-- **a number is at most the length of its code.** -/
theorem nat_le_code : forall k : Nat, k <= (cV (vc .nat k)).length
  | 0 => Nat.zero_le _
  | k + 1 => by
    show k + 1 <= (enc (cV .nil) (cV (vc .nat k))).length
    rw [Found.Pnp2377.len_enc]
    exact Nat.le_trans (Nat.succ_le_succ (nat_le_code k))
      (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _))

/-- **a list's length is at most the length of its code.** -/
theorem len_le_vc (t : Ty) (l : Ty.D (.list t)) : l.length <= (cV (vc (.list t) l)).length :=
  Found.Pnp3018.len_le_code (vc t) l

end Found.Pnp3214

#print axioms Found.Pnp3214.decE_ok
#print axioms Found.Pnp3214.nat_le_code
#print axioms Found.Pnp3214.len_le_vc
