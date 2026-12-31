/-
  T330 piece 3378. found/Pnp3378 -- chain 3, step 18t-11h-20n: the number of slots of the relative compiler.
  compRF of Pnp3332 compiles a formula into relative slots: nothing for a variable, one main slot for an AND or OR gate,
  and for a MOD gate m one piece per entry of the certificate fac m plus a main slot. So when every MOD gate m of f has
  at most A certificate entries (ModsOK), f has at most szA f (A + 1) slots (len_compRF), and the same holds for lists
  (len_compRL). This is the first part of the stack invariant for the value bound of the compiler term crT.
    * len_piecesR, len_compRF, len_compRL.
  CIC dependence: none.
-/
import found.Pnp3332
import found.Pnp2467
import found.Pnp98
namespace Found.Pnp3378
set_option autoImplicit false
open Found.Pnp815 (AF AFL szA szL)
open Found.Pnp3332 (compRF compRL piecesR)
open Found.Pnp2467 (len_app)
open LibAccPrimeList (ModsOK ModsOKL)

theorem len_piecesR (R : Nat) (ps : List Nat) (h : Nat) (ws : List Found.Pnp3332.WR) :
    forall ks : List (Nat × Nat), (piecesR R ps h ws ks).length = ks.length
  | [] => rfl
  | _ :: ks => congrArg Nat.succ (len_piecesR R ps h ws ks)

section
variable (R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat)) (A : Nat)

mutual
/-- **the relative compiler makes at most szA f (A + 1) slots.** -/
theorem len_compRF : forall f : AF, ModsOK (fun m => (fac m).length <= A) f -> (compRF R ps fac f).1.length <= szA f * (A + 1)
  | .var _, _ => Nat.zero_le _
  | .neg f, h => Nat.le_trans (len_compRF f h) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | .andG l, h => by
    show ((compRL R ps fac l).1 ++ _).length <= (szL l + 1) * (A + 1)
    rw [len_app, Nat.succ_mul]
    exact Nat.add_le_add (len_compRL l h) (Nat.succ_le_succ (Nat.zero_le A))
  | .orG l, h => by
    show ((compRL R ps fac l).1 ++ _).length <= (szL l + 1) * (A + 1)
    rw [len_app, Nat.succ_mul]
    exact Nat.add_le_add (len_compRL l h) (Nat.succ_le_succ (Nat.zero_le A))
  | .modG m l, h => by
    show ((compRL R ps fac l).1 ++ (piecesR R ps (Found.Pnp815.dpL l + 1) (compRL R ps fac l).2 (fac m) ++ _)).length <=
      (szL l + 1) * (A + 1)
    rw [len_app, len_app, len_piecesR, Nat.succ_mul]
    exact Nat.add_le_add (len_compRL l h.2) (Nat.succ_le_succ h.1)
theorem len_compRL : forall l : AFL, ModsOKL (fun m => (fac m).length <= A) l -> (compRL R ps fac l).1.length <= szL l * (A + 1)
  | .nil, _ => Nat.zero_le _
  | .cons f l, h => by
    show ((compRF R ps fac f).1 ++ (compRL R ps fac l).1.map _).length <= (szA f + szL l) * (A + 1)
    rw [len_app, Found.Pnp3088.map_len, Found.Pnp98.add_mul']
    exact Nat.add_le_add (len_compRF f h.1) (len_compRL l h.2)
end
end

end Found.Pnp3378

#print axioms Found.Pnp3378.len_piecesR
#print axioms Found.Pnp3378.len_compRF
#print axioms Found.Pnp3378.len_compRL
