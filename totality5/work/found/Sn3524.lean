/-
  T330 generated piece Sn3524 (gen_seedless.py from found/Nc3524, seedless count of Pnp3613/Pnp3614). found/Sn3524 -- H67 route (i), near-linear decider, step 8f-4i: the loop states are within LmF.
  Every state of the round loop after j <= N rounds, itG stepH6 h2 (srcF k f) j (v0F ...), has length at most
  LmF (len_itGF, from Pnp3449 len_round and q_start); in particular the start state v0F (len_v0F, j = 0) and the final
  state (len_itGN, j = N). With lmaxF_le (Pnp3521) all three are at most 168 S^2 (len_loop_sq): the hypotheses xv0, xLm
  and xvN of dec_runK (Pnp3517) are discharged by one quadratic bound.
    * len_itGF, len_v0F, len_itGN, len_loop_sq.
  CIC dependence: none.
-/
import found.Sn3455
import found.Sn3521
import found.Sl3585
import found.Sn3449
import found.Pnp3614
namespace Found.Sn3524
set_option autoImplicit false
open Found.Sn3415 (itG)
open Found.Sn3455 (srcF IcF v0F LmF)

section
variable (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
  (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)

include h0 in
/-- **every loop state up to round N is within LmF.** -/
theorem len_itGF (N j : Nat) (hj : j <= N) :
    (itG Found.Sl3436.stepH6 Found.Sl3440.h2 (srcF k f) j (v0F n Lq l M hh g k P0)).length <=
      LmF n Lq l M hh g k P0.length N :=
  Found.Sn3449.len_round n Lq l M hh g f k P0 h0 j N hj _ (Found.Sn3449.q_start n Lq l M hh g f k P0 j)

include f h0 in
theorem len_v0F (N : Nat) : (v0F n Lq l M hh g k P0).length <= LmF n Lq l M hh g k P0.length N :=
  len_itGF n Lq l M hh g f k P0 h0 N 0 (Nat.zero_le N)

include h0 in
theorem len_itGN (N : Nat) :
    (itG Found.Sl3436.stepH6 Found.Sl3440.h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length <=
      LmF n Lq l M hh g k P0.length N :=
  len_itGF n Lq l M hh g f k P0 h0 N N (Nat.le_refl N)

include h0 in
/-- **the loop states and their bound are at most 168 S^2.** -/
theorem len_loop_sq (N S : Nat) (hS : 1 <= S) (hn : n <= S) (hL : Lq <= S) (hl : l <= S) (hhh : hh <= S)
    (hk : k <= S) (hI : IcF Lq l M g <= S) (hp : P0.length + N <= S) :
    LmF n Lq l M hh g k P0.length N <= 168 * (S * S) /\
    (v0F n Lq l M hh g k P0).length <= 168 * (S * S) /\
    (itG Found.Sl3436.stepH6 Found.Sl3440.h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length <= 168 * (S * S) :=
  have hb : LmF n Lq l M hh g k P0.length N <= 168 * (S * S) :=
    Found.Sn3521.lmaxF_le n Lq l hh k (IcF Lq l M g) P0.length N S hS hn hL hl hhh hk hI hp
  ⟨hb, Nat.le_trans (len_v0F n Lq l M hh g f k P0 h0 N) hb, Nat.le_trans (len_itGN n Lq l M hh g f k P0 h0 N) hb⟩
end

end Found.Sn3524

#print axioms Found.Sn3524.len_itGF
#print axioms Found.Sn3524.len_v0F
#print axioms Found.Sn3524.len_itGN
#print axioms Found.Sn3524.len_loop_sq
