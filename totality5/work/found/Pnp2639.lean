/-
  T330 piece 2639. found/Pnp2639 -- W53s attack (a), step a5: depth-2 MOD_6 circuits with small bottom support.
  A depth-2 circuit for AND_N with top MOD_6 accepting {0} and t period-6 gates whose supports (positions with weight
  not 0 mod 6) have at most d variables. Start from all N variables free: the potential is at most t C(d, k+1)
  (phi_start, cN monotone in its first argument). If t C(d, k+1) (m)_T < (m + k + 1)_T with N = m + k + T, the greedy
  restriction (Pnp2631) leaves m + k free variables with every gate keeping at most k of them, and if moreover
  ((5k+2) + (5k+2)) 2^(5k+1) < s and (5k+1) s <= m + k, Pnp2637.w53a_core gives a contradiction (w53a_main).
    * cN_mono, cN_mono_le, supp, sc_le, phi_le, fc_all, mem_map6, len_map6, w53a_main.
  CIC dependence: none.
-/
import found.Pnp2637
namespace Found.Pnp2639
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2625 (cN cntF sc fc)
open Found.Pnp2628 (PhiL)
open Found.Pnp2631 (prodA greedy_small)
open Found.Pnp2633 (mem6)

theorem cN_mono : forall s k : Nat, cN s k ≤ cN (s + 1) k
  | s, 0 => by rw [Found.Pnp2625.cN_zero, Found.Pnp2625.cN_zero]; exact Nat.le_refl 1
  | 0, k + 1 => by rw [Found.Pnp2625.cN_0succ]; exact Nat.zero_le _
  | s + 1, k + 1 => Nat.le_add_left _ _

theorem cN_mono_le (k : Nat) : forall s s' : Nat, s ≤ s' -> cN s k ≤ cN s' k := by
  intro s s' h
  obtain ⟨j, hj⟩ := Found.Pnp765.le_ex _ _ h
  rw [hj]
  clear hj h
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ih (cN_mono (s + j) k)

/-- The support size of a gate below N: positions with weight not 0 mod 6. -/
def supp (a : Nat -> Nat) (N : Nat) : Nat := cntF (mem6 a) N

theorem sc_le (fr mem : Nat -> Bool) : forall N, sc fr mem N ≤ cntF mem N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    show cntF (fun v => fr v && mem v) N + cond (fr N && mem N) 1 0 ≤ cntF mem N + cond (mem N) 1 0
    refine Nat.add_le_add (sc_le fr mem N) ?_
    cases fr N <;> cases mem N <;> (first | exact Nat.le_refl _ | exact Nat.zero_le _)

theorem phi_le (fr : Nat -> Bool) (N k d : Nat) : forall gs : List Gate, (forall g, List.Mem g gs -> supp g.1 N ≤ d) ->
    PhiL fr N k (gs.map (fun g => mem6 g.1)) ≤ gs.length * cN d k
  | [], _ => Nat.zero_le _
  | g :: gs, h => by
    show cN (sc fr (mem6 g.1) N) k + PhiL fr N k (gs.map (fun g => mem6 g.1)) ≤ (gs.length + 1) * cN d k
    have e : (gs.length + 1) * cN d k = cN d k + gs.length * cN d k := by lib_nat
    rw [e]
    exact Nat.add_le_add (cN_mono_le k _ _ (Nat.le_trans (sc_le fr (mem6 g.1) N) (h g (.head _))))
      (phi_le fr N k d gs (fun g' hg => h g' (.tail _ hg)))

theorem fc_all : forall N, fc (fun _ => true) N = N
  | 0 => rfl
  | N + 1 => congrArg (fun q => q + 1) (fc_all N)

theorem mem_map6 : forall (gs : List Gate) (g : Gate), List.Mem g gs -> List.Mem (mem6 g.1) (gs.map (fun g => mem6 g.1))
  | _ :: _, _, .head _ => .head _
  | _ :: gs, g, .tail _ h => .tail _ (mem_map6 gs g h)

theorem len_map6 : forall gs : List Gate, (gs.map (fun g => mem6 g.1)).length = gs.length
  | [] => rfl
  | _ :: gs => congrArg (fun q => q + 1) (len_map6 gs)

/-- **Depth-2 MOD_6 with bottom support at most d does not compute AND_N.** -/
theorem w53a_main (m k T d s c : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + Found.Pnp2589.cnt (m + k + T) x gs)) 0 = LibAccDagAnd.andB x (m + k + T))
    (hd : forall g, List.Mem g gs -> supp g.1 (m + k + T) ≤ d)
    (hT : gs.length * cN d (k + 1) * prodA m T < prodA (m + k + 1) T)
    (hs : ((5 * k + 2) + (5 * k + 2)) * 2 ^ (5 * k + 1) < s) (hn : (5 * k + 1) * s ≤ m + k) : False := by
  have hphi : PhiL (fun _ => true) (m + k + T) (k + 1) (gs.map (fun g => mem6 g.1)) * prodA m T < prodA (m + k + 1) T :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (phi_le _ _ _ d gs hd)) hT
  obtain ⟨fr', _, hc', hsm⟩ := greedy_small (m + k + T) k m T (gs.map (fun g => mem6 g.1)) (fun _ => true)
    (fc_all _) hphi
  exact Found.Pnp2637.w53a_core (m + k + T) c k s gs hp hC fr' (fun g hg => hsm _ (mem_map6 gs g hg)) hs (by rw [hc']; exact hn)

end Found.Pnp2639

#print axioms Found.Pnp2639.cN_mono
#print axioms Found.Pnp2639.cN_mono_le
#print axioms Found.Pnp2639.sc_le
#print axioms Found.Pnp2639.phi_le
#print axioms Found.Pnp2639.fc_all
#print axioms Found.Pnp2639.mem_map6
#print axioms Found.Pnp2639.len_map6
#print axioms Found.Pnp2639.w53a_main
