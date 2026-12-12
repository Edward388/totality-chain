/-
  T330 piece 682. found/Pnp682 -- appending wires that read only earlier wires (route (a)-3, step
  (a3-1): the layers of the circuit for a layered machine, toward P_RM inside P/poly).

  ReadsLt n g says the formula g reads only inputs and wires below n. Its value depends only on
  those wires (ev_ext). If every formula of G reads only the wires of vs, then after running G on
  top of vs, the new wire vs.length + i holds the i-th formula of G evaluated on vs (accC_read).
  So a layer of the circuit computes, wire by wire, the formulas of the layer on the previous
  layer.
    * ReadsLt, nthG; reads_mono, ev_ext, rdW_last, nth_reads, e1, accC_read.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp679

namespace Found.Pnp682

open Found.Pnp314 (FmV evV)
open Found.Pnp650 (len_app)
open Found.Pnp679 (Circ rdW rdV accC nthW_app nth_evalC)

/-- The formula reads only inputs and wires below n. -/
def ReadsLt (n : Nat) : FmV (Sum Nat Nat) -> Prop
  | .var (.inl _) => True
  | .var (.inr w) => w < n
  | .cst _ => True
  | .neg f => ReadsLt n f
  | .and f g => ReadsLt n f /\ ReadsLt n g
  | .or f g => ReadsLt n f /\ ReadsLt n g

/-- The i-th wire formula. -/
def nthG : Circ -> Nat -> FmV (Sum Nat Nat)
  | [], _ => .cst false
  | g :: _, 0 => g
  | _ :: G, i + 1 => nthG G i

theorem reads_mono (n n' : Nat) (hn : n <= n') : forall g, ReadsLt n g -> ReadsLt n' g
  | .var (.inl _), _ => True.intro
  | .var (.inr _), h => Nat.lt_of_lt_of_le h hn
  | .cst _, _ => True.intro
  | .neg f, h => reads_mono n n' hn f h
  | .and f g, h => And.intro (reads_mono n n' hn f h.1) (reads_mono n n' hn g h.2)
  | .or f g, h => And.intro (reads_mono n n' hn f h.1) (reads_mono n n' hn g h.2)

theorem ev_ext (x : Nat -> Bool) (n : Nat) (vs ws : List Bool) (hv : forall w, w < n -> rdW vs w = rdW ws w) :
    forall g, ReadsLt n g -> evV (rdV x vs) g = evV (rdV x ws) g
  | .var (.inl _), _ => rfl
  | .var (.inr w), h => hv w h
  | .cst _, _ => rfl
  | .neg f, h => congrArg (fun b => !b) (ev_ext x n vs ws hv f h)
  | .and f g, h => by
    show (evV (rdV x vs) f && evV (rdV x vs) g) = (evV (rdV x ws) f && evV (rdV x ws) g)
    rw [ev_ext x n vs ws hv f h.1, ev_ext x n vs ws hv g h.2]
  | .or f g, h => by
    show (evV (rdV x vs) f || evV (rdV x vs) g) = (evV (rdV x ws) f || evV (rdV x ws) g)
    rw [ev_ext x n vs ws hv f h.1, ev_ext x n vs ws hv g h.2]

theorem rdW_last : forall (vs : List Bool) (v : Bool), rdW (vs ++ [v]) vs.length = v
  | [], _ => rfl
  | _ :: vs, v => rdW_last vs v

theorem nth_reads (n : Nat) : forall (G : Circ) (i : Nat), i < G.length -> (forall g, g ∈ G -> ReadsLt n g) ->
    ReadsLt n (nthG G i)
  | [], i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | g :: _, 0, _, h => h g (List.Mem.head _)
  | g :: G, i + 1, hi, h => nth_reads n G i (Nat.lt_of_succ_lt_succ hi) (fun g' hg' => h g' (List.Mem.tail g hg'))

theorem e1 (a i : Nat) : a + (i + 1) = a + 1 + i := by
  rw [Nat.add_assoc, Nat.add_comm i 1]

/-- The new wire vs.length + i holds the i-th formula evaluated on vs. -/
theorem accC_read (x : Nat -> Bool) : forall (G : Circ) (vs : List Bool), (forall g, g ∈ G -> ReadsLt vs.length g) ->
    forall i, i < G.length -> rdW (accC x vs G) (vs.length + i) = evV (rdV x vs) (nthG G i)
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | g :: G, vs, hr, 0, _ => by
    show rdW (accC x (vs ++ [evV (rdV x vs) g]) G) (vs.length + 0) = evV (rdV x vs) g
    have hl : vs.length + 0 < (vs ++ [evV (rdV x vs) g]).length := by
      rw [len_app]; exact Nat.lt_succ_self _
    rw [nth_evalC x _ G _ hl]
    exact rdW_last vs _
  | g :: G, vs, hr, i + 1, hi => by
    show rdW (accC x (vs ++ [evV (rdV x vs) g]) G) (vs.length + (i + 1)) = evV (rdV x vs) (nthG G i)
    have hlen : (vs ++ [evV (rdV x vs) g]).length = vs.length + 1 := len_app vs _
    have hr' : forall g', g' ∈ G -> ReadsLt (vs ++ [evV (rdV x vs) g]).length g' := fun g' hg' => by
      rw [hlen]
      exact reads_mono vs.length (vs.length + 1) (Nat.le_succ _) g' (hr g' (List.Mem.tail g hg'))
    have ih := accC_read x G (vs ++ [evV (rdV x vs) g]) hr' i (Nat.lt_of_succ_lt_succ hi)
    rw [hlen] at ih
    rw [e1, ih]
    have hgi : ReadsLt vs.length (nthG G i) := nth_reads vs.length G i (Nat.lt_of_succ_lt_succ hi) (fun g' hg' => hr g' (List.Mem.tail g hg'))
    exact (ev_ext x vs.length vs (vs ++ [evV (rdV x vs) g]) (fun w hw => (nthW_app vs _ w hw).symm) (nthG G i) hgi).symm

end Found.Pnp682

#print axioms Found.Pnp682.reads_mono
#print axioms Found.Pnp682.ev_ext
#print axioms Found.Pnp682.rdW_last
#print axioms Found.Pnp682.nth_reads
#print axioms Found.Pnp682.e1
#print axioms Found.Pnp682.accC_read
