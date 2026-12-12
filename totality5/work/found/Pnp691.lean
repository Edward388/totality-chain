/-
  T330 piece 691. found/Pnp691 -- running one layer of the circuit computes one step of the layered
  machine (route (a)-3, step (a3-1)).

  If the wires o + j * k + b of vs hold the configuration C (cells j <= W, bits b < k) and vs has
  o + (W + 1) * k wires, then running layerC (Pnp688) on top of vs puts layer C j b (= one step of
  the local machine, Pnp314.layer_ok) on the new wire vs.length + j * k + b (layer_eval). Stacking T
  layers gives the T-step run as a circuit of size T times the layer size.
    * ev_vars, mem_row, mem_layer, reads_fw, layer_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp688

namespace Found.Pnp691

open Found.Pnp10 (Conf)
open Found.Pnp314 (FmV evV LF layer)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp679 (Circ rdW rdV accC)
open Found.Pnp682 (ReadsLt accC_read)
open Found.Pnp685 (renF VarsP ev_renF vars_LF reads_renF)
open Found.Pnp688 (fw rowC layerC len_layer nth_layer mul_lt)

/-- Two assignments that agree on the variables of F give F the same value. -/
theorem ev_vars {A : Type} (P : A -> Prop) (a a' : A -> Bool) (h : forall v, P v -> a v = a' v) :
    forall F : FmV A, VarsP P F -> evV a F = evV a' F
  | .var v, hv => h v hv
  | .cst _, _ => rfl
  | .neg f, hv => congrArg (fun b => !b) (ev_vars P a a' h f hv)
  | .and f g, hv => by
    show (evV a f && evV a g) = (evV a' f && evV a' g)
    rw [ev_vars P a a' h f hv.1, ev_vars P a a' h g hv.2]
  | .or f g, hv => by
    show (evV a f || evV a g) = (evV a' f || evV a' g)
    rw [ev_vars P a a' h f hv.1, ev_vars P a a' h g hv.2]

theorem mem_row (delta : List Bool -> Nat -> Bool) (k W o j : Nat) : forall (n : Nat) (g : FmV (Sum Nat Nat)),
    g ∈ rowC delta k W o j n -> Exists fun b => b < n /\ g = fw delta k W o j b
  | 0, _, h => nomatch h
  | n + 1, g, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨b, hb, e⟩ := mem_row delta k W o j n g h1
      exact ⟨b, Nat.lt_succ_of_lt hb, e⟩
    | inr h2 =>
      cases h2 with
      | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
      | tail _ h3 => exact nomatch h3

theorem mem_layer (delta : List Bool -> Nat -> Bool) (k W o : Nat) : forall (J : Nat) (g : FmV (Sum Nat Nat)),
    g ∈ layerC delta k W o J -> Exists fun j => j < J /\ Exists fun b => b < k /\ g = fw delta k W o j b
  | 0, _, h => nomatch h
  | J + 1, g, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨j, hj, r⟩ := mem_layer delta k W o J g h1
      exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
    | inr h2 =>
      obtain ⟨b, hb, e⟩ := mem_row delta k W o J k g h2
      exact ⟨J, Nat.lt_succ_self J, b, hb, e⟩

/-- A renamed layer formula reads only the previous layer. -/
theorem reads_fw (delta : List Bool -> Nat -> Bool) (k W o j b : Nat) (hj : j <= W) :
    ReadsLt (o + (W + 1) * k) (fw delta k W o j b) := by
  apply reads_renF (fun p : Nat × Nat => p.1 <= W /\ p.2 < k) _ _ _ (LF delta k W j b) (vars_LF delta k W j b hj)
  intro p hp
  show o + p.1 * k + p.2 < o + (W + 1) * k
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left (mul_lt p.1 (W + 1) k p.2 (Nat.lt_succ_of_le hp.1) hp.2) o

/-- One layer of the circuit is one step of the layered machine. -/
theorem layer_eval (delta : List Bool -> Nat -> Bool) (k W o : Nat) (x : Nat -> Bool) (vs : List Bool) (C : Conf)
    (hv : vs.length = o + (W + 1) * k)
    (hC : forall j b, j <= W -> b < k -> rdW vs (o + j * k + b) = C j b) (j b : Nat) (hj : j <= W) (hb : b < k) :
    rdW (accC x vs (layerC delta k W o (W + 1))) (vs.length + (j * k + b)) = layer delta k W C j b := by
  have hr : forall g, g ∈ layerC delta k W o (W + 1) -> ReadsLt vs.length g := fun g hg => by
    obtain ⟨j', hj', b', _, e⟩ := mem_layer delta k W o (W + 1) g hg
    rw [e, hv]
    exact reads_fw delta k W o j' b' (Nat.le_of_lt_succ hj')
  have hlt : j * k + b < (layerC delta k W o (W + 1)).length := by
    rw [len_layer]; exact mul_lt j (W + 1) k b (Nat.lt_succ_of_le hj) hb
  rw [accC_read x _ vs hr _ hlt, nth_layer delta k W o (W + 1) j b (Nat.lt_succ_of_le hj) hb]
  show evV (rdV x vs) (renF (fun p : Nat × Nat => Sum.inr (o + p.1 * k + p.2)) (LF delta k W j b)) =
    evV (fun p => C p.1 p.2) (LF delta k W j b)
  rw [ev_renF]
  exact ev_vars (fun p : Nat × Nat => p.1 <= W /\ p.2 < k) _ _ (fun p hp => hC p.1 p.2 hp.1 hp.2)
    (LF delta k W j b) (vars_LF delta k W j b hj)

end Found.Pnp691

#print axioms Found.Pnp691.ev_vars
#print axioms Found.Pnp691.mem_row
#print axioms Found.Pnp691.mem_layer
#print axioms Found.Pnp691.reads_fw
#print axioms Found.Pnp691.layer_eval
