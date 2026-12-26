/-
  T330 piece 2834. found/Pnp2834 -- H67 path (i), piece K6f-23f6e1: the records of the rounds and the context length.
  t rounds of the value-wire round circuit (Pnp2743.iterC) append one point record per round, and every record holds
  n + 1 wires (iter_recs). So after t0 rounds from no records there are exactly t0 records, and the context formulas
  read from them have length qlen n t0 = 2 t0 + 2 + t0 (4 n + 12) (ctx_len, from Pnp2736.len_QV). This is the |EQ|
  of the size formula full_size (Pnp2833): the query length pLen n L |EQ| of the search is a polynomial in n, L, t0.
    * iter_recs, ctx_len.
  CIC dependence: none.
-/
import found.Pnp2833
namespace Found.Pnp2834
set_option autoImplicit false
open Found.Pnp679 (Circ)
open Found.Pnp2696 (QF)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M : Nat) (y1 : List Bool) (ys : List (List Bool))

/-- **Each round appends one record of n + 1 wires.** -/
theorem iter_recs : forall (t : Nat) (C : Circ) (Ws : List (Prod (List Nat) Nat)), (forall p, List.Mem p Ws -> p.1.length = n + 1) ->
    (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t C Ws).2.length = Ws.length + t /\
      forall p, List.Mem p (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t C Ws).2 -> p.1.length = n + 1
  | 0, _, _, hWs => ⟨rfl, hWs⟩
  | t + 1, C, Ws, hWs => by
    have hWs' : forall p, List.Mem p (Ws ++ [(Found.Pnp2711.rngC (Found.Pnp2741.roundC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length)
        g hh M C y1 ys).length (Found.Pnp2654.zs (n + 1)), (Found.Pnp2741.roundC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length)
        g hh M C y1 ys).length + (n + 1))]) -> p.1.length = n + 1 := by
      intro p hp
      cases Found.Pnp2691.mem_app_inv _ _ _ hp with
      | inl h => exact hWs p h
      | inr h =>
        cases h with
        | head => exact (Found.Pnp2711.len_rngC _ _).trans (Found.Pnp2722.len_zs (n + 1))
        | tail _ h' => exact nomatch h'
    have ih := iter_recs t (Found.Pnp2743.roundP n L l f Cf base g hh M y1 ys C Ws) _ hWs'
    refine ⟨?_, ih.2⟩
    show (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t (Found.Pnp2743.roundP n L l f Cf base g hh M y1 ys C Ws) _).2.length = Ws.length + (t + 1)
    rw [ih.1, Found.Pnp2726.len_app1, Nat.add_assoc, Nat.add_comm 1 t]

/-- **After t0 rounds the context formulas have length qlen n t0.** -/
theorem ctx_len (t0 : Nat) (C0 : Circ) :
    (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)).length = Found.Pnp2684.qlen n t0 := by
  have h := iter_recs n L l f Cf base g hh M y1 ys t0 C0 [] (fun _ h => nomatch h)
  rw [Found.Pnp2736.len_QV n _ h.2, h.1]
  exact congrArg (Found.Pnp2684.qlen n) (Nat.zero_add t0)
end

end Found.Pnp2834

#print axioms Found.Pnp2834.iter_recs
#print axioms Found.Pnp2834.ctx_len
