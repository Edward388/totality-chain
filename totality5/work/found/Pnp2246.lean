/-
  T330 piece 2246. found/Pnp2246 -- the Boolean-value test of a reader (gap reduction, window 5 side).

  Bt Q z = Q z (1 - Q z) has degree at most 2 d in every coordinate when Q has degree at most d (per_Bt).
  Over an integral domain with 1 distinct from 0: if Bt Q vanishes on the Boolean cube, Q takes only the
  values 0 and 1 there (bt_bool), and the computed table tbQ z = deq (Q z - 1) satisfies
  Q (embB z) = embB (tbQ z) (tbQ_ok). So after this test the clause family read through Q equals the family
  of the Boolean table tbQ at Boolean indices (Pnp2245, famG_cube). The honest reader, the multilinear
  extension of a Boolean table, passes: Bt vanishes on the cube (bt_mle).
    * Bt, per_Bt, bt_bool, tbQ, tbQ_ok, bt_emb, bt_mle.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2245

namespace Found.Pnp2246

set_option autoImplicit false

open DetChain
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR mle_bool)
open Found.Pnp2233 (PerVar)
open Found.Pnp2234 (per_mul)
open Found.Pnp2236 (per_omf)

variable {R : Type} (K : CRing R)

/-- The Boolean-value test polynomial. -/
def Bt (Q : List R -> R) (z : List R) : R := K.mul (Q z) (K.add K.one (K.neg (Q z)))

theorem per_Bt (d m : Nat) (Q : List R -> R) (h : PerVar K d m Q) : PerVar K (d + d) m (Bt K Q) :=
  per_mul K d d m _ _ h (per_omf K d m Q h)

theorem bt_bool (hK : NoZD K) (a : R) (h : K.mul a (K.add K.one (K.neg a)) = K.zero) : a = K.zero \/ a = K.one := by
  cases hK _ _ h with
  | inl z => exact Or.inl z
  | inr z => exact Or.inr (Found.Pnp2228.sub_zero_eq K K.one a z).symm

/-- The table read off a Boolean-valued reader. -/
def tbQ (deq : R -> Bool) (Q : List R -> R) (z : List Bool) : Bool := deq (K.add (Q (z.map (embB K))) (K.neg K.one))

theorem tbQ_ok (hK : NoZD K) (h10 : Not (K.one = K.zero)) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (Q : List R -> R) (z : List Bool) (hz : Bt K Q (z.map (embB K)) = K.zero) :
    Q (z.map (embB K)) = embB K (tbQ K deq Q z) := by
  unfold tbQ
  cases bt_bool K hK _ hz with
  | inl e =>
    have hf : deq (K.add (Q (z.map (embB K))) (K.neg K.one)) = false := by
      cases hq : deq (K.add (Q (z.map (embB K))) (K.neg K.one)) with
      | false => rfl
      | true =>
        have e2 := (hdeq _).1 hq
        rw [e] at e2
        have e3 : K.zero = K.one := Found.Pnp2228.sub_zero_eq K K.zero K.one e2
        exact absurd e3.symm h10
    rw [hf, e]
    rfl
  | inr e =>
    have ht : deq (K.add (Q (z.map (embB K))) (K.neg K.one)) = true := by
      rw [e, K.add_neg]
      exact (hdeq K.zero).2 rfl
    rw [ht, e]
    rfl

theorem bt_emb (b : Bool) : K.mul (embB K b) (K.add K.one (K.neg (embB K b))) = K.zero := by
  cases b with
  | true =>
    show K.mul K.one (K.add K.one (K.neg K.one)) = K.zero
    lib_ring
  | false =>
    show K.mul K.zero (K.add K.one (K.neg K.zero)) = K.zero
    lib_ring

/-- The multilinear extension of a Boolean table passes the test. -/
theorem bt_mle (L : Nat) (tb : List Bool -> Bool) (z : List Bool) (hz : z.length = L) :
    Bt K (mleR K L (fun u => embB K (tb u))) (z.map (embB K)) = K.zero := by
  unfold Bt
  rw [mle_bool K L _ z hz]
  exact bt_emb K (tb z)

end Found.Pnp2246

#print axioms Found.Pnp2246.Bt
#print axioms Found.Pnp2246.per_Bt
#print axioms Found.Pnp2246.bt_bool
#print axioms Found.Pnp2246.tbQ
#print axioms Found.Pnp2246.tbQ_ok
#print axioms Found.Pnp2246.bt_emb
#print axioms Found.Pnp2246.bt_mle
