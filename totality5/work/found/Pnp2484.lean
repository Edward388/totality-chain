/-
  T330 piece 2484. found/Pnp2484 -- W37 tool (z), step 3: juntas have few F_3 characters.
  Walls avoided: W46 (exact representation, no approximation). This is the cost bound for a bottom gate of any fan-in
  after a restriction leaves it depending on few variables.
  If f depends only on the variables of a list V (all below n), then emb o f is a sum of at most 4^|V| characters of
  the first n variables (junta), by Shannon expansion over V:
    emb (cond b u w) = (2 + pm b) u + (2 + 2 pm b) w   over F_3,
  with pm (y v) = chiF n (ind v) y.
    * beq_eq, beq_self, updv, upd_self, upd_same, emb_cond, emb_c, z_one, junta.
  CIC dependence: none.
-/
import found.Pnp2480
import lib.Semi
namespace Found.Pnp2484
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2468 (chiF emb pm ind chiF_ind)
open Found.Pnp2469 (E sumF scale sumF_app sumF_scale sumF_mulP len_scale chiE)
open Found.Pnp2467 (mulP len_mulP)
open LibAccMcsp (Mem)

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

theorem beq_self : forall a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

def updv (y : Nat -> Bool) (v : Nat) (b : Bool) (i : Nat) : Bool := cond (Nat.beq i v) b (y i)

theorem upd_self (y : Nat -> Bool) (v : Nat) (b : Bool) : updv y v b v = b := by
  show cond (Nat.beq v v) b (y v) = b
  rw [beq_self]; rfl

theorem upd_same (y : Nat -> Bool) (v i : Nat) : updv y v (y v) i = y i := by
  show cond (Nat.beq i v) (y v) (y i) = y i
  cases e : Nat.beq i v with
  | false => rfl
  | true => rw [beq_eq i v e]; rfl

theorem emb_cond (b : Bool) (u w : Z3) : (cond b u w) = zadd (zmul (zadd a2 (pm b)) u) (zmul (zadd a2 (zmul a2 (pm b))) w) := by
  cases b <;> cases u <;> cases w <;> rfl

theorem emb_c (b p q : Bool) : emb (cond b p q) = cond b (emb p) (emb q) := by cases b <;> rfl

theorem z_one (c : Z3) : zmul c a1 = c := by cases c <;> rfl

/-- **Juntas have at most 4^|V| characters.** -/
theorem junta (n : Nat) : forall (V : List Nat) (f : (Nat -> Bool) -> Bool), (forall v, Mem v V -> v < n) ->
    (forall y y' : Nat -> Bool, (forall v, Mem v V -> y v = y' v) -> f y = f y') ->
    Exists fun L : List (Prod Z3 (Nat -> Bool)) => L.length <= 4 ^ V.length /\ forall y, emb (f y) = sumF n L y
  | [], f, _, hf => ⟨[(emb (f (fun _ => false)), E)], Nat.le_refl 1, fun y => by
      show emb (f y) = zadd (zmul (emb (f (fun _ => false))) (chiF n E y)) a0
      rw [chiE, z_one, Found.Pnp2469.z_add0, hf y (fun _ => false) (fun v hv => nomatch hv)]⟩
  | v :: V, f, hn, hf => by
    have hv : v < n := hn v (Or.inl rfl)
    have hV : forall u, Mem u V -> u < n := fun u hu => hn u (Or.inr hu)
    have d1 : forall y y' : Nat -> Bool, (forall u, Mem u V -> y u = y' u) -> f (updv y v true) = f (updv y' v true) :=
      fun y y' h => hf _ _ (fun u hu => match hu with
        | Or.inl e => by rw [e, upd_self, upd_self]
        | Or.inr hu' => by
          show cond (Nat.beq u v) true (y u) = cond (Nat.beq u v) true (y' u)
          rw [h u hu'])
    have d0 : forall y y' : Nat -> Bool, (forall u, Mem u V -> y u = y' u) -> f (updv y v false) = f (updv y' v false) :=
      fun y y' h => hf _ _ (fun u hu => match hu with
        | Or.inl e => by rw [e, upd_self, upd_self]
        | Or.inr hu' => by
          show cond (Nat.beq u v) false (y u) = cond (Nat.beq u v) false (y' u)
          rw [h u hu'])
    match junta n V (fun y => f (updv y v true)) hV d1, junta n V (fun y => f (updv y v false)) hV d0 with
    | ⟨L1, l1, h1⟩, ⟨L0, l0, h0⟩ =>
      refine ⟨scale a2 L1 ++ (mulP (a1, ind v) L1 ++ (scale a2 L0 ++ mulP (a2, ind v) L0)), ?_, ?_⟩
      · rw [Found.Pnp2467.len_app, Found.Pnp2467.len_app, Found.Pnp2467.len_app, len_scale, len_mulP, len_scale, len_mulP]
        show L1.length + (L1.length + (L0.length + L0.length)) <= 4 ^ V.length * 4
        have e4 : 4 ^ V.length * 4 = 4 ^ V.length + (4 ^ V.length + (4 ^ V.length + 4 ^ V.length)) := by
          generalize 4 ^ V.length = a; lib_nat
        rw [e4]
        exact Nat.add_le_add l1 (Nat.add_le_add l1 (Nat.add_le_add l0 l0))
      · intro y
        have hy : f y = cond (y v) (f (updv y v true)) (f (updv y v false)) := by
          have q : f y = f (updv y v (y v)) := hf _ _ (fun u _ => (upd_same y v u).symm)
          rw [q]; cases y v <;> rfl
        rw [hy, sumF_app, sumF_app, sumF_app, sumF_scale, sumF_mulP, sumF_scale, sumF_mulP, ← h1 y, ← h0 y,
          chiF_ind n v y hv, emb_c]
        generalize emb (f (updv y v true)) = u
        generalize emb (f (updv y v false)) = w
        cases y v <;> cases u <;> cases w <;> rfl

end Found.Pnp2484

#print axioms Found.Pnp2484.beq_eq
#print axioms Found.Pnp2484.beq_self
#print axioms Found.Pnp2484.upd_self
#print axioms Found.Pnp2484.upd_same
#print axioms Found.Pnp2484.emb_cond
#print axioms Found.Pnp2484.emb_c
#print axioms Found.Pnp2484.z_one
#print axioms Found.Pnp2484.junta
