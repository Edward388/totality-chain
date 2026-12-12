/-
  T330 piece 764. found/Pnp764 -- linear polynomial expressions (route (a)-2, step (viii): the time
  accounting of PPST is at linear scale, so the closure tools must keep bounds linear).

  SLin e: e is built from x and constants by addition and by multiplication with a constant on
  either side by an expression without x (Cst). These are closed under substitution (slin_comp), and the bound of a composite of
  two staged computations (Owf185.comp_comp: cf + ch o (cf + x)), the evaluator cost Pnp42.ecP
  and the step bound Owf446.spE of a staged program with a linear fuel bound are linear
  (slin_ecP, slin_spE). Every linear expression is at most a n + c for constants a, c
  (slin_bound).
    * Cst, SLin; cst_comp, cst_ecP, cst_val, slin_cst, slin_comp, slin_compB, slin_ecP, slin_spE,
      rearr, slin_bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf446

namespace Found.Pnp764

open Found.Pnp3 (PE pe comp)

/-- Expressions without the variable. -/
inductive Cst : PE -> Prop where
  | c (k : Nat) : Cst (.c k)
  | add {p q : PE} : Cst p -> Cst q -> Cst (.add p q)
  | mul {p q : PE} : Cst p -> Cst q -> Cst (.mul p q)

inductive SLin : PE -> Prop where
  | x : SLin .x
  | c (k : Nat) : SLin (.c k)
  | add {p q : PE} : SLin p -> SLin q -> SLin (.add p q)
  | mulL {q p : PE} : Cst q -> SLin p -> SLin (.mul q p)
  | mulR {p q : PE} : SLin p -> Cst q -> SLin (.mul p q)

theorem cst_comp (f : PE) : forall {e : PE}, Cst e -> Cst (comp e f)
  | _, .c k => .c k
  | _, .add hp hq => .add (cst_comp f hp) (cst_comp f hq)
  | _, .mul hp hq => .mul (cst_comp f hp) (cst_comp f hq)

theorem cst_ecP : forall {e : PE}, Cst e -> Cst (Found.Pnp42.ecP e)
  | _, .c k => .c k
  | _, .add hp hq => .add (cst_ecP hp) (cst_ecP hq)
  | _, .mul hp hq => .add (cst_ecP hp) (.add (.mul hp (.add (cst_ecP hq) (.c 2))) (.c 1))

theorem cst_val : forall {e : PE}, Cst e -> Exists fun k => forall n, pe e n = k
  | _, .c k => ⟨k, fun _ => rfl⟩
  | _, .add hp hq =>
    match cst_val hp, cst_val hq with
    | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun n => by
        show pe _ n + pe _ n = a + b
        rw [ha n, hb n]⟩
  | _, .mul hp hq =>
    match cst_val hp, cst_val hq with
    | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a * b, fun n => by
        show pe _ n * pe _ n = a * b
        rw [ha n, hb n]⟩

theorem slin_cst : forall {e : PE}, Cst e -> SLin e
  | _, .c k => .c k
  | _, .add hp hq => .add (slin_cst hp) (slin_cst hq)
  | _, .mul hp hq => .mulL hp (slin_cst hq)

theorem slin_comp (f : PE) (hf : SLin f) : forall {e : PE}, SLin e -> SLin (comp e f)
  | _, .x => hf
  | _, .c k => .c k
  | _, .add hp hq => .add (slin_comp f hf hp) (slin_comp f hf hq)
  | _, .mulL hq hp => .mulL (cst_comp f hq) (slin_comp f hf hp)
  | _, .mulR hp hq => .mulR (slin_comp f hf hp) (cst_comp f hq)

/-- The bound of a composite of two linear staged computations is linear. -/
theorem slin_compB (cf ch : PE) (hf : SLin cf) (hh : SLin ch) : SLin (.add cf (comp ch (.add cf .x))) :=
  .add hf (slin_comp _ (.add hf .x) hh)

theorem slin_ecP : forall {e : PE}, SLin e -> SLin (Found.Pnp42.ecP e)
  | _, .x => .add (.add (.mulL (.c 4) .x) (.c 1)) (.add (.mulL (.c 3) .x) (.c 1))
  | _, .c k => .c k
  | _, .add hp hq => .add (slin_ecP hp) (slin_ecP hq)
  | _, .mulL hq hp => .add (slin_cst (cst_ecP hq)) (.add (.mulL hq (.add (slin_ecP hp) (.c 2))) (.c 1))
  | _, .mulR hp hq => .add (slin_ecP hp) (.add (.mulR hp (.add (cst_ecP hq) (.c 2))) (.c 1))

theorem slin_spE (k : Nat) (e : PE) (he : SLin e) : SLin (Found.Owf446.spE k e) :=
  .add (.add (.mulL (.c 14) .x) (.c 5))
    (.add (.add (.add (.add (.mulL (.c 4) .x) (.c 2)) (.mulL (.c k) (slin_ecP he))) (.add (.mulL (.c 3) .x) (.c 1)))
      (.mulL (.c k) (.add (.mulL (.c 8) he) (.c 3))))

theorem rearr (A B C D : Nat) : A + B + (C + D) = A + C + (B + D) := by
  rw [Nat.add_assoc, Nat.add_assoc, <- Nat.add_assoc B, Nat.add_comm B C, Nat.add_assoc C]

theorem slin_bound : forall {e : PE}, SLin e -> Exists fun a => Exists fun c => forall n, pe e n <= a * n + c
  | _, .x => ⟨1, 0, fun n => Nat.le_of_eq (Nat.one_mul n).symm⟩
  | _, .c k => ⟨0, k, fun n => Nat.le_of_eq (by rw [Nat.zero_mul, Nat.zero_add]; rfl)⟩
  | _, .add hp hq =>
    match slin_bound hp, slin_bound hq with
    | ⟨a1, c1, h1⟩, ⟨a2, c2, h2⟩ => ⟨a1 + a2, c1 + c2, fun n => by
        refine Nat.le_trans (Nat.add_le_add (h1 n) (h2 n)) (Nat.le_of_eq ?_)
        rw [rearr, Found.Pnp98.add_mul']⟩
  | _, .mulL hq hp =>
    match cst_val hq, slin_bound hp with
    | ⟨k, hk⟩, ⟨a1, c1, h1⟩ => ⟨k * a1, k * c1, fun n => by
        show pe _ n * pe _ n <= _
        rw [hk n]
        refine Nat.le_trans (Nat.mul_le_mul_left k (h1 n)) (Nat.le_of_eq ?_)
        rw [Found.Pnp98.mul_add', Found.Owf10.mul_assoc']⟩
  | _, .mulR hp hq =>
    match cst_val hq, slin_bound hp with
    | ⟨k, hk⟩, ⟨a1, c1, h1⟩ => ⟨k * a1, k * c1, fun n => by
        show pe _ n * pe _ n <= _
        rw [hk n, Nat.mul_comm _ k]
        refine Nat.le_trans (Nat.mul_le_mul_left k (h1 n)) (Nat.le_of_eq ?_)
        rw [Found.Pnp98.mul_add', Found.Owf10.mul_assoc']⟩

end Found.Pnp764

#print axioms Found.Pnp764.cst_comp
#print axioms Found.Pnp764.cst_ecP
#print axioms Found.Pnp764.cst_val
#print axioms Found.Pnp764.slin_cst
#print axioms Found.Pnp764.slin_comp
#print axioms Found.Pnp764.cst_comp
#print axioms Found.Pnp764.cst_ecP
#print axioms Found.Pnp764.cst_val
#print axioms Found.Pnp764.slin_cst
#print axioms Found.Pnp764.slin_compB
#print axioms Found.Pnp764.slin_ecP
#print axioms Found.Pnp764.slin_spE
#print axioms Found.Pnp764.rearr
#print axioms Found.Pnp764.slin_bound
