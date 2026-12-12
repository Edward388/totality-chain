/-
  T333 piece Mot64. found/Mot64 -- over a field, m + 1 columns with m rows are linearly dependent
  (toward: a vanishing determinant has a nonzero kernel vector, and the reverse direction of
  elimination).

  lc xs cs r is the row-r entry of sum x_j c_j; nz xs says some x_j is nonzero. Either every column
  has row-0 entry 0 (then all but the first, read from row 1 on, are m columns with m - 1 rows, and
  induction applies to them), or some column p has p(0) /= 0 (piv). In the second case every other
  column c is replaced by el p c = c - c(0) p(0)^{-1} p, whose row-0 entry is 0 (el_zero); a
  dependency y among the replaced columns read from row 1 gives the dependency
  (y, -(sum y_j c_j(0)) p(0)^{-1}) among the original columns (lc_el, lc_app). Hence any m + 1
  columns have a nonzero x with sum x_j c_j = 0 on rows < m (dep).
    * lc, nz, el; piv, lc_zero_row, lc_shc, lc_app, el_zero, lc_el, lc_el0, nz_ins, split_at, dep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot63

namespace Found.Mot64

open DetChain (add_zero' mul_zero zero_mul' right_distrib add_mid4 neg_mul_left)
open Found.Mot1 (Fld)

section
variable {R : Type} (F : Fld R)

/-- Row r of sum x_j c_j. -/
def lc : List R -> List (Nat -> R) -> Nat -> R
  | [], _, _ => F.zero
  | _ :: _, [], _ => F.zero
  | x :: xs, c :: cs, r => F.add (F.mul x (c r)) (lc xs cs r)

/-- Some coefficient is nonzero. -/
def nz : List R -> Prop
  | [] => False
  | x :: xs => (x = F.zero -> False) \/ nz xs

/-- Clear row 0 of c with the pivot column p. -/
def el (p c : Nat -> R) : Nat -> R := fun r => F.add (c r) (F.neg (F.mul (F.mul (c 0) (F.inv (p 0))) (p r)))

theorem piv : forall cs : List (Nat -> R), (forall c, c ∈ cs -> c 0 = F.zero) \/
    Exists fun P => Exists fun p => Exists fun Q => cs = P ++ p :: Q /\ (p 0 = F.zero -> False)
  | [] => Or.inl (fun _ h => nomatch h)
  | c :: cs => by
    cases e : F.beq (c 0) F.zero with
    | false =>
      refine Or.inr ⟨[], c, cs, rfl, fun h => ?_⟩
      have t := F.beq_iff_r _ _ h
      rw [e] at t
      nomatch t
    | true =>
      have h0 := F.beq_iff_l _ _ e
      cases piv cs with
      | inl h =>
        refine Or.inl (fun d hd => ?_)
        cases hd with
        | head => exact h0
        | tail _ h' => exact h d h'
      | inr h =>
        have ⟨P, p, Q, eq, hp⟩ := h
        refine Or.inr ⟨c :: P, p, Q, ?_, hp⟩
        rw [eq]
        rfl

theorem lc_zero_row : forall (xs : List R) (cs : List (Nat -> R)), (forall c, c ∈ cs -> c 0 = F.zero) -> lc F xs cs 0 = F.zero
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, c :: cs, h => by
    show F.add (F.mul x (c 0)) (lc F xs cs 0) = F.zero
    rw [h c (List.Mem.head _), mul_zero, F.zero_add, lc_zero_row xs cs (fun d hd => h d (List.Mem.tail _ hd))]

theorem lc_shc : forall (xs : List R) (cs : List (Nat -> R)) (r : Nat), lc F xs (cs.map DetN.shc) r = lc F xs cs (r + 1)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, c :: cs, r => by
    show F.add (F.mul x (c (r + 1))) (lc F xs (cs.map DetN.shc) r) = F.add (F.mul x (c (r + 1))) (lc F xs cs (r + 1))
    rw [lc_shc xs cs r]

theorem lc_app (b : List R) (Q : List (Nat -> R)) (r : Nat) : forall (a : List R) (P : List (Nat -> R)),
    a.length = P.length -> lc F (a ++ b) (P ++ Q) r = F.add (lc F a P r) (lc F b Q r)
  | [], [], _ => (F.zero_add _).symm
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, c :: P, h => by
    show F.add (F.mul x (c r)) (lc F (a ++ b) (P ++ Q) r) = F.add (F.add (F.mul x (c r)) (lc F a P r)) (lc F b Q r)
    rw [lc_app b Q r a P (Nat.succ.inj h), F.add_assoc]

theorem el_zero (p c : Nat -> R) (hp : p 0 = F.zero -> False) : el F p c 0 = F.zero := by
  show F.add (c 0) (F.neg (F.mul (F.mul (c 0) (F.inv (p 0))) (p 0))) = F.zero
  rw [F.mul_assoc, F.mul_comm (F.inv (p 0)) (p 0), F.mul_inv (p 0) hp, F.mul_comm, F.one_mul, F.add_neg]

theorem lc_el (p : Nat -> R) (r : Nat) : forall (ys : List R) (L : List (Nat -> R)),
    lc F ys (L.map (el F p)) r =
      F.add (lc F ys L r) (F.neg (F.mul (F.mul (lc F ys L 0) (F.inv (p 0))) (p r)))
  | [], _ => by
    show F.zero = F.add F.zero (F.neg (F.mul (F.mul F.zero (F.inv (p 0))) (p r)))
    rw [zero_mul', zero_mul', DetN.neg_zero', add_zero']
  | _ :: _, [] => by
    show F.zero = F.add F.zero (F.neg (F.mul (F.mul F.zero (F.inv (p 0))) (p r)))
    rw [zero_mul', zero_mul', DetN.neg_zero', add_zero']
  | y :: ys, c :: L => by
    show F.add (F.mul y (F.add (c r) (F.neg (F.mul (F.mul (c 0) (F.inv (p 0))) (p r))))) (lc F ys (L.map (el F p)) r) =
      F.add (F.add (F.mul y (c r)) (lc F ys L r))
        (F.neg (F.mul (F.mul (F.add (F.mul y (c 0)) (lc F ys L 0)) (F.inv (p 0))) (p r)))
    rw [lc_el p r ys L, F.distrib, DetN.mul_neg', right_distrib, right_distrib, DetN.neg_add',
      <- F.mul_assoc y (F.mul (c 0) (F.inv (p 0))) (p r), <- F.mul_assoc y (c 0) (F.inv (p 0))]
    exact add_mid4 _ _ _ _ _

theorem lc_el0 (p : Nat -> R) (hp : p 0 = F.zero -> False) : forall (ys : List R) (L : List (Nat -> R)),
    lc F ys (L.map (el F p)) 0 = F.zero
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: ys, c :: L => by
    show F.add (F.mul y (el F p c 0)) (lc F ys (L.map (el F p)) 0) = F.zero
    rw [el_zero F p c hp, mul_zero, F.zero_add, lc_el0 p hp ys L]

theorem nz_ins (t : R) (b : List R) : forall a : List R, nz F (a ++ b) -> nz F (a ++ t :: b)
  | [], h => Or.inr h
  | _ :: a, h => by
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr (nz_ins t b a h2)

end

theorem split_at {A B : Type} (Q : List A) : forall (P : List A) (ys : List B), ys.length = P.length + Q.length ->
    Exists fun a : List B => Exists fun b : List B => ys = a ++ b /\ a.length = P.length /\ b.length = Q.length
  | [], ys, h => ⟨[], ys, rfl, rfl, h.trans (Nat.zero_add _)⟩
  | _ :: P, [], h => by
    have h' : ([] : List B).length = Nat.succ (P.length + Q.length) := h.trans (Nat.succ_add P.length Q.length)
    nomatch h'
  | _ :: P, y :: ys, h => by
    have h' : (y :: ys).length = Nat.succ (P.length + Q.length) := h.trans (Nat.succ_add P.length Q.length)
    have ⟨a, b, e, ha, hb⟩ := split_at Q P ys (Nat.succ.inj h')
    exact ⟨y :: a, b, by rw [e]; rfl, congrArg Nat.succ ha, hb⟩

section
variable {R : Type} (F : Fld R)

/-- Any m + 1 columns are dependent on rows < m. -/
theorem dep : forall (m : Nat) (cs : List (Nat -> R)), cs.length = m + 1 ->
    Exists fun xs : List R => xs.length = cs.length /\ nz F xs /\ forall r, r < m -> lc F xs cs r = F.zero
  | 0, _, hl => ⟨[F.one], hl.symm, Or.inl F.one_ne_zero, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | m + 1, cs, hl => by
    cases piv F cs with
    | inl hz =>
      cases cs with
      | nil => nomatch hl
      | cons c rest =>
        have hl' : (rest.map DetN.shc).length = m + 1 := (DetN.len_map' _ rest).trans (Nat.succ.inj hl)
        have ⟨ys, hyl, hynz, hy0⟩ := dep m (rest.map DetN.shc) hl'
        refine ⟨F.zero :: ys, congrArg Nat.succ (hyl.trans (DetN.len_map' _ rest)), Or.inr hynz, fun r hr => ?_⟩
        cases r with
        | zero =>
          show F.add (F.mul F.zero (c 0)) (lc F ys rest 0) = F.zero
          rw [zero_mul', F.zero_add]
          exact lc_zero_row F ys rest (fun d hd => hz d (List.Mem.tail _ hd))
        | succ r =>
          show F.add (F.mul F.zero (c (r + 1))) (lc F ys rest (r + 1)) = F.zero
          rw [zero_mul', F.zero_add, <- lc_shc F ys rest r]
          exact hy0 r (Nat.lt_of_succ_lt_succ hr)
    | inr h =>
      have ⟨P, p, Q, e, hp⟩ := h
      subst e
      have hPQ : (P ++ Q).length = m + 1 := by
        rw [DetN.len_app'] at hl
        rw [DetN.len_app']
        exact Nat.succ.inj hl
      have hL : (((P ++ Q).map (el F p)).map DetN.shc).length = m + 1 :=
        (DetN.len_map' _ _).trans ((DetN.len_map' _ _).trans hPQ)
      have ⟨ys, hyl, hynz, hy0⟩ := dep m (((P ++ Q).map (el F p)).map DetN.shc) hL
      have hyl' : ys.length = P.length + Q.length := by
        rw [hyl, DetN.len_map', DetN.len_map', DetN.len_app']
      have ⟨yP, yQ, eys, ha, hb⟩ := split_at Q P ys hyl'
      subst eys
      have key : forall r, lc F (yP ++ F.neg (F.mul (lc F (yP ++ yQ) (P ++ Q) 0) (F.inv (p 0))) :: yQ) (P ++ p :: Q) r =
          lc F (yP ++ yQ) ((P ++ Q).map (el F p)) r := fun r => by
        rw [lc_el F p r (yP ++ yQ) (P ++ Q), lc_app F (_ :: yQ) (p :: Q) r yP P ha, lc_app F yQ Q r yP P ha]
        show F.add (lc F yP P r) (F.add (F.mul (F.neg (F.mul (lc F (yP ++ yQ) (P ++ Q) 0) (F.inv (p 0)))) (p r)) (lc F yQ Q r)) =
          F.add (F.add (lc F yP P r) (lc F yQ Q r)) (F.neg (F.mul (F.mul (lc F (yP ++ yQ) (P ++ Q) 0) (F.inv (p 0))) (p r)))
        rw [neg_mul_left, F.add_comm (F.neg _) (lc F yQ Q r), <- F.add_assoc]
      refine ⟨yP ++ F.neg (F.mul (lc F (yP ++ yQ) (P ++ Q) 0) (F.inv (p 0))) :: yQ, ?_, nz_ins F _ yQ yP hynz, fun r hr => ?_⟩
      · rw [DetN.len_app', DetN.len_app', ha]
        exact congrArg (fun k => P.length + Nat.succ k) hb
      · rw [key r]
        cases r with
        | zero => exact lc_el0 F p hp (yP ++ yQ) (P ++ Q)
        | succ r =>
          rw [<- lc_shc F (yP ++ yQ) ((P ++ Q).map (el F p)) r]
          exact hy0 r (Nat.lt_of_succ_lt_succ hr)

end

end Found.Mot64

#print axioms Found.Mot64.piv
#print axioms Found.Mot64.lc_zero_row
#print axioms Found.Mot64.lc_shc
#print axioms Found.Mot64.lc_app
#print axioms Found.Mot64.el_zero
#print axioms Found.Mot64.lc_el
#print axioms Found.Mot64.lc_el0
#print axioms Found.Mot64.nz_ins
#print axioms Found.Mot64.split_at
#print axioms Found.Mot64.dep
